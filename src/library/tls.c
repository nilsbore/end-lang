#include "system.h"
#include "tls.end.h"
#include <mbedtls/error.h>
#include <mbedtls/pk.h>
#include <mbedtls/psa_util.h>
#include <mbedtls/ssl.h>
#include <mbedtls/x509_crt.h>
#include <psa/crypto.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include "tls_windows.h"
#else
// Other systems have a list of certificates.
static const char *ask_system(const mbedtls_x509_crt *chain, const char *host) {
    (void)chain, (void)host;
    return "this system cannot check certificates";
}
#endif

enum { DONE = 0, NEEDS_MORE = 1, STRANGER = 2, WRONG = 3 };

typedef struct {
    unsigned char *bytes;
    size_t start, end, capacity;
} Buffer;

// The certificate of a server and its key, for all of its sessions.
typedef struct {
    mbedtls_x509_crt chain;
    mbedtls_pk_context key;
    int owners;
} Keys;

typedef struct {
    mbedtls_ssl_context context;
    mbedtls_ssl_config config;
    // Own certificates that are trusted, if they are not those of the system
    mbedtls_x509_crt trusted;
    // The name of the other side, if the system says whether it is trusted, and what it said
    char *host;
    const char *problem;
    // Protocols that can follow, and the text that these are parts of
    const char *protocols[8];
    char *protocol_names;
    Keys *keys;
    Buffer in, out;
    bool is_over;
} Session;

static void *allocate(size_t size) {
    void *memory = calloc(1, size);
    if (!memory) end_stop_with("out of memory");
    return memory;
}

static void put(Buffer *buffer, const void *bytes, size_t count) {
    if (!count) return;
    if (buffer->start == buffer->end) buffer->start = buffer->end = 0;
    if (buffer->capacity - buffer->end < count) {
        if (buffer->start) memmove(buffer->bytes, buffer->bytes + buffer->start, buffer->end - buffer->start);
        buffer->end -= buffer->start;
        buffer->start = 0;
        while (buffer->capacity - buffer->end < count) buffer->capacity = buffer->capacity ? buffer->capacity * 2 : 4096;
        buffer->bytes = realloc(buffer->bytes, buffer->capacity);
        if (!buffer->bytes) end_stop_with("out of memory");
    }
    memcpy(buffer->bytes + buffer->end, bytes, count);
    buffer->end += count;
}

static int on_send(void *session, const unsigned char *bytes, size_t count) {
    put(&((Session *)session)->out, bytes, count);
    return (int)count;
}

static int on_receive(void *session, unsigned char *bytes, size_t count) {
    Buffer *in = &((Session *)session)->in;
    size_t there = in->end - in->start;
    if (!there) return MBEDTLS_ERR_SSL_WANT_READ;
    if (count > there) count = there;
    memcpy(bytes, in->bytes + in->start, count);
    in->start += count;
    return (int)count;
}

static void drop_keys(void *pointer) {
    Keys *keys = pointer;
    if (!keys || __atomic_sub_fetch(&keys->owners, 1, __ATOMIC_ACQ_REL)) return;
    mbedtls_x509_crt_free(&keys->chain);
    mbedtls_pk_free(&keys->key);
    free(keys);
}

static void release_session(void *pointer) {
    Session *session = pointer;
    mbedtls_ssl_free(&session->context);
    mbedtls_ssl_config_free(&session->config);
    mbedtls_x509_crt_free(&session->trusted);
    drop_keys(session->keys);
    free(session->host);
    free(session->protocol_names);
    // These can have secrets in them.
    if (session->in.bytes) mbedtls_platform_zeroize(session->in.bytes, session->in.capacity);
    free(session->in.bytes);
    free(session->out.bytes);
    free(session);
}

static mbedtls_x509_crt system_certificates;
static bool has_system_certificates;
// It has no list, or not all of it, and has to be asked about each connection.
static bool asks_system;

static void read_system_certificates(const char *name) {
    FILE *file = end_sys_open(name, "rb");
    if (!file) return;
    size_t length = 0, capacity = 1 << 18;
    unsigned char *text = allocate(capacity);
    while (true) {
        length += fread(text + length, 1, capacity - length - 1, file);
        if (length < capacity - 1) break;
        capacity *= 2;
        text = realloc(text, capacity);
        if (!text) end_stop_with("out of memory");
    }
    fclose(file);
    // With the zero at the end. The result is how many could not be read, for example because they are too old.
    text[length] = 0;
    has_system_certificates = mbedtls_x509_crt_parse(&system_certificates, text, length + 1) >= 0 && system_certificates.version;
    free(text);
}

static void start_library(void) {
    if (psa_crypto_init() != PSA_SUCCESS) end_stop_with("the system gives no random numbers");
    // Fills a list when it is first called, which several threads must not do at the same time.
    mbedtls_ssl_list_ciphersuites();
    static const char *const places[] = {
        "/etc/ssl/certs/ca-certificates.crt",                 // Debian, Ubuntu, Arch, Alpine
        "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",  // Fedora
        "/etc/pki/tls/certs/ca-bundle.crt",
        "/etc/ssl/ca-bundle.pem",                             // openSUSE
        "/etc/ssl/cert.pem",                                  // macOS
        "/opt/homebrew/etc/ca-certificates/cert.pem",
    };
    mbedtls_x509_crt_init(&system_certificates);
    char *own = end_sys_variable("SSL_CERT_FILE");
    if (own && *own) {
        read_system_certificates(own);
    } else {
#ifdef _WIN32
        (void)places;
        asks_system = true;
#else
        for (size_t i = 0; i < sizeof places / sizeof *places && !has_system_certificates; i++) read_system_certificates(places[i]);
#endif
    }
    free(own);
}

static void start(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, start_library);
}

static void describe(int error, char *text, size_t size) {
    mbedtls_strerror(error, text, size);
    // `SSL - Processing of the certificate failed`
    char *part = strstr(text, " - ");
    if (part) memmove(text, part + 3, strlen(part + 3) + 1);
}

// The length has to include the zero at the end.
static int read_certificates(mbedtls_x509_crt *chain, const end_text *text) {
    return mbedtls_x509_crt_parse(chain, (const unsigned char *)end_c_text(text), text->length + 1);
}

end_new_text *tls_checkCertificates(const end_text *text) {
    start();
    char reason[200] = "";
    mbedtls_x509_crt chain;
    mbedtls_x509_crt_init(&chain);
    int error = read_certificates(&chain, text);
    if (error > 0) snprintf(reason, sizeof reason, "%d of them cannot be read", error);
    if (error < 0) describe(error, reason, sizeof reason);
    mbedtls_x509_crt_free(&chain);
    return end_make_text_lossy(reason, -1);
}

void tls_readIdentity(const end_text *certificates, const end_text *key, tls_readIdentity_result *result) {
    start();
    char reason[200] = "";
    Keys *keys = allocate(sizeof *keys);
    keys->owners = 1;
    mbedtls_x509_crt_init(&keys->chain);
    mbedtls_pk_init(&keys->key);
    int error = read_certificates(&keys->chain, certificates);
    if (error > 0) error = MBEDTLS_ERR_X509_INVALID_FORMAT;
    if (!error) {
        const unsigned char *text = (const unsigned char *)end_c_text(key);
        error = mbedtls_pk_parse_key(&keys->key, text, key->length + 1, NULL, 0, mbedtls_psa_get_random, MBEDTLS_PSA_RANDOM_STATE);
    }
    if (!error) error = mbedtls_pk_check_pair(&keys->chain.pk, &keys->key, mbedtls_psa_get_random, MBEDTLS_PSA_RANDOM_STATE);
    if (error) {
        describe(error, reason, sizeof reason);
        drop_keys(keys);
        keys = NULL;
    }
    result->reason = end_make_text_lossy(reason, -1);
    result->keys = end_make_handle(keys, drop_keys);
}

static Session *new_session(int endpoint) {
    start();
    Session *session = allocate(sizeof *session);
    mbedtls_ssl_init(&session->context);
    mbedtls_ssl_config_init(&session->config);
    mbedtls_x509_crt_init(&session->trusted);
    if (mbedtls_ssl_config_defaults(&session->config, endpoint, MBEDTLS_SSL_TRANSPORT_STREAM, MBEDTLS_SSL_PRESET_DEFAULT)) {
        end_stop_with("out of memory");
    }
    mbedtls_ssl_conf_rng(&session->config, mbedtls_psa_get_random, MBEDTLS_PSA_RANDOM_STATE);
    return session;
}

// `names` are separated by line breaks, the best one first.
static void finish_session(Session *session, const end_text *names) {
    if (names->length) {
        const char *text = end_c_text(names);
        session->protocol_names = allocate(strlen(text) + 1);
        strcpy(session->protocol_names, text);
        int count = 0;
        for (char *at = session->protocol_names; at && count < 7; count++) {
            session->protocols[count] = at;
            at = strchr(at, '\n');
            if (at) *at++ = 0;
        }
        if (mbedtls_ssl_conf_alpn_protocols(&session->config, session->protocols)) end_stop_with("this cannot be the name of a protocol");
    }
    if (mbedtls_ssl_setup(&session->context, &session->config)) end_stop_with("out of memory");
    mbedtls_ssl_set_bio(&session->context, session, on_send, on_receive, NULL);
}

// Called for every certificate that the other side sent, and for its own one last. Without a list of those that are trusted, there are always
// problems, and only what the system says counts.
static int on_verify(void *pointer, mbedtls_x509_crt *certificate, int depth, uint32_t *flags) {
    Session *session = pointer;
    *flags = 0;
    if (depth) return 0;
    session->problem = ask_system(certificate, session->host);
    if (session->problem) *flags = MBEDTLS_X509_BADCERT_OTHER;
    return 0;
}

void tls_newClient(const end_text *host, const end_text *certificates, const end_text *protocols, tls_newClient_result *result) {
    char reason[200] = "";
    Session *session = new_session(MBEDTLS_SSL_IS_CLIENT);
    mbedtls_x509_crt *trusted = &system_certificates;
    if (certificates->length) {
        trusted = &session->trusted;
        if (read_certificates(trusted, certificates)) snprintf(reason, sizeof reason, "the certificates cannot be read");
    } else if (asks_system) {
        const char *name = end_c_text(host);
        session->host = allocate(strlen(name) + 1);
        strcpy(session->host, name);
        mbedtls_ssl_conf_verify(&session->config, on_verify, session);
    } else if (!has_system_certificates) {
        snprintf(reason, sizeof reason, "this computer has no list of certificates to trust. `SSL_CERT_FILE` can name one");
    }
    mbedtls_ssl_conf_ca_chain(&session->config, trusted, NULL);
    mbedtls_ssl_conf_authmode(&session->config, MBEDTLS_SSL_VERIFY_REQUIRED);
    finish_session(session, protocols);
    if (!*reason && mbedtls_ssl_set_hostname(&session->context, end_c_text(host))) snprintf(reason, sizeof reason, "this is not the name of a computer");
    if (*reason) {
        release_session(session);
        session = NULL;
    }
    result->reason = end_make_text_lossy(reason, -1);
    result->session = end_make_handle(session, release_session);
}

tls_Session *tls_newServer(tls_Keys *handle, const end_text *protocols) {
    Keys *keys = end_pointer(handle);
    Session *session = new_session(MBEDTLS_SSL_IS_SERVER);
    __atomic_add_fetch(&keys->owners, 1, __ATOMIC_RELAXED);
    session->keys = keys;
    if (mbedtls_ssl_conf_own_cert(&session->config, &keys->chain, &keys->key)) end_stop_with("out of memory");
    finish_session(session, protocols);
    return end_make_handle(session, release_session);
}

void tls_handshake(tls_Session *handle, tls_handshake_result *result) {
    Session *session = end_pointer(handle);
    char reason[400] = "";
    int error = mbedtls_ssl_handshake(&session->context);
    int32_t state = DONE;
    if (error == MBEDTLS_ERR_SSL_WANT_READ || error == MBEDTLS_ERR_SSL_WANT_WRITE) {
        state = NEEDS_MORE;
    } else if (error) {
        uint32_t flags = mbedtls_ssl_get_verify_result(&session->context);
        state = error == MBEDTLS_ERR_X509_CERT_VERIFY_FAILED ? STRANGER : WRONG;
        if (state == STRANGER && session->problem) {
            snprintf(reason, sizeof reason, "%s", session->problem);
        } else if (state == STRANGER && flags && flags != UINT32_MAX) {
            char lines[400];
            // Each problem is a line of its own.
            mbedtls_x509_crt_verify_info(lines, sizeof lines, "", flags);
            size_t length = strcspn(lines, "\n");
            snprintf(reason, sizeof reason, "%.*s", (int)length, lines);
        } else {
            describe(error, reason, sizeof reason);
        }
    }
    result->state = state;
    result->reason = end_make_text_lossy(reason, -1);
}

end_new_text *tls_agreedProtocol(tls_Session *handle) {
    const char *name = mbedtls_ssl_get_alpn_protocol(&((Session *)end_pointer(handle))->context);
    return end_make_text_lossy(name ? name : "", -1);
}

void tls_incoming(tls_Session *handle, const end_u8s *bytes) { put(&((Session *)end_pointer(handle))->in, bytes->items, bytes->count); }

end_new_u8s *tls_outgoing(tls_Session *handle) {
    Buffer *out = &((Session *)end_pointer(handle))->out;
    end_new_u8s *bytes = end_make_u8s(out->bytes + out->start, out->end - out->start);
    out->start = out->end = 0;
    return bytes;
}

bool tls_hasOutgoing(tls_Session *handle) {
    Buffer *out = &((Session *)end_pointer(handle))->out;
    return out->end > out->start;
}

void tls_decrypt(tls_Session *handle, tls_decrypt_result *result) {
    Session *session = end_pointer(handle);
    char reason[200] = "";
    unsigned char bytes[16384];
    int count = 0, state = DONE;
    while (!session->is_over) {
        count = mbedtls_ssl_read(&session->context, bytes, sizeof bytes);
        // For a later connection, which this does not make use of
        if (count == MBEDTLS_ERR_SSL_RECEIVED_NEW_SESSION_TICKET) continue;
        if (count == MBEDTLS_ERR_SSL_PEER_CLOSE_NOTIFY || count == 0) session->is_over = true;
        else if (count == MBEDTLS_ERR_SSL_WANT_READ || count == MBEDTLS_ERR_SSL_WANT_WRITE) state = NEEDS_MORE;
        else if (count < 0) {
            state = WRONG;
            describe(count, reason, sizeof reason);
        }
        break;
    }
    result->state = state;
    result->reason = end_make_text_lossy(reason, -1);
    result->bytes = end_make_u8s(bytes, count > 0 ? count : 0);
    mbedtls_platform_zeroize(bytes, sizeof bytes);
}

void tls_encrypt(tls_Session *handle, const end_u8s *bytes, tls_encrypt_result *result) {
    Session *session = end_pointer(handle);
    char reason[200] = "";
    int64_t at = 0;
    while (at < bytes->count && !*reason) {
        int count = mbedtls_ssl_write(&session->context, bytes->items + at, bytes->count - at);
        // `on_send` always takes everything.
        if (count < 0) describe(count, reason, sizeof reason);
        else at += count;
    }
    result->reason = end_make_text_lossy(reason, -1);
    result->encrypted = tls_outgoing(handle);
}

void tls_sayGoodbye(tls_Session *handle) { mbedtls_ssl_close_notify(&((Session *)end_pointer(handle))->context); }

#include "hash.end.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

// SHA-256, as in FIPS 180-4. It has no memory of its own, so a copy of it goes on by itself.
typedef struct {
    uint32_t words[8];
    uint64_t length;
    uint8_t block[64];
} Hasher;

static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
};

static uint32_t turn(uint32_t x, int count) { return x >> count | x << (32 - count); }

static void mix(uint32_t state[8], const uint8_t *block) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = (uint32_t)block[4 * i] << 24 | (uint32_t)block[4 * i + 1] << 16 | (uint32_t)block[4 * i + 2] << 8 | block[4 * i + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t a = turn(w[i - 15], 7) ^ turn(w[i - 15], 18) ^ w[i - 15] >> 3;
        uint32_t b = turn(w[i - 2], 17) ^ turn(w[i - 2], 19) ^ w[i - 2] >> 10;
        w[i] = w[i - 16] + a + w[i - 7] + b;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3], e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t x = h + (turn(e, 6) ^ turn(e, 11) ^ turn(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i];
        uint32_t y = (turn(a, 2) ^ turn(a, 13) ^ turn(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g, g = f, f = e, e = d + x, d = c, c = b, b = a, a = x + y;
    }
    state[0] += a, state[1] += b, state[2] += c, state[3] += d, state[4] += e, state[5] += f, state[6] += g, state[7] += h;
}

static Hasher start(void) {
    return (Hasher){{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}, 0, {0}};
}

static void add(Hasher *hasher, const void *data, size_t length) {
    if (!length) return;
    const uint8_t *bytes = data;
    size_t used = hasher->length % 64;
    hasher->length += length;
    if (used) {
        size_t part = length < 64 - used ? length : 64 - used;
        memcpy(hasher->block + used, bytes, part);
        if (used + part < 64) return;
        mix(hasher->words, hasher->block);
        bytes += part, length -= part;
    }
    for (; length >= 64; bytes += 64, length -= 64) mix(hasher->words, bytes);
    memcpy(hasher->block, bytes, length);
}

static void finish(Hasher hasher, uint8_t digest[32]) {
    uint64_t bits = hasher.length * 8;
    uint8_t end[72] = {0x80};
    size_t zeros = 64 - (hasher.length + 8) % 64;
    for (int i = 0; i < 8; i++) end[zeros + i] = (uint8_t)(bits >> (56 - 8 * i));
    add(&hasher, end, zeros + 8);
    for (int i = 0; i < 32; i++) digest[i] = (uint8_t)(hasher.words[i / 4] >> (24 - 8 * (i % 4)));
}

end_new_u8s *hash_hashOf(const end_u8s *data) {
    Hasher hasher = start();
    add(&hasher, data->items, data->count);
    uint8_t digest[32];
    finish(hasher, digest);
    return end_make_u8s(digest, 32);
}

end_new_u8s *hash_newState(void) {
    Hasher hasher = start();
    return end_make_u8s((uint8_t *)&hasher, sizeof hasher);
}

static Hasher load(const end_u8s *state) {
    Hasher hasher;
    memcpy(&hasher, state->items, sizeof hasher);
    return hasher;
}

end_new_u8s *hash_addTo(const end_u8s *state, const end_u8s *data) {
    Hasher hasher = load(state);
    add(&hasher, data->items, data->count);
    return end_make_u8s((uint8_t *)&hasher, sizeof hasher);
}

end_new_u8s *hash_finished(const end_u8s *state) {
    uint8_t digest[32];
    finish(load(state), digest);
    return end_make_u8s(digest, 32);
}

void hash_hashFile(const end_text *path, hash_hashFile_result *result) {
    uint8_t digest[32] = {0}, *buffer = malloc(1 << 16);
    int error = buffer ? 0 : ENOMEM;
    struct stat about;
    FILE *file = error ? NULL : fopen(end_c_text(path), "rb");
    if (!file && !error) error = errno;
    if (file && !fstat(fileno(file), &about) && S_ISDIR(about.st_mode)) error = EISDIR;
    if (file && !error) {
        Hasher hasher = start();
        size_t count;
        end_start_waiting();
        while ((count = fread(buffer, 1, 1 << 16, file))) add(&hasher, buffer, count);
        if (ferror(file)) error = errno ? errno : EIO;
        end_stop_waiting();
        finish(hasher, digest);
    }
    if (file) fclose(file);
    free(buffer);
    result->problem = !error ? 0 : error == ENOENT || error == ENOTDIR ? 1 : error == EACCES || error == EPERM ? 2 : 4;
    result->reason = end_make_text_lossy(error ? strerror(error) : "", -1);
    result->bytes = end_make_u8s(digest, 32);
}

typedef struct {
    Hasher inner, outer;
} Key;

static Key key_of(const void *bytes, size_t length) {
    uint8_t block[64] = {0}, pad[64];
    if (length > 64) {
        Hasher hasher = start();
        add(&hasher, bytes, length);
        finish(hasher, block);
    } else if (length) {
        memcpy(block, bytes, length);
    }
    Key key = {start(), start()};
    for (int i = 0; i < 64; i++) pad[i] = block[i] ^ 0x36;
    add(&key.inner, pad, 64);
    for (int i = 0; i < 64; i++) pad[i] = block[i] ^ 0x5c;
    add(&key.outer, pad, 64);
    return key;
}

static void sign(Key key, const void *message, size_t length, uint8_t digest[32]) {
    add(&key.inner, message, length);
    finish(key.inner, digest);
    add(&key.outer, digest, 32);
    finish(key.outer, digest);
}

end_new_u8s *hash_hmac(const end_u8s *message, const end_u8s *key) {
    uint8_t digest[32];
    sign(key_of(key->items, key->count), message->items, message->count, digest);
    return end_make_u8s(digest, 32);
}

static bool same(const uint8_t *a, const uint8_t *b, size_t length) {
    volatile uint8_t different = 0;
    for (size_t i = 0; i < length; i++) different |= a[i] ^ b[i];
    return !different;
}

bool hash_sameBytes(const end_u8s *a, const end_u8s *b) { return a->count == b->count && same(a->items, b->items, a->count); }

static int digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

// Without any bytes if it is wrong.
end_new_u8s *hash_parseHex(const end_text *text) {
    uint8_t bytes[32];
    if (text->length != 64) return end_make_u8s(NULL, 0);
    for (int i = 0; i < 32; i++) {
        int high = digit(text->bytes[2 * i]), low = digit(text->bytes[2 * i + 1]);
        if (high < 0 || low < 0) return end_make_u8s(NULL, 0);
        bytes[i] = (uint8_t)(high << 4 | low);
    }
    return end_make_u8s(bytes, 32);
}

// PBKDF2 with one block
static void stretch(const end_text *password, const uint8_t salt[16], int32_t rounds, uint8_t result[32]) {
    Key key = key_of(password->bytes, password->length);
    uint8_t first[20] = {0}, digest[32];
    memcpy(first, salt, 16);
    first[19] = 1;
    sign(key, first, 20, digest);
    memcpy(result, digest, 32);
    for (int32_t i = 1; i < rounds; i++) {
        sign(key, digest, 32, digest);
        for (int j = 0; j < 32; j++) result[j] ^= digest[j];
    }
}

static void write_hex(char *to, const uint8_t *bytes, int count) {
    for (int i = 0; i < count; i++) snprintf(to + 2 * i, 3, "%02x", bytes[i]);
}

end_new_text *hash_passwordHash(const end_text *password, int32_t rounds) {
    uint8_t salt[16], digest[32];
    FILE *random = fopen("/dev/urandom", "rb");
    if (!random || fread(salt, 1, 16, random) != 16) end_stop_with("the system gives no random numbers");
    fclose(random);
    stretch(password, salt, rounds, digest);
    char text[160], salt_hex[33], digest_hex[65];
    write_hex(salt_hex, salt, 16);
    write_hex(digest_hex, digest, 32);
    snprintf(text, sizeof text, "pbkdf2-sha256$%d$%s$%s", rounds, salt_hex, digest_hex);
    return end_make_text(text, -1);
}

bool hash_isPassword(const end_text *password, const end_text *stored) {
    int rounds = 0, end = 0;
    char salt_hex[33] = "", digest_hex[65] = "";
    if (sscanf(end_c_text(stored), "pbkdf2-sha256$%9d$%32[0-9a-f]$%64[0-9a-f]%n", &rounds, salt_hex, digest_hex, &end) != 3) return false;
    if (end != stored->length || strlen(salt_hex) != 32 || strlen(digest_hex) != 64 || rounds < 1 || rounds > 100000000) return false;
    uint8_t salt[16], expected[32], digest[32];
    for (int i = 0; i < 16; i++) salt[i] = (uint8_t)(digit(salt_hex[2 * i]) << 4 | digit(salt_hex[2 * i + 1]));
    for (int i = 0; i < 32; i++) expected[i] = (uint8_t)(digit(digest_hex[2 * i]) << 4 | digit(digest_hex[2 * i + 1]));
    stretch(password, salt, rounds, digest);
    return same(digest, expected, 32);
}

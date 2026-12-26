#define _GNU_SOURCE
#include "net.end.h"
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

// What went wrong. 0 means that nothing did.
enum { FINE = 0, TOO_LATE = 2, LOST = 4 };

typedef struct {
    int fd;
    // Both directions
    int owners;
} Socket;

// Nothing but this function uses the buffer, since the handle is locked.
typedef struct {
    Socket *socket;
    char *buffer;
    size_t start, end, capacity;
} Input;

typedef struct {
    int fd;
    // Something is in there after `stop`, and it is never taken out.
    int stop[2];
    int owners;
} Listener;

static void *allocate(size_t size) {
    void *memory = calloc(1, size);
    if (!memory) end_stop_with("out of memory");
    return memory;
}

static void drop_socket(Socket *socket) {
    if (__atomic_sub_fetch(&socket->owners, 1, __ATOMIC_ACQ_REL)) return;
    close(socket->fd);
    free(socket);
}

static void release_input(void *pointer) {
    Input *input = pointer;
    drop_socket(input->socket);
    free(input->buffer);
    free(input);
}

static void release_output(void *socket) { drop_socket(socket); }

static void drop_listener(void *pointer) {
    Listener *listener = pointer;
    if (__atomic_sub_fetch(&listener->owners, 1, __ATOMIC_ACQ_REL)) return;
    close(listener->fd);
    close(listener->stop[0]);
    close(listener->stop[1]);
    free(listener);
}

static void release_messages(void *pointer) {
    close(*(int *)pointer);
    free(pointer);
}

static int64_t now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec * INT64_C(1000000000) + time.tv_nsec;
}

// -1 is never.
static int64_t end_of(int64_t limit) { return limit < 0 ? -1 : now() + limit; }

// Whether something happened before the end. Others can run in the meantime.
static bool wait_for(struct pollfd *files, int count, int64_t end) {
    bool found = false;
    end_start_waiting();
    for (;;) {
        int64_t left = end < 0 ? -1 : end - now();
        if (end >= 0 && left < 0) left = 0;
        // Rounded up, so that it does not try again and again at the end
        int64_t milliseconds = left < 0 ? -1 : (left + 999999) / 1000000;
        int ready = poll(files, count, milliseconds > 1000000000 ? 1000000000 : (int)milliseconds);
        if (ready > 0) found = true;
        if (ready > 0 || (ready < 0 && errno != EINTR)) break;
        if (ready == 0 && end >= 0 && now() >= end) break;
    }
    end_stop_waiting();
    return found;
}

static bool wait_until_ready(int fd, short events, int64_t end) {
    struct pollfd file = {fd, events, 0};
    return wait_for(&file, 1, end);
}

static int new_socket(int family, int type) {
    int fd = socket(family, type, 0);
    if (fd < 0) return fd;
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &(int){1}, sizeof(int));
#endif
    return fd;
}

static void give_both(int fd, net_Input **input, net_Output **output) {
    // Small messages are sent at once. Whoever writes many small pieces should put them together first.
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &(int){1}, sizeof(int));
    Socket *both = allocate(sizeof *both);
    *both = (Socket){fd, 2};
    Input *in = allocate(sizeof *in);
    in->socket = both;
    *input = end_make_handle(in, release_input);
    *output = end_make_handle(both, release_output);
}

static struct addrinfo *addresses_of(const char *host, int32_t port, int family, int type, int flags, const char **reason) {
    struct addrinfo hints = {.ai_family = family, .ai_socktype = type, .ai_flags = flags | AI_NUMERICSERV}, *found = NULL;
    char service[8];
    snprintf(service, sizeof service, "%d", port);
    // An empty name would be this computer.
    if (!*host) {
        *reason = "there is no name";
        return NULL;
    }
    end_start_waiting();
    int error = getaddrinfo(host, service, &hints, &found);
    int number = errno;
    end_stop_waiting();
    if (error) *reason = error == EAI_SYSTEM ? strerror(number) : gai_strerror(error);
    return error ? NULL : found;
}

// The numbers of an address. IPv4 looks like that also on a socket for IPv6.
static int32_t describe(const struct sockaddr_storage *address, char *host, size_t size) {
    int32_t port = 0;
    *host = 0;
    if (address->ss_family == AF_INET) {
        const struct sockaddr_in *v4 = (const void *)address;
        inet_ntop(AF_INET, &v4->sin_addr, host, (socklen_t)size);
        port = ntohs(v4->sin_port);
    } else if (address->ss_family == AF_INET6) {
        const struct sockaddr_in6 *v6 = (const void *)address;
        if (IN6_IS_ADDR_V4MAPPED(&v6->sin6_addr)) inet_ntop(AF_INET, &v6->sin6_addr.s6_addr[12], host, (socklen_t)size);
        else inet_ntop(AF_INET6, &v6->sin6_addr, host, (socklen_t)size);
        port = ntohs(v6->sin6_port);
    }
    return port;
}

void net_resolve(const end_text *host, net_resolve_result *result) {
    const char *reason = "";
    struct addrinfo *all = addresses_of(end_c_text(host), 0, AF_UNSPEC, SOCK_STREAM, 0, &reason);
    char text[4096] = "";
    for (struct addrinfo *one = all; one; one = one->ai_next) {
        struct sockaddr_storage address = {0};
        memcpy(&address, one->ai_addr, one->ai_addrlen);
        char name[INET6_ADDRSTRLEN];
        describe(&address, name, sizeof name);
        size_t used = strlen(text);
        if (used + sizeof name + 1 < sizeof text) snprintf(text + used, sizeof text - used, "%s%s", used ? "\n" : "", name);
    }
    if (all) freeaddrinfo(all);
    result->reason = end_make_text_lossy(reason, -1);
    result->found = end_make_text_lossy(text, -1);
}

void net_open_(const end_text *host, int32_t port, int64_t limit, net_open__result *result) {
    const char *reason = "";
    int64_t end = end_of(limit);
    struct addrinfo *all = addresses_of(end_c_text(host), port, AF_UNSPEC, SOCK_STREAM, AI_ADDRCONFIG, &reason);
    int left = 0, fd = -1, error = 0;
    bool is_late = false;
    for (struct addrinfo *one = all; one; one = one->ai_next) left++;
    for (struct addrinfo *one = all; one && fd < 0; one = one->ai_next, left--) {
        // One that does not answer leaves some time for the others.
        int64_t rest = end < 0 ? -1 : end - now();
        if (end >= 0 && rest <= 0) {
            is_late = true;
            break;
        }
        fd = new_socket(one->ai_family, SOCK_STREAM);
        if (fd < 0) {
            error = errno;
            continue;
        }
        is_late = false;
        error = connect(fd, one->ai_addr, one->ai_addrlen) ? errno : 0;
        if (error == EINPROGRESS) {
            if (wait_until_ready(fd, POLLOUT, end < 0 ? -1 : now() + rest / left)) {
                socklen_t size = sizeof error;
                getsockopt(fd, SOL_SOCKET, SO_ERROR, &error, &size);
            } else {
                is_late = true;
            }
        }
        if (error || is_late) {
            close(fd);
            fd = -1;
        }
    }
    if (all) freeaddrinfo(all);
    result->problem = fd >= 0 ? FINE : is_late ? TOO_LATE : LOST;
    result->reason = end_make_text_lossy(fd >= 0 || is_late ? "" : error ? strerror(error) : *reason ? reason : "there is no address", -1);
    result->input = NULL;
    result->output = NULL;
    if (fd >= 0) give_both(fd, &result->input, &result->output);
}

static const char *const late = "nothing arrived in time";

// Get more into the buffer. Gives how much, 0 at the end, and -1 with a problem.
static ssize_t fill(Input *input, int64_t end, int32_t *problem, const char **reason) {
    if (input->start == input->end) input->start = input->end = 0;
    if (input->end == input->capacity) {
        if (input->start > input->capacity / 2) {
            memmove(input->buffer, input->buffer + input->start, input->end - input->start);
            input->end -= input->start;
            input->start = 0;
        } else {
            input->capacity = input->capacity ? input->capacity * 2 : 16384;
            input->buffer = realloc(input->buffer, input->capacity);
            if (!input->buffer) end_stop_with("out of memory");
        }
    }
    for (;;) {
        ssize_t count = recv(input->socket->fd, input->buffer + input->end, input->capacity - input->end, 0);
        if (count >= 0) {
            input->end += count;
            return count;
        }
        if (errno == EINTR) continue;
        if (errno != EAGAIN && errno != EWOULDBLOCK) {
            *problem = LOST;
            *reason = strerror(errno);
            return -1;
        }
        if (!wait_until_ready(input->socket->fd, POLLIN, end)) {
            *problem = TOO_LATE;
            *reason = late;
            return -1;
        }
    }
}

void net_receive(net_Input *handle, int32_t count, int64_t limit, net_receive_result *result) {
    Input *input = end_pointer(handle);
    int32_t problem = FINE;
    const char *reason = "";
    int64_t end = end_of(limit);
    size_t wanted = count ? count : 1;
    while (input->end - input->start < wanted) {
        ssize_t more = fill(input, end, &problem, &reason);
        if (more > 0) continue;
        if (!more && count) {
            problem = LOST;
            reason = "the connection ended too early";
        }
        break;
    }
    size_t given = problem ? 0 : count ? (size_t)count : input->end - input->start;
    result->problem = problem;
    result->reason = end_make_text_lossy(reason, -1);
    result->bytes = end_make_u8s((uint8_t *)input->buffer + input->start, given);
    input->start += given;
}

void net_receiveLine(net_Input *handle, int32_t longest, int64_t limit, net_receiveLine_result *result) {
    Input *input = end_pointer(handle);
    int32_t problem = FINE;
    const char *reason = "";
    int64_t end = end_of(limit);
    size_t seen = 0, length = 0, taken = 0;
    bool is_line = false;
    for (;;) {
        size_t there = input->end - input->start;
        const char *start = input->buffer + input->start;
        const char *found = there > seen ? memchr(start + seen, '\n', there - seen) : NULL;
        if (found) {
            is_line = true;
            length = found - start;
            taken = length + 1;
            if (length && start[length - 1] == '\r') length--;
        } else if (there > (size_t)longest) {
            problem = LOST;
            reason = "a line is too long";
        } else {
            seen = there;
            ssize_t more = fill(input, end, &problem, &reason);
            if (more > 0) continue;
            // The last line does not need a line break.
            if (!more && there) {
                is_line = true;
                length = taken = there;
            }
        }
        break;
    }
    result->problem = problem;
    result->reason = end_make_text_lossy(reason, -1);
    result->bytes = end_make_u8s((uint8_t *)input->buffer + input->start, length);
    result->is_line = is_line;
    input->start += taken;
}

void net_send(net_Output *handle, const end_u8s *bytes, int64_t limit, net_send_result *result) {
    Socket *socket = end_pointer(handle);
    int32_t problem = FINE;
    const char *reason = "";
    int64_t end = end_of(limit), at = 0;
    while (at < bytes->count) {
        ssize_t count = send(socket->fd, bytes->items + at, bytes->count - at, MSG_NOSIGNAL);
        if (count >= 0) {
            at += count;
        } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
            if (wait_until_ready(socket->fd, POLLOUT, end)) continue;
            problem = TOO_LATE;
            reason = "the other side did not take it in time";
            break;
        } else if (errno != EINTR) {
            problem = LOST;
            reason = strerror(errno);
            break;
        }
    }
    result->problem = problem;
    result->reason = end_make_text_lossy(reason, -1);
}

void net_shut(net_Output *handle) { shutdown(((Socket *)end_pointer(handle))->fd, SHUT_WR); }

bool net_hasNothing(net_Input *handle) {
    Input *input = end_pointer(handle);
    struct pollfd file = {input->socket->fd, POLLIN, 0};
    return input->start == input->end && !poll(&file, 1, 0);
}

void net_cut(net_Output *handle) { shutdown(((Socket *)end_pointer(handle))->fd, SHUT_RDWR); }

// Finds an address of this computer that works. Gives the socket, or -1.
static int bind_to(const char *host, int32_t port, int type, int32_t *found, const char **reason) {
    struct addrinfo *all = addresses_of(host, port, AF_UNSPEC, type, AI_PASSIVE, reason);
    int fd = -1, error = 0;
    for (struct addrinfo *one = all; one && fd < 0; one = one->ai_next) {
        fd = new_socket(one->ai_family, type);
        if (fd >= 0) {
            // Otherwise, a program cannot start again right after it ended.
            if (type == SOCK_STREAM) setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &(int){1}, sizeof(int));
            if (one->ai_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &(int){0}, sizeof(int));
            if (!bind(fd, one->ai_addr, one->ai_addrlen) && (type != SOCK_STREAM || !listen(fd, 1024))) break;
        }
        error = errno;
        if (fd >= 0) close(fd);
        fd = -1;
    }
    if (all) freeaddrinfo(all);
    if (fd < 0) {
        if (error) *reason = strerror(error);
        return -1;
    }
    struct sockaddr_storage address = {0};
    socklen_t size = sizeof address;
    char name[INET6_ADDRSTRLEN];
    getsockname(fd, (struct sockaddr *)&address, &size);
    *found = describe(&address, name, sizeof name);
    return fd;
}

void net_bind(const end_text *host, int32_t port, net_bind_result *result) {
    const char *reason = "";
    int32_t found = port;
    int fd = bind_to(end_c_text(host), port, SOCK_STREAM, &found, &reason);
    Listener *listener = allocate(sizeof *listener);
    if (fd >= 0 && pipe(listener->stop)) {
        reason = strerror(errno);
        close(fd);
        fd = -1;
    }
    result->socket = NULL;
    result->stopper = NULL;
    if (fd >= 0) {
        for (int i = 0; i < 2; i++) fcntl(listener->stop[i], F_SETFD, FD_CLOEXEC);
        listener->fd = fd;
        listener->owners = 2;
        result->socket = end_make_handle(listener, drop_listener);
        result->stopper = end_make_handle(listener, drop_listener);
    } else {
        free(listener);
    }
    result->reason = end_make_text_lossy(reason, -1);
    result->port = found;
}

void net_acceptOne(net_Waiting *handle, net_acceptOne_result *result) {
    Listener *listener = end_pointer(handle);
    char host[INET6_ADDRSTRLEN] = "";
    struct sockaddr_storage address = {0};
    int fd = -1;
    while (fd < 0) {
        struct pollfd files[2] = {{listener->stop[0], POLLIN, 0}, {listener->fd, POLLIN, 0}};
        wait_for(files, 2, -1);
        if (files[0].revents) break;
        socklen_t size = sizeof address;
        fd = accept(listener->fd, (struct sockaddr *)&address, &size);
        if (fd >= 0) break;
        // Too many are open, and some of them will be closed. Other errors are about a connection that is gone already.
        if (errno == EMFILE || errno == ENFILE || errno == ENOBUFS || errno == ENOMEM) {
            wait_until_ready(listener->stop[0], POLLIN, now() + 50000000);
        } else if (errno == EINVAL || errno == EBADF || errno == ENOTSOCK) {
            break;
        }
    }
    result->port = fd >= 0 ? describe(&address, host, sizeof host) : 0;
    result->host = end_make_text_lossy(host, -1);
    result->input = NULL;
    result->output = NULL;
    if (fd < 0) return;
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &(int){1}, sizeof(int));
#endif
    give_both(fd, &result->input, &result->output);
}

void net_stopWaiting(net_Stopper *handle) {
    Listener *listener = end_pointer(handle);
    while (write(listener->stop[1], "", 1) < 0 && errno == EINTR) {}
    // Those that wait already are refused as well.
    shutdown(listener->fd, SHUT_RDWR);
}

void net_bindMessages(const end_text *host, int32_t port, net_bindMessages_result *result) {
    const char *reason = "";
    int32_t found = port;
    int fd = bind_to(end_c_text(host), port, SOCK_DGRAM, &found, &reason);
    int *kept = NULL;
    if (fd >= 0) {
        kept = allocate(sizeof *kept);
        *kept = fd;
    }
    result->socket = end_make_handle(kept, release_messages);
    result->reason = end_make_text_lossy(reason, -1);
    result->port = found;
}

void net_sendMessage(net_Messages *handle, const end_text *host, int32_t port, const end_u8s *bytes, net_sendMessage_result *result) {
    int fd = *(int *)end_pointer(handle);
    const char *reason = "";
    struct sockaddr_storage own = {0};
    socklen_t size = sizeof own;
    getsockname(fd, (struct sockaddr *)&own, &size);
    int flags = own.ss_family == AF_INET6 ? AI_V4MAPPED : 0;
    struct addrinfo *all = addresses_of(end_c_text(host), port, own.ss_family, SOCK_DGRAM, flags, &reason);
    bool sent = false;
    while (all && !sent) {
        if (sendto(fd, bytes->items, bytes->count, MSG_NOSIGNAL, all->ai_addr, all->ai_addrlen) >= 0) {
            sent = true;
        } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
            wait_until_ready(fd, POLLOUT, -1);
        } else if (errno != EINTR) {
            reason = strerror(errno);
            break;
        }
    }
    if (all) freeaddrinfo(all);
    result->reason = end_make_text_lossy(reason, -1);
    result->sent = sent;
}

void net_receiveMessage(net_Messages *handle, int64_t limit, net_receiveMessage_result *result) {
    int fd = *(int *)end_pointer(handle);
    int64_t end = end_of(limit);
    int32_t problem = FINE;
    const char *reason = "";
    char host[INET6_ADDRSTRLEN] = "";
    struct sockaddr_storage address = {0};
    uint8_t *buffer = allocate(65536);
    ssize_t count;
    for (;;) {
        socklen_t size = sizeof address;
        count = recvfrom(fd, buffer, 65536, 0, (struct sockaddr *)&address, &size);
        if (count >= 0) break;
        if (errno == EINTR) continue;
        // On some systems, this is about a message that was sent before, and nobody got it.
        if (errno == ECONNREFUSED) continue;
        if (errno != EAGAIN && errno != EWOULDBLOCK) {
            problem = LOST;
            reason = strerror(errno);
        } else if (!wait_until_ready(fd, POLLIN, end)) {
            problem = TOO_LATE;
            reason = late;
        }
        if (problem) break;
    }
    result->problem = problem;
    result->reason = end_make_text_lossy(reason, -1);
    result->bytes = end_make_u8s(buffer, count > 0 ? count : 0);
    result->port = problem ? 0 : describe(&address, host, sizeof host);
    result->host = end_make_text_lossy(host, -1);
    free(buffer);
}

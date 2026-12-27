// A part of `net.c` for Linux, macOS and others like them.

#include <arpa/inet.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/socket.h>
#include <unistd.h>

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

typedef size_t Count;
enum { ONLY_SENDING = SHUT_WR, BOTH_WAYS = SHUT_RDWR };

static void start_sockets(void) {}
static int socket_error(void) { return errno; }
static const char *explain(int error) { return strerror(error); }
static const char *explain_lookup(int error, int number) { return error == EAI_SYSTEM ? strerror(number) : gai_strerror(error); }
static void close_socket(int fd) { close(fd); }
static void set_option(int fd, int level, int option, int value) { setsockopt(fd, level, option, &value, sizeof value); }
static void use_address_again(int fd) { set_option(fd, SOL_SOCKET, SO_REUSEADDR, 1); }
static ssize_t receive(int fd, void *bytes, size_t count) { return recv(fd, bytes, count, 0); }
static ssize_t transmit(int fd, const void *bytes, size_t count) { return send(fd, bytes, count, MSG_NOSIGNAL); }

// The error of a connection that was started before.
static int failure_of(int fd) {
    int error = 0;
    socklen_t size = sizeof error;
    getsockopt(fd, SOL_SOCKET, SO_ERROR, &error, &size);
    return error;
}

// Nothing waits in functions of the system, and other programs do not get it.
static void prepare(int fd) {
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
#ifdef SO_NOSIGPIPE
    set_option(fd, SOL_SOCKET, SO_NOSIGPIPE, 1);
#endif
}

#ifdef __linux__
// Those that wait already are refused as well.
static void refuse_others(int fd) { shutdown(fd, SHUT_RDWR); }
static void stop_listening(const int *fd) { (void)fd; }
#else
// Elsewhere, `shutdown` does nothing to a socket that listens. So whoever waits for connections closes it, as on Windows.
static void refuse_others(int fd) { (void)fd; }
static void stop_listening(int *fd) {
    if (*fd >= 0) close(*fd);
    *fd = -1;
}
#endif

// `shutdown` wakes up those that wait.
enum { NOTICES_CUTS_AFTER = 0 };

// Something that can be waited for together with sockets.
typedef struct {
    int ends[2];
} Signal;

static bool make_signal(Signal *signal) {
    if (pipe(signal->ends)) return false;
    for (int i = 0; i < 2; i++) fcntl(signal->ends[i], F_SETFD, FD_CLOEXEC);
    return true;
}

static void send_signal(Signal *signal) {
    while (write(signal->ends[1], "", 1) < 0 && errno == EINTR) {}
}

static int signal_socket(const Signal *signal) { return signal->ends[0]; }

static void close_signal(Signal *signal) {
    close(signal->ends[0]);
    close(signal->ends[1]);
}

// A part of `net.c` for Windows. The numbers of sockets always fit into an `int`.

#define WIN32_LEAN_AND_MEAN
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0a00
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>

#define MSG_NOSIGNAL 0

typedef int Count;
enum { ONLY_SENDING = SD_SEND, BOTH_WAYS = SD_BOTH };

static void start_library(void) {
    WSADATA about;
    if (WSAStartup(MAKEWORD(2, 2), &about)) end_stop_with("Windows does not give access to the network");
}

static void start_sockets(void) {
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, start_library);
}

static int number_of(int error) {
    switch (error) {
        case WSAEWOULDBLOCK:
        case WSAEINPROGRESS: return EAGAIN;
        case WSAEINTR: return EINTR;
        case WSAEINVAL: return EINVAL;
        case WSAENOTSOCK: return ENOTSOCK;
        case WSAEBADF: return EBADF;
        case WSAEMFILE: return EMFILE;
        case WSAENOBUFS: return ENOBUFS;
        case WSA_NOT_ENOUGH_MEMORY: return ENOMEM;
        case WSAEACCES: return EACCES;
        case WSAEADDRINUSE: return EADDRINUSE;
        case WSAEADDRNOTAVAIL: return EADDRNOTAVAIL;
        case WSAECONNREFUSED: return ECONNREFUSED;
        case WSAECONNRESET: return ECONNRESET;
        case WSAECONNABORTED: return ECONNABORTED;
        case WSAESHUTDOWN: return EPIPE;
        case WSAENOTCONN: return ENOTCONN;
        case WSAETIMEDOUT: return ETIMEDOUT;
        case WSAEHOSTUNREACH: return EHOSTUNREACH;
        case WSAENETUNREACH: return ENETUNREACH;
        case WSAENETDOWN: return ENETDOWN;
        case WSAEMSGSIZE: return EMSGSIZE;
        case WSAEAFNOSUPPORT: return EAFNOSUPPORT;
        default: return EIO;
    }
}

static int socket_error(void) { return number_of(WSAGetLastError()); }

// C knows no words for these there. They are the same as on Linux.
static const char *explain(int error) {
    switch (error) {
        case EADDRINUSE: return "Address already in use";
        case EADDRNOTAVAIL: return "Cannot assign requested address";
        case ECONNREFUSED: return "Connection refused";
        case ECONNRESET: return "Connection reset by peer";
        case ECONNABORTED: return "Software caused connection abort";
        case ENOTCONN: return "Transport endpoint is not connected";
        case ETIMEDOUT: return "Connection timed out";
        case EHOSTUNREACH: return "No route to host";
        case ENETUNREACH: return "Network is unreachable";
        case ENETDOWN: return "Network is down";
        case EMSGSIZE: return "Message too long";
        case EAFNOSUPPORT: return "Address family not supported by protocol";
        case ENOBUFS: return "No buffer space available";
        default: return strerror(error);
    }
}

static const char *explain_lookup(int error, int number) {
    (void)number;
    switch (error) {
        case EAI_NONAME: return "Name or service not known";
        case EAI_AGAIN: return "Temporary failure in name resolution";
        case EAI_FAIL: return "Non-recoverable failure in name resolution";
        case EAI_MEMORY: return "Memory allocation failure";
        case EAI_FAMILY: return "ai_family not supported";
        default: return "the name cannot be looked up";
    }
}

static void close_socket(int fd) { closesocket(fd); }
static void set_option(int fd, int level, int option, int value) { setsockopt(fd, level, option, (const char *)&value, sizeof value); }
// `SO_REUSEADDR` would let any other program take the messages for this one. An address is free again right after a program ended anyway.
static void use_address_again(int fd) { set_option(fd, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, 1); }

static int at_most(size_t count) { return count > 1 << 30 ? 1 << 30 : (int)count; }
static ssize_t receive(int fd, void *bytes, size_t count) {
    ssize_t found = recv(fd, bytes, at_most(count), 0);
    // After `shutdown`, this is the end as on other systems.
    return found < 0 && WSAGetLastError() == WSAESHUTDOWN ? 0 : found;
}
// In small parts, because Windows would take any amount at once, and keep all of it in the memory.
static ssize_t transmit(int fd, const void *bytes, size_t count) { return send(fd, bytes, count > 1 << 16 ? 1 << 16 : (int)count, 0); }

static int failure_of(int fd) {
    int error = 0, size = sizeof error;
    getsockopt(fd, SOL_SOCKET, SO_ERROR, (char *)&error, &size);
    return error ? number_of(error) : 0;
}

static void prepare(int fd) {
    SetHandleInformation((HANDLE)(intptr_t)fd, HANDLE_FLAG_INHERIT, 0);
    ioctlsocket(fd, FIONBIO, &(u_long){1});
}

// `WSAPoll` says nothing about a connection that failed, unless Windows is new enough.
static int poll_sockets(struct pollfd *files, int count, int milliseconds) {
    fd_set reading, writing, failing;
    FD_ZERO(&reading);
    FD_ZERO(&writing);
    FD_ZERO(&failing);
    for (int i = 0; i < count; i++) {
        files[i].revents = 0;
        if (files[i].events & POLLIN) FD_SET(files[i].fd, &reading);
        if (files[i].events & POLLOUT) {
            FD_SET(files[i].fd, &writing);
            FD_SET(files[i].fd, &failing);
        }
    }
    struct timeval time = {milliseconds / 1000, milliseconds % 1000 * 1000};
    int ready = select(0, &reading, &writing, &failing, milliseconds < 0 ? NULL : &time);
    for (int i = 0; ready > 0 && i < count; i++) {
        if (FD_ISSET(files[i].fd, &reading)) files[i].revents |= POLLIN;
        if (FD_ISSET(files[i].fd, &writing) || FD_ISSET(files[i].fd, &failing)) files[i].revents |= POLLOUT;
    }
    return ready;
}
#define poll poll_sockets

// Whoever waits for connections closes the socket, which `shutdown` would not do. Only the function that waits for them uses the socket, so nobody notices that it is closed.
static void refuse_others(int fd) { (void)fd; }
static void stop_listening(int *fd) {
    if (*fd >= 0) closesocket(*fd);
    *fd = -1;
}

// Milliseconds. `shutdown` does not wake up those that wait, so they look now and then.
enum { NOTICES_CUTS_AFTER = 250 };

// Only sockets can be waited for. This one sends a message to itself.
typedef struct {
    int fd;
} Signal;

static bool make_signal(Signal *signal) {
    struct sockaddr_in address = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    int size = sizeof address;
    signal->fd = (int)socket(AF_INET, SOCK_DGRAM, 0);
    if (signal->fd < 0) return false;
    prepare(signal->fd);
    struct sockaddr *own = (struct sockaddr *)&address;
    // Connected to itself, so that nobody else can send it something.
    if (!bind(signal->fd, own, size) && !getsockname(signal->fd, own, &size) && !connect(signal->fd, own, size)) return true;
    int error = WSAGetLastError();
    closesocket(signal->fd);
    WSASetLastError(error);
    return false;
}

static void send_signal(Signal *signal) { send(signal->fd, "", 1, 0); }
static int signal_socket(const Signal *signal) { return signal->fd; }
static void close_signal(Signal *signal) { closesocket(signal->fd); }

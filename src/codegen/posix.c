// The functions of `system.h` for Linux, macOS and others like them.

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

// Files

FILE *end_sys_open(const char *name, const char *mode) {
    FILE *file = fopen(name, mode);
    if (file) fcntl(fileno(file), F_SETFD, FD_CLOEXEC);
    return file;
}

int end_sys_kind(const char *name) {
    struct stat found;
    if (stat(name, &found)) return 0;
    return S_ISREG(found.st_mode) ? 1 : S_ISDIR(found.st_mode) ? 2 : 3;
}

bool end_sys_is_directory(FILE *file) {
    struct stat found;
    return !fstat(fileno(file), &found) && S_ISDIR(found.st_mode);
}

FILE *end_sys_new_beside(const char *target, char **name) {
    const char *slash = strrchr(target, '/');
    int length = slash ? (int)(slash - target) + 1 : 0;
    size_t size = length + 32;
    *name = malloc(size);
    if (!*name) end_panic("out of memory");
    snprintf(*name, size, "%.*s.end-part-XXXXXX", length, target);
    int file = mkstemp(*name);
    if (file < 0) return NULL;
    fcntl(file, F_SETFD, FD_CLOEXEC);
    return fdopen(file, "wb");
}

bool end_sys_copy_mode(FILE *from, FILE *to) {
    struct stat about;
    return !fstat(fileno(from), &about) && !fchmod(fileno(to), about.st_mode & 0777);
}

bool end_sys_replace(const char *name, const char *target) { return !rename(name, target); }
bool end_sys_remove_file(const char *name) { return !unlink(name); }
bool end_sys_remove_directory(const char *name) { return !rmdir(name); }
bool end_sys_make_directory(const char *name) { return !mkdir(name, 0777); }
size_t end_sys_root(const char *name) { return *name == '/'; }

// The two are the same.
end_sys_Listing *end_sys_list(const char *name) { return (end_sys_Listing *)opendir(name); }

const char *end_sys_next(end_sys_Listing *listing) {
    DIR *directory = (DIR *)listing;
    while (true) {
        errno = 0;
        struct dirent *entry = readdir(directory);
        if (!entry) {
            int error = errno;
            closedir(directory);
            errno = error;
            return NULL;
        }
        if (strcmp(entry->d_name, ".") && strcmp(entry->d_name, "..")) return entry->d_name;
    }
}

// Time

int64_t end_sys_now(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return time.tv_sec * 1000000000ll + time.tv_nsec;
}

void end_sys_time(int64_t *seconds, int32_t *nanoseconds) {
    struct timespec time;
    clock_gettime(CLOCK_REALTIME, &time);
    *seconds = time.tv_sec;
    *nanoseconds = (int32_t)time.tv_nsec;
}

int32_t end_sys_offset(int64_t seconds) {
    time_t time = seconds;
    struct tm local;
    return localtime_r(&time, &local) ? (int32_t)local.tm_gmtoff : 0;
}

void end_sys_init_cond(pthread_cond_t *cond) {
    pthread_condattr_t attributes;
    pthread_condattr_init(&attributes);
#ifndef __APPLE__
    pthread_condattr_setclock(&attributes, CLOCK_MONOTONIC);
#endif
    pthread_cond_init(cond, &attributes);
    pthread_condattr_destroy(&attributes);
}

void end_sys_wait(pthread_cond_t *cond, pthread_mutex_t *lock, int64_t end) {
    if (end == END_FOREVER) {
        pthread_cond_wait(cond, lock);
        return;
    }
#ifdef __APPLE__
    int64_t left = end - end_sys_now();
    if (left <= 0) return;
    struct timespec time = {left / 1000000000, left % 1000000000};
    pthread_cond_timedwait_relative_np(cond, lock, &time);
#else
    struct timespec time = {end / 1000000000, end % 1000000000};
    pthread_cond_timedwait(cond, lock, &time);
#endif
}

// The program itself

// A thread has only so much space for calls. Below that is a page that nothing can use, and functions with more than
// a page of variables touch every page of them. So a recursion that is too deep always ends with a signal.

static _Thread_local char *stack_end;
// Something that the function below can use instead of the full stack.
static _Thread_local void *signal_space;
// What was there before, such as that of a sanitizer, which releases it when the thread ends.
static _Thread_local stack_t previous_space;

enum { SIGNAL_STACK = 1 << 16 };

static void on_signal(int signal, siginfo_t *info, void *unused) {
    (void)unused;
    enum { NEAR = 1 << 20 };
    ptrdiff_t distance = (char *)info->si_addr - stack_end;
    if (stack_end && distance > -NEAR && distance < NEAR) {
        // If it cannot save what it printed, it ends without that.
        alarm(2);
        if (!ftrylockfile(stdout)) {
            fflush(stdout);
            funlockfile(stdout);
        }
        end_stack_overflow();
    }
    // Something else, so let it happen again without this function.
    struct sigaction normal = {.sa_handler = SIG_DFL};
    sigaction(signal, &normal, NULL);
}

void end_sys_watch_stack(void) {
#ifdef __APPLE__
    stack_end = (char *)pthread_get_stackaddr_np(pthread_self()) - pthread_get_stacksize_np(pthread_self());
#else
    pthread_attr_t attributes;
    size_t size;
    if (pthread_getattr_np(pthread_self(), &attributes)) return;
    void *end = NULL;
    pthread_attr_getstack(&attributes, &end, &size);
    pthread_attr_destroy(&attributes);
    stack_end = end;
#endif
    signal_space = malloc(SIGNAL_STACK);
    if (!signal_space) end_panic("out of memory");
    stack_t stack = {.ss_sp = signal_space, .ss_size = SIGNAL_STACK};
    sigaltstack(&stack, &previous_space);
}

void end_sys_unwatch_stack(void) {
    sigaltstack(&previous_space, NULL);
    free(signal_space);
}

static int argument_count;
static char **argument_values;

void end_sys_start(int count, char **values) {
    argument_count = count;
    argument_values = values;
    struct sigaction action = {.sa_sigaction = on_signal, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigaction(SIGSEGV, &action, NULL);
    sigaction(SIGBUS, &action, NULL);
}

bool end_sys_has_terminal(void) { return isatty(1); }

void end_sys_finish(void) {}

char **end_sys_arguments(int *count) {
    *count = argument_count;
    return argument_values;
}

char *end_sys_variable(const char *name) {
    const char *value = getenv(name);
    return value ? strdup(value) : NULL;
}

int end_sys_processors(void) { return (int)sysconf(_SC_NPROCESSORS_ONLN); }

void end_sys_pause(void) {
    for (;;) pause();
}

void end_sys_random(void *bytes, size_t count) {
    FILE *source = fopen("/dev/urandom", "rb");
    if (!source) end_panic("the system gives no random numbers");
    setvbuf(source, NULL, _IONBF, 0);
    if (fread(bytes, 1, count, source) != count) end_panic("the system gives no random numbers");
    fclose(source);
}

bool end_sys_typed_line(char **line, size_t *length) {
    (void)line, (void)length;
    return false;
}

// Other programs

extern char **environ;

// What a pipe gave so far.
typedef struct {
    int fd;
    char *bytes;
    size_t length, capacity;
} Collected;

// Only one at a time makes pipes, so that no other program gets them by accident.
static pthread_mutex_t process_lock = PTHREAD_MUTEX_INITIALIZER;

static bool make_pipe(int ends[2]) {
    if (pipe(ends)) return false;
    fcntl(ends[0], F_SETFD, FD_CLOEXEC);
    fcntl(ends[1], F_SETFD, FD_CLOEXEC);
    return true;
}

// The environment of this program with these variables, which belong to somebody else.
static char **with_variables(char **variables) {
    size_t count = 0, own = 0;
    while (environ && environ[own]) own++;
    char **all = variables;
    while (*all) all++;
    char **result = calloc(own + (all - variables) + 1, sizeof *result);
    if (!result) end_panic("out of memory");
    for (size_t i = 0; i < own; i++) {
        size_t name = strcspn(environ[i], "=") + 1;
        bool is_replaced = false;
        for (char **other = variables; *other; other++) is_replaced |= !strncmp(environ[i], *other, name);
        if (!is_replaced) result[count++] = environ[i];
    }
    for (char **variable = variables; *variable; variable++) {
        // The last one counts.
        size_t name = strcspn(*variable, "=") + 1;
        bool is_replaced = false;
        for (char **other = variable + 1; *other; other++) is_replaced |= !strncmp(*variable, *other, name);
        if (!is_replaced) result[count++] = *variable;
    }
    return result;
}

// A file that is gone when it is closed. With a pipe, the program and this one could wait for each other.
static int input_file(const char *input, size_t length) {
    FILE *file = tmpfile();
    if (!file) return -1;
    bool is_written = fwrite(input, 1, length, file) == length && !fflush(file);
    int fd = is_written ? dup(fileno(file)) : -1;
    fclose(file);
    if (fd < 0) return -1;
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    lseek(fd, 0, SEEK_SET);
    return fd;
}

// Reads until everything is closed. Whether that was in time.
static bool collect(Collected *pipes, int count, int64_t end) {
    while (true) {
        struct pollfd waiting[2];
        int open = 0;
        for (int i = 0; i < count; i++) {
            waiting[i] = (struct pollfd){pipes[i].fd, POLLIN, 0};
            open += pipes[i].fd >= 0;
        }
        if (!open) return true;
        int64_t left = end == END_FOREVER ? -1 : (end - end_sys_now() + 999999) / 1000000;
        if (end != END_FOREVER && left <= 0) return false;
        if (poll(waiting, count, left > INT32_MAX ? INT32_MAX : (int)left) < 0 && errno != EINTR) return true;
        for (int i = 0; i < count; i++) {
            if (pipes[i].fd < 0 || !waiting[i].revents) continue;
            Collected *to = &pipes[i];
            if (to->capacity - to->length < 65536) {
                to->capacity = to->capacity * 2 + 65536;
                to->bytes = realloc(to->bytes, to->capacity);
                if (!to->bytes) end_panic("out of memory");
            }
            ssize_t found = read(to->fd, to->bytes + to->length, to->capacity - to->length);
            if (found > 0) {
                to->length += found;
            } else if (!found || errno != EINTR) {
                close(to->fd);
                to->fd = -1;
            }
        }
    }
}

// Whether it ended in time.
static bool wait_for(pid_t process, int *status, int64_t end) {
    int64_t pause = 100000;
    while (true) {
        pid_t found = waitpid(process, status, end == END_FOREVER ? 0 : WNOHANG);
        if (found == process || (found < 0 && errno != EINTR)) return true;
        if (found || end == END_FOREVER) continue;
        int64_t left = end - end_sys_now();
        if (left <= 0) return false;
        if (left > pause) left = pause;
        nanosleep(&(struct timespec){left / 1000000000, left % 1000000000}, NULL);
        // Up to 10 ms
        if (pause < 10000000) pause *= 2;
    }
}

// Gives the number of an error.
static int start_process(pid_t *process, char **words, const char *directory, char **environment, int input, int output, int errors) {
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    if (input >= 0) posix_spawn_file_actions_adddup2(&actions, input, 0);
    if (output >= 0) posix_spawn_file_actions_adddup2(&actions, output, 1);
    if (errors >= 0) posix_spawn_file_actions_adddup2(&actions, errors, 2);
    int error = *directory ? posix_spawn_file_actions_addchdir_np(&actions, directory) : 0;
    if (!error) error = posix_spawnp(process, words[0], &actions, NULL, words, environment);
    posix_spawn_file_actions_destroy(&actions);
    return error;
}

static void close_all(int *files, int count) {
    for (int i = 0; i < count; i++) {
        if (files[i] >= 0) close(files[i]);
    }
}

int end_sys_run(char **words, char **variables, const char *directory, const char *input, size_t input_length, bool keeps_output,
                int64_t end, end_sys_Ended *result) {
    // Input, and both ends of the pipes for the output and the errors.
    int files[5] = {-1, -1, -1, -1, -1};
    pid_t process = 0;
    char **environment = with_variables(variables);
    pthread_mutex_lock(&process_lock);
    if (input) files[0] = input_file(input, input_length);
    else if (keeps_output) files[0] = open("/dev/null", O_RDONLY | O_CLOEXEC);
    bool is_ready = !(input || keeps_output) || files[0] >= 0;
    if (keeps_output) is_ready = is_ready && make_pipe(files + 1) && make_pipe(files + 3);
    int error = is_ready ? start_process(&process, words, directory, environment, files[0], files[2], files[4]) : errno;
    pthread_mutex_unlock(&process_lock);
    free(environment);
    if (error) {
        close_all(files, 5);
        return error;
    }
    // These belong to the other program now.
    int given[] = {files[0], files[2], files[4]};
    close_all(given, 3);

    end_start_waiting();
    Collected pipes[2] = {{files[1], NULL, 0, 0}, {files[3], NULL, 0, 0}};
    int status = 0;
    result->is_done = collect(pipes, 2, end) && wait_for(process, &status, end);
    if (!result->is_done) {
        kill(process, SIGKILL);
        wait_for(process, &status, END_FOREVER);
        close_all((int[]){pipes[0].fd, pipes[1].fd}, 2);
    }
    end_stop_waiting();
    result->code = WIFSIGNALED(status) ? 128 + WTERMSIG(status) : WEXITSTATUS(status);
    for (int i = 0; i < 2; i++) {
        result->bytes[i] = pipes[i].bytes;
        result->lengths[i] = pipes[i].length;
    }
    return 0;
}

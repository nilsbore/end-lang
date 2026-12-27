// A part of `files.c` for Linux, macOS and others like them.

#include <dirent.h>
#include <fcntl.h>
#include <limits.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif

// The name of a new file in the same directory as `path`, for `mkstemp`.
static char *name_beside(const char *path) {
    const char *slash = strrchr(path, '/');
    int length = slash ? (int)(slash - path) + 1 : 0;
    size_t size = length + 32;
    char *name = malloc(size);
    if (!name) end_stop_with("out of memory");
    snprintf(name, size, "%.*s.end-part-XXXXXX", length, path);
    return name;
}

static bool write_all(int file, const void *bytes, size_t count) {
    const char *at = bytes;
    while (count) {
        ssize_t written = write(file, at, count);
        if (written < 0 && errno == EINTR) continue;
        if (written < 0) return false;
        at += written, count -= written;
    }
    return true;
}

// So that the new name is still there after a power failure. Not all systems can do that, which is no problem of the file.
static void sync_directory_of(const char *path) {
    char *name = name_beside(path);
    char *end = strrchr(name, '/');
    if (end) end[1] = 0;
    int directory = open(end ? name : ".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (directory >= 0) {
        fsync(directory);
        close(directory);
    }
    free(name);
}

// Only if there is nothing at `target`.
static int rename_new(const char *source, const char *target) {
#ifdef __linux__
    if (!syscall(SYS_renameat2, AT_FDCWD, source, AT_FDCWD, target, 1 /* RENAME_NOREPLACE */)) return 0;
    if (errno != EINVAL && errno != ENOSYS) return -1;
#elif defined(__APPLE__)
    if (!renamex_np(source, target, RENAME_EXCL)) return 0;
    if (errno != ENOTSUP) return -1;
#endif
    // This disk cannot do it at once.
    struct stat about;
    if (!lstat(target, &about)) {
        errno = EEXIST;
        return -1;
    }
    return errno == ENOENT ? rename(source, target) : -1;
}

// Gives `part`, a complete file, its name. Removes it if that does not work.
static Outcome finish(char *part, const char *target, bool replaces) {
    Outcome outcome = FINE;
    if (replaces ? rename(part, target) : rename_new(part, target)) {
        outcome = target_error();
        unlink(part);
    }
    free(part);
    return outcome;
}

static Outcome copy_file(const char *source, const char *target, bool replaces) {
    int from = open(source, O_RDONLY | O_CLOEXEC);
    if (from < 0) return source_error();
    struct stat about, other;
    Outcome outcome = FINE;
    char *part = NULL, *buffer = NULL;
    int to = -1;
    if (fstat(from, &about)) {
        outcome = source_error();
    } else if (!S_ISREG(about.st_mode)) {
        outcome = (Outcome){S_ISDIR(about.st_mode) ? EISDIR : EINVAL, false};
    } else if (!stat(target, &other) && !replaces) {
        outcome = (Outcome){EEXIST, true};
    } else {
        part = name_beside(target);
        to = mkstemp(part);
        if (to < 0) {
            outcome = target_error();
            free(part);
            part = NULL;
        }
    }
    if (part) {
        const size_t size = 1 << 17;
        buffer = malloc(size);
        if (!buffer) end_stop_with("out of memory");
        while (!outcome.error) {
            ssize_t count = read(from, buffer, size);
            if (!count) break;
            if (count < 0 && errno == EINTR) continue;
            if (count < 0) outcome = source_error();
            else if (!write_all(to, buffer, count)) outcome = target_error();
        }
        if (!outcome.error && fchmod(to, about.st_mode & 0777)) outcome = target_error();
        if (close(to) && !outcome.error) outcome = target_error();
        free(buffer);
        if (outcome.error) {
            unlink(part);
            free(part);
        } else {
            outcome = finish(part, target, replaces);
        }
    }
    close(from);
    return outcome;
}

static Outcome move_file(const char *source, const char *target, bool replaces) {
    struct stat about;
    if (lstat(source, &about)) return source_error();
    if (!(replaces ? rename(source, target) : rename_new(source, target))) return FINE;
    // Something is wrong with one of them, and most likely with the target, since the other one is there.
    if (errno != EXDEV || !S_ISREG(about.st_mode)) return target_error();
    // To another disk
    Outcome outcome = copy_file(source, target, replaces);
    if (!outcome.error && unlink(source)) return source_error();
    return outcome;
}

static Outcome replace_file(const char *path, const void *bytes, size_t count) {
    // A link stays one, and what it leads to is replaced.
    char *real = realpath(path, NULL);
    const char *target = real ? real : path;
    struct stat about;
    bool is_there = !stat(target, &about);
    Outcome outcome = FINE;
    char *part = NULL;
    if (is_there && !S_ISREG(about.st_mode)) {
        outcome = (Outcome){S_ISDIR(about.st_mode) ? EISDIR : EINVAL, true};
    } else {
        part = name_beside(target);
        int file = mkstemp(part);
        if (file < 0) {
            outcome = target_error();
        } else {
            mode_t mask = umask(0);
            umask(mask);
            if (!write_all(file, bytes, count) || fchmod(file, is_there ? about.st_mode & 0777 : 0666 & ~mask) || fsync(file)) {
                outcome = target_error();
            }
            if (close(file) && !outcome.error) outcome = target_error();
            if (outcome.error) unlink(part);
        }
        if (outcome.error) {
            free(part);
        } else {
            outcome = finish(part, target, true);
            if (!outcome.error) sync_directory_of(target);
        }
    }
    free(real);
    return outcome;
}

// Removes what has this name in an open directory. Never goes through a link, also if somebody puts one there in the meantime. `place` is
// where the first problem was.
static int remove_in(int directory, const char *name, const char *shown, char **place) {
    int inside = openat(directory, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    int error = 0;
    if (inside < 0) {
        if (errno != ENOTDIR && errno != ELOOP && errno != EMLINK && errno != EACCES) error = errno;
        // A file or a link, or a directory that cannot be opened but may be empty
        else if (!unlinkat(directory, name, 0)) return 0;
        else if (errno != EISDIR && errno != EPERM) error = errno;
        else if (unlinkat(directory, name, AT_REMOVEDIR)) error = errno == ENOTEMPTY ? EACCES : errno;
        else return 0;
        if (!*place) *place = strdup(shown);
        return error;
    }
    DIR *entries = fdopendir(inside);
    if (!entries) {
        error = errno;
        close(inside);
        return error;
    }
    struct dirent *entry;
    // A failure does not keep the others from being removed.
    while ((entry = readdir(entries))) {
        if (!strcmp(entry->d_name, ".") || !strcmp(entry->d_name, "..")) continue;
        size_t size = strlen(shown) + strlen(entry->d_name) + 2;
        char *path = malloc(size);
        if (!path) end_stop_with("out of memory");
        snprintf(path, size, "%s/%s", shown, entry->d_name);
        int found = remove_in(dirfd(entries), entry->d_name, path, place);
        if (!error) error = found;
        free(path);
    }
    closedir(entries);
    if (error) return error;
    if (!unlinkat(directory, name, AT_REMOVEDIR)) return 0;
    error = errno;
    if (!*place) *place = strdup(shown);
    return error;
}

static int remove_all(const char *name, char **place) { return remove_in(AT_FDCWD, name, name, place); }

static int look_at(const char *name, Info *info) {
    struct stat about, link;
    if (lstat(name, &link) || stat(name, &about)) return errno;
    info->kind = S_ISREG(about.st_mode) ? 1 : S_ISDIR(about.st_mode) ? 2 : 3;
    info->size = about.st_size;
#ifdef __APPLE__
    struct timespec time = about.st_mtimespec;
#else
    struct timespec time = about.st_mtim;
#endif
    info->seconds = time.tv_sec;
    info->nanoseconds = (int32_t)time.tv_nsec;
    info->mode = about.st_mode & 0777;
    info->is_link = S_ISLNK(link.st_mode);
    return 0;
}

static Outcome set_mode(const char *name, int mode) { return chmod(name, mode & 0777) ? source_error() : FINE; }

static Outcome set_time(const char *name, int64_t seconds, int32_t nanoseconds) {
    // Not when it was read for the last time
    struct timespec times[2] = {{.tv_nsec = UTIME_OMIT}, {.tv_sec = seconds, .tv_nsec = nanoseconds}};
    return utimensat(AT_FDCWD, name, times, 0) ? source_error() : FINE;
}

static int read_link(const char *name, char **target) {
    for (size_t size = 256;; size *= 2) {
        char *text = malloc(size);
        if (!text) end_stop_with("out of memory");
        ssize_t length = readlink(name, text, size);
        int error = errno;
        if (length >= 0 && (size_t)length < size) {
            text[length] = 0;
            *target = text;
            return 0;
        }
        free(text);
        // This is what it says about other files.
        if (length < 0) return error == EINVAL ? 0 : error;
    }
}

static int make_temporary(char **name) {
    const char *around = getenv("TMPDIR");
    if (!around || !*around) around = "/tmp";
    size_t size = strlen(around) + 12;
    *name = malloc(size);
    if (!*name) end_stop_with("out of memory");
    snprintf(*name, size, "%s/end-XXXXXX", around);
    if (mkdtemp(*name)) return 0;
    int error = errno;
    // The message should be about where it cannot be made.
    strcpy(*name, around);
    return error;
}

static char *working_directory(void) { return getcwd(NULL, 0); }
static char *real_path(const char *name) { return realpath(name, NULL); }
static Outcome link_to(const char *link, const char *target) { return symlink(target, link) ? target_error() : FINE; }

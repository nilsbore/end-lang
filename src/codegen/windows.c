// The functions of `system.h` for Windows 10 and later, compiled with MinGW. This is not a part of `runtime.c`, because `windows.h` has
// names for thousands of things, such as `OpenFile` and `near`.

#define WIN32_LEAN_AND_MEAN
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0a00
#include <windows.h>
#include <bcrypt.h>
#include <errno.h>
#include <fcntl.h>
#include <io.h>
#include <process.h>
#include <stdlib.h>
#include <string.h>

#ifndef ENABLE_VIRTUAL_TERMINAL_PROCESSING
#define ENABLE_VIRTUAL_TERMINAL_PROCESSING 4
#endif

static void *allocate(size_t size) {
    void *memory = calloc(1, size ? size : 1);
    if (!memory) end_panic("out of memory");
    return memory;
}

// Texts
//
// Windows has them in UTF-16, and does not check that they are valid. What has no partner there becomes three bytes that are not valid
// UTF-8 either. So whoever needs a valid text finds out, and everything else still means the same file.

wchar_t *end_sys_wide(const char *text) {
    const unsigned char *at = (const unsigned char *)text;
    wchar_t *wide = allocate((strlen(text) + 1) * sizeof *wide), *to = wide;
    while (*at) {
        int more = *at < 0x80 ? 0 : *at < 0xe0 ? 1 : *at < 0xf0 ? 2 : 3;
        uint32_t c = more ? *at & (0x3f >> more) : *at;
        at++;
        for (; more && *at; more--) c = c << 6 | (*at++ & 0x3f);
        if (c >= 0x10000) {
            *to++ = (wchar_t)(0xd7c0 + (c >> 10));
            *to++ = (wchar_t)(0xdc00 + (c & 0x3ff));
        } else {
            *to++ = (wchar_t)c;
        }
    }
    return wide;
}

char *end_sys_narrow(const wchar_t *text) {
    unsigned char *narrow = allocate(3 * wcslen(text) + 1), *to = narrow;
    while (*text) {
        uint32_t c = *text++;
        if (c >= 0xd800 && c < 0xdc00 && *text >= 0xdc00 && *text < 0xe000) c = 0x10000 + ((c - 0xd800) << 10) + (*text++ - 0xdc00);
        if (c < 0x80) {
            *to++ = (unsigned char)c;
            continue;
        }
        int more = c < 0x800 ? 1 : c < 0x10000 ? 2 : 3;
        *to++ = (unsigned char)((more == 1 ? 0xc0 : more == 2 ? 0xe0 : 0xf0) | c >> 6 * more);
        while (more--) *to++ = (unsigned char)(0x80 | (c >> 6 * more & 0x3f));
    }
    return (char *)narrow;
}

int end_sys_error(unsigned long error) {
    switch (error) {
        case ERROR_SUCCESS: return 0;
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:
        case ERROR_INVALID_DRIVE:
        case ERROR_BAD_NETPATH:
        case ERROR_BAD_NET_NAME:
        case ERROR_BAD_PATHNAME:
        case ERROR_NOT_READY: return ENOENT;
        case ERROR_INVALID_NAME: return EINVAL;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:
        case ERROR_LOCK_VIOLATION:
        case ERROR_WRITE_PROTECT:
        case ERROR_CANNOT_MAKE:
        case ERROR_CURRENT_DIRECTORY:
        case ERROR_USER_MAPPED_FILE:
        case ERROR_ELEVATION_REQUIRED:
        case ERROR_DELETE_PENDING:
        case ERROR_CANT_ACCESS_FILE: return EACCES;
        case ERROR_PRIVILEGE_NOT_HELD: return EPERM;
        case ERROR_FILE_EXISTS:
        case ERROR_ALREADY_EXISTS: return EEXIST;
        case ERROR_DIRECTORY: return ENOTDIR;
        case ERROR_DIR_NOT_EMPTY: return ENOTEMPTY;
        case ERROR_NOT_SAME_DEVICE: return EXDEV;
        case ERROR_DISK_FULL:
        case ERROR_HANDLE_DISK_FULL: return ENOSPC;
        case ERROR_TOO_MANY_OPEN_FILES: return EMFILE;
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY: return ENOMEM;
        case ERROR_FILENAME_EXCED_RANGE: return ENAMETOOLONG;
        case ERROR_BAD_EXE_FORMAT: return ENOEXEC;
        case ERROR_BROKEN_PIPE:
        case ERROR_NO_DATA: return EPIPE;
        case ERROR_INVALID_PARAMETER: return EINVAL;
        default: return EIO;
    }
}

// Files

// The whole path with `\`, as Windows writes it.
static wchar_t *full_name(const wchar_t *name) {
    DWORD size = GetFullPathNameW(name, 0, NULL, NULL);
    wchar_t *full = allocate((size + 1) * sizeof *full);
    if (!size || GetFullPathNameW(name, size + 1, full, NULL) > size) *full = 0;
    return full;
}

wchar_t *end_sys_wide_name(const char *name) {
    wchar_t *wide = end_sys_wide(name);
    // Longer ones only work with something in front, and then Windows takes all of it as it is.
    if (wcslen(wide) < 240 && *wide) {
        DWORD size = GetFullPathNameW(wide, 0, NULL, NULL);
        if (size < 240) return wide;
    }
    if (!*wide || !wcsncmp(wide, L"\\\\?\\", 4) || !wcsncmp(wide, L"//?/", 4)) return wide;
    wchar_t *full = full_name(wide);
    bool is_share = full[0] == '\\' && full[1] == '\\';
    if (!*full || !wcsncmp(full, L"\\\\.\\", 4)) {
        free(full);
        return wide;
    }
    free(wide);
    wchar_t *longer = allocate((wcslen(full) + 9) * sizeof *longer);
    wcscpy(longer, is_share ? L"\\\\?\\UNC\\" : L"\\\\?\\");
    wcscat(longer, is_share ? full + 2 : full);
    free(full);
    return longer;
}

static bool fails_with(int error) {
    errno = error;
    return false;
}

// Frees the name.
static bool done(bool is_fine, wchar_t *name) {
    DWORD error = GetLastError();
    free(name);
    return is_fine || fails_with(end_sys_error(error));
}

// What a link leads to, if it is one.
static HANDLE look_at(const wchar_t *name) {
    return CreateFileW(name, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
}

static int kind_of(HANDLE file) {
    BY_HANDLE_FILE_INFORMATION about;
    if (GetFileType(file) != FILE_TYPE_DISK) return 3;
    return GetFileInformationByHandle(file, &about) && about.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 2 : 1;
}

static int kind_of_name(const wchar_t *name) {
    HANDLE file = look_at(name);
    if (file != INVALID_HANDLE_VALUE) {
        int kind = kind_of(file);
        CloseHandle(file);
        return kind;
    }
    // It can be there, but not be opened at all.
    DWORD error = GetLastError();
    if (error != ERROR_ACCESS_DENIED && error != ERROR_SHARING_VIOLATION) return 0;
    DWORD found = GetFileAttributesW(name);
    return found == INVALID_FILE_ATTRIBUTES ? 0 : found & FILE_ATTRIBUTE_DIRECTORY ? 2 : 1;
}

int end_sys_kind(const char *name) {
    wchar_t *wide = end_sys_wide_name(name);
    int kind = kind_of_name(wide);
    free(wide);
    return kind;
}

// With the name as it is. Unlike `_wfopen`, others can rename or remove the file in the meantime, as on other systems.
static FILE *open_wide(const wchar_t *name, char mode, DWORD how) {
    DWORD access = mode == 'r' ? GENERIC_READ : mode == 'w' ? GENERIC_WRITE : FILE_GENERIC_WRITE & ~FILE_WRITE_DATA;
    HANDLE file = CreateFileW(name, access, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, how, FILE_ATTRIBUTE_NORMAL, NULL);
    if (file == INVALID_HANDLE_VALUE) {
        DWORD error = GetLastError();
        errno = error == ERROR_ACCESS_DENIED && kind_of_name(name) == 2 ? EISDIR : end_sys_error(error);
        return NULL;
    }
    int number = _open_osfhandle((intptr_t)file, _O_BINARY | _O_NOINHERIT | (mode == 'r' ? _O_RDONLY : mode == 'w' ? _O_WRONLY : _O_WRONLY | _O_APPEND));
    if (number < 0) {
        CloseHandle(file);
        errno = EMFILE;
        return NULL;
    }
    FILE *stream = _fdopen(number, mode == 'r' ? "rb" : mode == 'w' ? "wb" : "ab");
    if (!stream) {
        _close(number);
        errno = EMFILE;
    }
    return stream;
}

FILE *end_sys_open(const char *name, const char *mode) {
    wchar_t *wide = end_sys_wide_name(name);
    FILE *file = open_wide(wide, *mode, *mode == 'r' ? OPEN_EXISTING : *mode == 'w' ? CREATE_ALWAYS : OPEN_ALWAYS);
    int error = errno;
    free(wide);
    errno = error;
    return file;
}

// Those cannot be opened.
bool end_sys_is_directory(FILE *file) {
    (void)file;
    return false;
}

FILE *end_sys_new_beside(const char *target, char **name) {
    size_t length = strlen(target);
    while (length && target[length - 1] != '/' && target[length - 1] != '\\') length--;
    size_t size = length + 40;
    *name = allocate(size);
    for (int tries = 0;; tries++) {
        uint64_t number;
        end_sys_random(&number, sizeof number);
        snprintf(*name, size, "%.*s.end-part-%016llx", (int)length, target, (unsigned long long)number);
        wchar_t *wide = end_sys_wide_name(*name);
        FILE *file = open_wide(wide, 'w', CREATE_NEW);
        int error = errno;
        free(wide);
        errno = error;
        if (file || error != EEXIST || tries == 100) return file;
    }
}

// It gets the rights that the directory gives to its files.
bool end_sys_copy_mode(FILE *from, FILE *to) {
    (void)from, (void)to;
    return true;
}

// The new way of Windows 10, which also works while others read the old file.
static bool rename_over(const wchar_t *from, const wchar_t *to) {
    HANDLE file = CreateFileW(from, DELETE | SYNCHRONIZE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING,
                              FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (file == INVALID_HANDLE_VALUE) return false;
    wchar_t *full = full_name(to);
    size_t length = wcslen(full) * sizeof *full, size = sizeof(FILE_RENAME_INFO) + length;
    FILE_RENAME_INFO *about = allocate(size);
    // FILE_RENAME_FLAG_REPLACE_IF_EXISTS and FILE_RENAME_FLAG_POSIX_SEMANTICS, which are in the same place as `ReplaceIfExists`
    *(DWORD *)about = 1 | 2;
    about->FileNameLength = (DWORD)length;
    memcpy(about->FileName, full, length);
    bool is_fine = SetFileInformationByHandle(file, 22 /* FileRenameInfoEx */, about, (DWORD)size);
    free(about);
    free(full);
    CloseHandle(file);
    return is_fine;
}

bool end_sys_replace(const char *name, const char *target) {
    wchar_t *from = end_sys_wide_name(name), *to = end_sys_wide_name(target);
    bool is_fine = rename_over(from, to);
    DWORD error = 0;
    // Not all disks can do that. Then somebody who only has a short look at the old file, such as a virus scanner, is in the way.
    for (int tries = 0; !is_fine && tries < 10; tries++) {
        if (tries) Sleep(1 << (tries > 5 ? 5 : tries));
        is_fine = MoveFileExW(from, to, MOVEFILE_REPLACE_EXISTING);
        error = GetLastError();
        if ((error != ERROR_ACCESS_DENIED && error != ERROR_SHARING_VIOLATION) || kind_of_name(to) != 1) break;
    }
    // A file cannot replace a directory.
    if (!is_fine && error == ERROR_ACCESS_DENIED && kind_of_name(to) == 2) error = 0;
    free(from);
    free(to);
    return is_fine || fails_with(error ? end_sys_error(error) : EISDIR);
}

// A file that can only be read can be removed all the same, as on other systems, where only its directory counts.
static bool remove_any(const wchar_t *name, bool is_directory) {
    BOOL (WINAPI *remove)(LPCWSTR) = is_directory ? RemoveDirectoryW : DeleteFileW;
    if (remove(name)) return true;
    DWORD error = GetLastError(), about = GetFileAttributesW(name);
    if (error == ERROR_ACCESS_DENIED && about != INVALID_FILE_ATTRIBUTES && about & FILE_ATTRIBUTE_READONLY) {
        SetFileAttributesW(name, about & ~FILE_ATTRIBUTE_READONLY);
        if (remove(name)) return true;
        error = GetLastError();
        SetFileAttributesW(name, about);
    }
    SetLastError(error);
    return false;
}

bool end_sys_remove_file(const char *name) {
    wchar_t *wide = end_sys_wide_name(name);
    DWORD about = GetFileAttributesW(wide);
    bool is_directory = about != INVALID_FILE_ATTRIBUTES && about & FILE_ATTRIBUTE_DIRECTORY;
    if (is_directory && !(about & FILE_ATTRIBUTE_REPARSE_POINT)) {
        free(wide);
        return fails_with(EISDIR);
    }
    return done(remove_any(wide, is_directory), wide);
}

bool end_sys_remove_directory(const char *name) {
    wchar_t *wide = end_sys_wide_name(name);
    DWORD about = GetFileAttributesW(wide);
    if (about != INVALID_FILE_ATTRIBUTES && (!(about & FILE_ATTRIBUTE_DIRECTORY) || about & FILE_ATTRIBUTE_REPARSE_POINT)) {
        free(wide);
        return fails_with(ENOTDIR);
    }
    return done(remove_any(wide, true), wide);
}

bool end_sys_make_directory(const char *name) {
    wchar_t *wide = end_sys_wide_name(name);
    return done(CreateDirectoryW(wide, NULL), wide);
}

static bool is_slash(char c) { return c == '/' || c == '\\'; }

size_t end_sys_root(const char *name) {
    if (is_slash(name[0]) && is_slash(name[1])) {
        // `//computer/share/`
        size_t length = 2;
        for (int parts = 0; parts < 2; parts++) {
            while (name[length] && !is_slash(name[length])) length++;
            if (name[length]) length++;
        }
        return length;
    }
    if (*name && name[1] == ':') return is_slash(name[2]) ? 3 : 2;
    return is_slash(*name);
}

struct end_sys_Listing {
    HANDLE search;
    WIN32_FIND_DATAW found;
    bool is_new;
    char *name;
};

end_sys_Listing *end_sys_list(const char *name) {
    size_t size = strlen(name) + 3;
    char *pattern = allocate(size);
    snprintf(pattern, size, "%s/*", name);
    // For an empty name, that would be the root.
    wchar_t *wide = *name ? end_sys_wide_name(pattern) : end_sys_wide("");
    free(pattern);
    end_sys_Listing *listing = allocate(sizeof *listing);
    listing->search = FindFirstFileW(wide, &listing->found);
    listing->is_new = true;
    DWORD error = GetLastError();
    free(wide);
    if (listing->search == INVALID_HANDLE_VALUE) {
        // A disk without any files does not even have a `.`.
        int kind = end_sys_kind(name);
        if (error == ERROR_FILE_NOT_FOUND && kind == 2) return listing;
        free(listing);
        errno = kind == 1 ? ENOTDIR : end_sys_error(error);
        return NULL;
    }
    return listing;
}

const char *end_sys_next(end_sys_Listing *listing) {
    free(listing->name);
    listing->name = NULL;
    while (listing->search != INVALID_HANDLE_VALUE) {
        if (!listing->is_new && !FindNextFileW(listing->search, &listing->found)) break;
        listing->is_new = false;
        const wchar_t *name = listing->found.cFileName;
        if (!wcscmp(name, L".") || !wcscmp(name, L"..")) continue;
        return listing->name = end_sys_narrow(name);
    }
    DWORD error = listing->search == INVALID_HANDLE_VALUE ? ERROR_NO_MORE_FILES : GetLastError();
    if (listing->search != INVALID_HANDLE_VALUE) FindClose(listing->search);
    free(listing);
    errno = error == ERROR_NO_MORE_FILES ? 0 : end_sys_error(error);
    return NULL;
}

// Time

int64_t end_sys_now(void) {
    static int64_t known;
    int64_t frequency = __atomic_load_n(&known, __ATOMIC_RELAXED);
    LARGE_INTEGER value;
    if (!frequency) {
        QueryPerformanceFrequency(&value);
        frequency = value.QuadPart;
        __atomic_store_n(&known, frequency, __ATOMIC_RELAXED);
    }
    QueryPerformanceCounter(&value);
    return value.QuadPart / frequency * 1000000000 + value.QuadPart % frequency * 1000000000 / frequency;
}

// Windows counts steps of 100 ns since 1601.
#define STEPS INT64_C(10000000)
#define SINCE_1601 INT64_C(11644473600)

static int64_t steps_of(FILETIME time) { return (int64_t)((uint64_t)time.dwHighDateTime << 32 | time.dwLowDateTime); }

void end_sys_time(int64_t *seconds, int32_t *nanoseconds) {
    FILETIME time;
    GetSystemTimePreciseAsFileTime(&time);
    *seconds = steps_of(time) / STEPS - SINCE_1601;
    *nanoseconds = (int32_t)(steps_of(time) % STEPS) * 100;
}

int32_t end_sys_offset(int64_t seconds) {
    // Windows knows nothing about other times.
    if (seconds < -SINCE_1601 + 86400 || seconds > INT64_C(253402300799)) return 0;
    uint64_t steps = (uint64_t)(seconds + SINCE_1601) * STEPS;
    FILETIME time = {(DWORD)steps, (DWORD)(steps >> 32)}, local_time;
    SYSTEMTIME utc, local;
    TIME_ZONE_INFORMATION zone;
    // With the rules of that year
    if (!FileTimeToSystemTime(&time, &utc) || !GetTimeZoneInformationForYear(utc.wYear, NULL, &zone)) return 0;
    if (!SystemTimeToTzSpecificLocalTime(&zone, &utc, &local) || !SystemTimeToFileTime(&local, &local_time)) return 0;
    return (int32_t)(steps_of(local_time) / STEPS - SINCE_1601 - seconds);
}

void end_sys_init_cond(pthread_cond_t *cond) { pthread_cond_init(cond, NULL); }

void end_sys_wait(pthread_cond_t *cond, pthread_mutex_t *lock, int64_t end) {
    if (end == END_FOREVER) {
        pthread_cond_wait(cond, lock);
        return;
    }
    int64_t left = end - end_sys_now();
    if (left <= 0) return;
    // Rounded up, since it would come back too early otherwise, again and again
    left += 999999;
    struct timespec time = {left / 1000000000, (long)(left % 1000000000)};
    pthread_cond_timedwait_relative_np(cond, lock, &time);
}

// The program itself

static UINT old_output_page, old_input_page;

// If nothing else ends the program in time.
static DWORD WINAPI end_soon(void *unused) {
    (void)unused;
    Sleep(2000);
    TerminateProcess(GetCurrentProcess(), 101);
    return 0;
}

static void after_overflow(void) {
    // Another thread can have the lock of the output, and wait for something. Then the program ends without what is left of it.
    CloseHandle(CreateThread(NULL, 0, end_soon, NULL, 0, NULL));
    fflush(stdout);
    end_stack_overflow();
}

// There is hardly any space left for this. So the thread goes on with the function above, a bit further up on its stack. What is there belongs
// to the last calls, which never go on.
static LONG WINAPI on_exception(EXCEPTION_POINTERS *about) {
    if (about->ExceptionRecord->ExceptionCode != EXCEPTION_STACK_OVERFLOW) return EXCEPTION_CONTINUE_SEARCH;
    CONTEXT *thread = about->ContextRecord;
    uintptr_t top = (uintptr_t)((NT_TIB *)NtCurrentTeb())->StackBase - 4096;
#ifdef __aarch64__
    uintptr_t place = thread->Sp + (256 << 10);
    thread->Sp = (place < top ? place : top) & ~(uintptr_t)15;
    thread->Pc = (uintptr_t)after_overflow;
#else
    uintptr_t place = thread->Rsp + (256 << 10);
    // As if something had called it
    thread->Rsp = ((place < top ? place : top) & ~(uintptr_t)15) - 8;
    thread->Rip = (uintptr_t)after_overflow;
#endif
    return EXCEPTION_CONTINUE_EXECUTION;
}

bool end_sys_has_terminal(void) { return _isatty(1); }

void end_sys_start(int count, char **values) {
    // These are in the character set of this computer, which does not have all characters. See `end_sys_arguments`.
    (void)count, (void)values;
    // Otherwise, each `\n` would become `\r\n`.
    _setmode(0, _O_BINARY);
    _setmode(1, _O_BINARY);
    _setmode(2, _O_BINARY);
    old_output_page = GetConsoleOutputCP();
    old_input_page = GetConsoleCP();
    if (old_output_page) SetConsoleOutputCP(CP_UTF8);
    // So that programs can use colors
    DWORD mode;
    HANDLE output = GetStdHandle(STD_OUTPUT_HANDLE);
    if (GetConsoleMode(output, &mode)) SetConsoleMode(output, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);
    AddVectoredExceptionHandler(1, on_exception);
    atexit(end_sys_finish);
}

// The console is not ours alone, so whoever uses it next gets it back as it was.
void end_sys_finish(void) {
    if (old_output_page) SetConsoleOutputCP(old_output_page);
}

// The rules are those of all programs that are made with C: a `\` only means something in front of a `"`.
char **end_sys_arguments(int *count) {
    static char **arguments;
    static int number;
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lock);
    if (!arguments) {
        const wchar_t *at = GetCommandLineW();
        size_t size = wcslen(at) + 1;
        char **found = allocate((size + 1) * sizeof *found);
        wchar_t *word = allocate(size * sizeof *word);
        while (*at) {
            size_t length = 0;
            bool is_quoted = false;
            while (*at && (is_quoted || (*at != ' ' && *at != '\t'))) {
                size_t slashes = 0;
                // The name of the program has no such rules.
                while (number && at[slashes] == '\\') slashes++;
                if (slashes) {
                    bool is_before_quote = at[slashes] == '"';
                    for (size_t i = 0; i < (is_before_quote ? slashes / 2 : slashes); i++) word[length++] = '\\';
                    at += slashes;
                    if (is_before_quote && slashes % 2) word[length++] = *at++;
                } else if (*at == '"') {
                    // Two of them inside of a quoted part are one.
                    if (number && is_quoted && at[1] == '"') word[length++] = *at++;
                    else is_quoted = !is_quoted;
                    at++;
                } else {
                    word[length++] = *at++;
                }
            }
            word[length] = 0;
            found[number++] = end_sys_narrow(word);
            while (*at == ' ' || *at == '\t') at++;
        }
        free(word);
        arguments = found;
    }
    pthread_mutex_unlock(&lock);
    *count = number;
    return arguments;
}

char *end_sys_variable(const char *name) {
    wchar_t *wide = end_sys_wide(name), *value = NULL;
    DWORD size = 128, needed;
    // It can become longer in between.
    do {
        free(value);
        value = allocate(size * sizeof *value);
        SetLastError(0);
        needed = GetEnvironmentVariableW(wide, value, size);
        if (needed < size) break;
        size = needed + 1;
    } while (true);
    bool is_set = needed || GetLastError() != ERROR_ENVVAR_NOT_FOUND;
    char *found = is_set ? end_sys_narrow(value) : NULL;
    free(wide);
    free(value);
    return found;
}

int end_sys_processors(void) { return (int)GetActiveProcessorCount(ALL_PROCESSOR_GROUPS); }

void end_sys_pause(void) {
    for (;;) Sleep(INFINITE);
}

void end_sys_random(void *bytes, size_t count) {
    if (BCryptGenRandom(NULL, bytes, (ULONG)count, BCRYPT_USE_SYSTEM_PREFERRED_RNG)) end_panic("the system gives no random numbers");
}

void end_sys_watch_stack(void) {
    // For `on_exception`
    ULONG size = 1 << 14;
    SetThreadStackGuarantee(&size);
}

void end_sys_unwatch_stack(void) {}

// What is typed comes in UTF-16, and only `ReadConsoleW` gives all of it.
bool end_sys_typed_line(char **line, size_t *length) {
    HANDLE input = GetStdHandle(STD_INPUT_HANDLE);
    DWORD mode;
    *line = NULL;
    *length = 0;
    if (!GetConsoleMode(input, &mode)) return false;
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lock);
    size_t used = 0, capacity = 256;
    wchar_t *text = allocate(capacity * sizeof *text);
    while (true) {
        DWORD count = 0;
        if (!ReadConsoleW(input, text + used, (DWORD)(capacity - used - 1), &count, NULL) || !count) break;
        used += count;
        if (text[used - 1] == '\n') break;
        if (capacity - used < 2) {
            capacity *= 2;
            text = realloc(text, capacity * sizeof *text);
            if (!text) end_panic("out of memory");
        }
    }
    pthread_mutex_unlock(&lock);
    text[used] = 0;
    // Ctrl+Z at the start of a line is the end.
    if (used && *text != 0x1a) {
        *line = end_sys_narrow(text);
        *length = strlen(*line);
    }
    free(text);
    return true;
}

// Other programs

typedef struct {
    wchar_t *text;
    size_t length, capacity;
} Line;

static void add(Line *line, const wchar_t *text, size_t length) {
    if (line->capacity - line->length <= length) {
        line->capacity = 2 * line->capacity + length + 256;
        line->text = realloc(line->text, line->capacity * sizeof *line->text);
        if (!line->text) end_panic("out of memory");
    }
    memcpy(line->text + line->length, text, length * sizeof *text);
    line->length += length;
    line->text[line->length] = 0;
}

static void add_text(Line *line, const wchar_t *text) { add(line, text, wcslen(text)); }

// So that `end_sys_arguments` and other programs find the same argument again.
static void add_quoted(Line *line, const wchar_t *argument, bool always) {
    if (*argument && !always && !wcspbrk(argument, L" \t\n\v\"")) {
        add_text(line, argument);
        return;
    }
    add(line, L"\"", 1);
    size_t slashes = 0;
    for (const wchar_t *at = argument; *at; at++) {
        if (*at == '"') {
            // Those in front of it count twice, and one more is for itself.
            for (size_t i = 0; i <= slashes; i++) add(line, L"\\", 1);
        }
        slashes = *at == '\\' ? slashes + 1 : 0;
        add(line, at, 1);
    }
    while (slashes--) add(line, L"\\", 1);
    add(line, L"\"", 1);
}

static bool ends_with(const wchar_t *text, const wchar_t *end) {
    size_t length = wcslen(text), size = wcslen(end);
    return length >= size && !_wcsicmp(text + length - size, end);
}

static bool is_there(const wchar_t *name) {
    DWORD about = GetFileAttributesW(name);
    return about != INVALID_FILE_ATTRIBUTES && !(about & FILE_ATTRIBUTE_DIRECTORY);
}

// The file with this name, or with one of the endings that programs have.
static wchar_t *with_ending(const wchar_t *name) {
    static const wchar_t *const endings[] = {L".exe", L".com", L".bat", L".cmd"};
    bool has_ending = false;
    for (int i = 0; i < 4; i++) has_ending |= ends_with(name, endings[i]);
    for (int i = has_ending ? 4 : 0; i < 5; i++) {
        Line line = {0};
        add_text(&line, name);
        if (i < 4) add_text(&line, endings[i]);
        // There can also be a file without an ending, which is usually a script for something else.
        if (is_there(line.text) && (i < 4 || has_ending || wcspbrk(name, L"\\/"))) return line.text;
        free(line.text);
    }
    return NULL;
}

// Where the program is. Unlike in Windows itself, the current directory is not searched, where somebody else could have put one. NULL if there is none.
static wchar_t *find_program(const char *name, const char *directory) {
    wchar_t *wide = end_sys_wide(name), *found = NULL;
    if (strpbrk(name, "/\\:")) {
        // From where it runs
        if (*directory && !end_sys_root(name)) {
            Line line = {0};
            wchar_t *start = end_sys_wide(directory);
            add_text(&line, start);
            add_text(&line, L"\\");
            add_text(&line, wide);
            free(start);
            free(wide);
            wide = line.text;
        }
        found = with_ending(wide);
    } else if (*name) {
        char *path = end_sys_variable("PATH");
        wchar_t *directories = end_sys_wide(path ? path : "");
        free(path);
        for (wchar_t *at = directories; *at && !found;) {
            size_t length = wcscspn(at, L";");
            wchar_t *next = at + length + (at[length] == ';');
            if (length > 1 && at[0] == '"' && at[length - 1] == '"') at++, length -= 2;
            // Relative ones would again depend on the current directory.
            if (length > 2 && (at[1] == ':' || at[0] == '\\')) {
                Line line = {0};
                add(&line, at, length);
                add_text(&line, L"\\");
                add_text(&line, wide);
                found = with_ending(line.text);
                free(line.text);
            }
            at = next;
        }
        free(directories);
    }
    free(wide);
    if (!found) return NULL;
    wchar_t *full = full_name(found);
    free(found);
    return full;
}

// The words as one text. For a `.bat` or `.cmd` file, `program` becomes the one that runs it. NULL if that is not safe.
static wchar_t *command_line(wchar_t **program, char **words, const char **reason) {
    Line line = {0};
    bool is_script = ends_with(*program, L".bat") || ends_with(*program, L".cmd");
    if (is_script) {
        // `cmd` reads the whole line again before it starts the file. Nothing in quotes has a meaning then, except for these.
        static const char *const problem = "the arguments of a `.bat` or `.cmd` file cannot have a `%`, `\"` or line break in them";
        bool is_safe = !wcspbrk(*program, L"%\"\r\n");
        for (char **word = words + 1; *word; word++) is_safe &= !strpbrk(*word, "%\"\r\n");
        if (!is_safe) {
            *reason = problem;
            return NULL;
        }
        wchar_t system[MAX_PATH];
        UINT length = GetSystemDirectoryW(system, MAX_PATH);
        Line shell = {0};
        add(&shell, system, length < MAX_PATH ? length : 0);
        add_text(&shell, L"\\cmd.exe");
        // Without its settings of this user, and with quotes around everything, of which it takes away the outer ones.
        add_quoted(&line, shell.text, true);
        add_text(&line, L" /e:ON /v:OFF /d /s /c \"\"");
        add_text(&line, *program);
        add_text(&line, L"\"");
        free(*program);
        *program = shell.text;
    } else {
        add_quoted(&line, *program, true);
    }
    for (char **word = words + 1; *word; word++) {
        wchar_t *wide = end_sys_wide(*word);
        add_text(&line, L" ");
        add_quoted(&line, wide, is_script);
        free(wide);
    }
    if (is_script) add_text(&line, L"\"");
    return line.text;
}

// Upper and lower case mean the same in the name of a variable. Some names start with a `=`.
static size_t name_length(const wchar_t *variable) { return *variable ? wcscspn(variable + 1, L"=") + 1 : 0; }

static bool same_name(const wchar_t *a, const wchar_t *b) {
    size_t length = name_length(a);
    return length == name_length(b) && CompareStringOrdinal(a, (int)length, b, (int)length, TRUE) == CSTR_EQUAL;
}

// Those of this program with some changes. The last change of a variable counts.
static wchar_t *with_variables(char **changes) {
    size_t count = 0;
    while (changes[count]) count++;
    wchar_t **wide = allocate((count + 1) * sizeof *wide);
    for (size_t i = 0; i < count; i++) wide[i] = end_sys_wide(changes[i]);
    Line block = {0};
    wchar_t *own = GetEnvironmentStringsW();
    for (const wchar_t *at = own; at && *at; at += wcslen(at) + 1) {
        bool is_replaced = false;
        for (size_t i = 0; i < count; i++) is_replaced |= same_name(at, wide[i]);
        if (!is_replaced) add(&block, at, wcslen(at) + 1);
    }
    if (own) FreeEnvironmentStringsW(own);
    for (size_t i = 0; i < count; i++) {
        bool is_replaced = false;
        for (size_t j = i + 1; j < count; j++) is_replaced |= same_name(wide[i], wide[j]);
        if (!is_replaced) add(&block, wide[i], wcslen(wide[i]) + 1);
    }
    // An empty one has two zeros as well.
    add(&block, L"\0", block.length ? 1 : 2);
    for (size_t i = 0; i < count; i++) free(wide[i]);
    free(wide);
    return block.text;
}

typedef struct {
    HANDLE pipe, thread;
    char *bytes;
    size_t length, capacity;
} Collected;

static unsigned __stdcall collect(void *pointer) {
    Collected *to = pointer;
    while (true) {
        if (to->capacity - to->length < 65536) {
            to->capacity = to->capacity * 2 + 65536;
            to->bytes = realloc(to->bytes, to->capacity);
            if (!to->bytes) end_panic("out of memory");
        }
        DWORD count;
        size_t space = to->capacity - to->length;
        if (!ReadFile(to->pipe, to->bytes + to->length, space > 1 << 30 ? 1 << 30 : (DWORD)space, &count, NULL) || !count) return 0;
        to->length += count;
    }
}

// A file that is gone when it is closed. With a pipe, the program and this one could wait for each other.
static HANDLE input_file(const char *input, size_t length, SECURITY_ATTRIBUTES *inherited) {
    wchar_t directory[MAX_PATH + 1], name[MAX_PATH + 1];
    DWORD size = GetTempPathW(MAX_PATH + 1, directory);
    if (!size || size > MAX_PATH || !GetTempFileNameW(directory, L"end", 0, name)) return INVALID_HANDLE_VALUE;
    HANDLE file = CreateFileW(name, GENERIC_READ | GENERIC_WRITE | DELETE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, inherited, CREATE_ALWAYS,
                              FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE, NULL);
    while (file != INVALID_HANDLE_VALUE && length) {
        DWORD written;
        if (!WriteFile(file, input, length > 1 << 30 ? 1 << 30 : (DWORD)length, &written, NULL)) {
            DWORD error = GetLastError();
            CloseHandle(file);
            SetLastError(error);
            return INVALID_HANDLE_VALUE;
        }
        input += written, length -= written;
    }
    if (file != INVALID_HANDLE_VALUE) SetFilePointerEx(file, (LARGE_INTEGER){.QuadPart = 0}, NULL, FILE_BEGIN);
    return file;
}

static void close_handle(HANDLE handle) {
    if (handle && handle != INVALID_HANDLE_VALUE) CloseHandle(handle);
}

// The same input or output as that of this program, in a form that the other one gets.
static HANDLE own_handle(DWORD which) {
    HANDLE own = GetStdHandle(which), copy = NULL;
    if (!own || own == INVALID_HANDLE_VALUE) return NULL;
    return DuplicateHandle(GetCurrentProcess(), own, GetCurrentProcess(), &copy, 0, TRUE, DUPLICATE_SAME_ACCESS) ? copy : NULL;
}

int end_sys_run(char **words, char **variables, const char *directory, const char *input, size_t input_length, bool keeps_output,
                int64_t end, end_sys_Ended *result) {
    if (*directory && end_sys_kind(directory) != 2) return end_sys_kind(directory) ? ENOTDIR : ENOENT;
    wchar_t *program = find_program(words[0], directory);
    if (!program) return ENOENT;
    wchar_t *line = command_line(&program, words, &result->reason);
    if (!line) {
        free(program);
        return EINVAL;
    }
    wchar_t *place = NULL;
    if (*directory) {
        wchar_t *wide = end_sys_wide(directory);
        place = full_name(wide);
        free(wide);
    }
    wchar_t *environment = with_variables(variables);

    SECURITY_ATTRIBUTES inherited = {sizeof inherited, NULL, TRUE};
    Collected outputs[2] = {{0}, {0}};
    // Input, output and errors. The other program gets these and nothing else.
    HANDLE given[3];
    DWORD error = 0;
    if (input) given[0] = input_file(input, input_length, &inherited);
    else if (keeps_output) given[0] = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &inherited, OPEN_EXISTING, 0, NULL);
    else given[0] = own_handle(STD_INPUT_HANDLE);
    if (given[0] == INVALID_HANDLE_VALUE) error = GetLastError();
    for (int i = 0; i < 2; i++) {
        given[i + 1] = NULL;
        if (!keeps_output) given[i + 1] = own_handle(i ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
        else if (!CreatePipe(&outputs[i].pipe, &given[i + 1], NULL, 0) || !SetHandleInformation(given[i + 1], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT)) {
            error = GetLastError();
        }
    }
    STARTUPINFOEXW start = {.StartupInfo = {.cb = sizeof start, .dwFlags = STARTF_USESTDHANDLES}};
    start.StartupInfo.hStdInput = given[0];
    start.StartupInfo.hStdOutput = given[1];
    start.StartupInfo.hStdError = given[2];
    HANDLE listed[3];
    DWORD count = 0;
    for (int i = 0; i < 3; i++) {
        if (given[i] && given[i] != INVALID_HANDLE_VALUE) listed[count++] = given[i];
    }
    SIZE_T size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    start.lpAttributeList = allocate(size);
    bool has_list = InitializeProcThreadAttributeList(start.lpAttributeList, 1, 0, &size);
    if (has_list && count) UpdateProcThreadAttribute(start.lpAttributeList, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, listed, count * sizeof *listed, NULL, NULL);
    PROCESS_INFORMATION process = {0};
    // It waits until it is in the job, with which everything that it starts can be stopped too.
    DWORD flags = CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT | CREATE_SUSPENDED;
    if (!error && !CreateProcessW(program, line, NULL, NULL, count > 0, flags, environment, place, &start.StartupInfo, &process)) error = GetLastError();
    if (has_list) DeleteProcThreadAttributeList(start.lpAttributeList);
    free(start.lpAttributeList);
    free(program);
    free(line);
    free(place);
    free(environment);
    for (int i = 0; i < 3; i++) close_handle(given[i]);
    if (error) {
        for (int i = 0; i < 2; i++) close_handle(outputs[i].pipe);
        return end_sys_error(error);
    }
    HANDLE job = CreateJobObjectW(NULL, NULL);
    bool is_in_job = job && AssignProcessToJobObject(job, process.hProcess);
    ResumeThread(process.hThread);
    CloseHandle(process.hThread);

    end_start_waiting();
    HANDLE all[3] = {process.hProcess};
    DWORD waiting = 1;
    for (int i = 0; i < 2 && keeps_output; i++) {
        outputs[i].thread = (HANDLE)_beginthreadex(NULL, 0, collect, &outputs[i], 0, NULL);
        if (!outputs[i].thread) end_panic("cannot start another thread");
        all[waiting++] = outputs[i].thread;
    }
    while (!result->is_done) {
        int64_t left = end == END_FOREVER ? INT64_MAX : end - end_sys_now();
        if (left <= 0) break;
        int64_t milliseconds = left / 1000000 + 1;
        result->is_done = WaitForMultipleObjects(waiting, all, TRUE, milliseconds > 1 << 30 ? 1 << 30 : (DWORD)milliseconds) != WAIT_TIMEOUT;
    }
    if (!result->is_done) {
        if (!is_in_job || !TerminateJobObject(job, 1)) TerminateProcess(process.hProcess, 1);
        WaitForSingleObject(process.hProcess, INFINITE);
        // Something that is not in the job could still have the pipes.
        for (int i = 0; i < 2; i++) {
            if (!outputs[i].thread) continue;
            while (WaitForSingleObject(outputs[i].thread, 100) == WAIT_TIMEOUT) CancelSynchronousIo(outputs[i].thread);
        }
    }
    end_stop_waiting();
    DWORD code = 0;
    GetExitCodeProcess(process.hProcess, &code);
    result->code = (int32_t)code;
    CloseHandle(process.hProcess);
    close_handle(job);
    for (int i = 0; i < 2; i++) {
        close_handle(outputs[i].thread);
        close_handle(outputs[i].pipe);
        result->bytes[i] = outputs[i].bytes;
        result->lengths[i] = outputs[i].length;
    }
    return 0;
}

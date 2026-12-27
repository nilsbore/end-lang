// A part of `files.c` for Windows.

#define WIN32_LEAN_AND_MEAN
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0a00
#include <windows.h>
#include <winioctl.h>
#include <io.h>

// Frees the names.
static Outcome outcome_of(bool is_fine, bool is_target, wchar_t *a, wchar_t *b) {
    DWORD error = GetLastError();
    free(a);
    free(b);
    return is_fine ? FINE : (Outcome){end_sys_error(error), is_target};
}

// As programs of this language write it. Frees the text.
static char *with_slashes(wchar_t *name) {
    // What Windows puts in front of long names
    const wchar_t *start = name;
    bool is_share = !wcsncmp(name, L"\\\\?\\UNC\\", 8);
    if (is_share) start += 8;
    else if (!wcsncmp(name, L"\\\\?\\", 4)) start += 4;
    char *found = end_sys_narrow(start);
    free(name);
    size_t size = strlen(found) + 3;
    char *text = malloc(size);
    if (!text) end_stop_with("out of memory");
    snprintf(text, size, "%s%s", is_share ? "//" : "", found);
    free(found);
    for (char *at = text; *at; at++) {
        if (*at == '\\') *at = '/';
    }
    return text;
}

static wchar_t *space_for(DWORD length) {
    wchar_t *text = calloc(length + 1, sizeof *text);
    if (!text) end_stop_with("out of memory");
    return text;
}

static Outcome move_to(const char *source, const char *target, bool replaces) {
    if (replaces) return end_sys_replace(source, target) ? FINE : target_error();
    wchar_t *from = end_sys_wide_name(source), *to = end_sys_wide_name(target);
    return outcome_of(MoveFileExW(from, to, 0), true, from, to);
}

// Gives `part`, a complete file, its name. Removes it if that does not work.
static Outcome finish(char *part, const char *target, bool replaces) {
    Outcome outcome = move_to(part, target, replaces);
    if (outcome.error) end_sys_remove_file(part);
    free(part);
    return outcome;
}

static Outcome copy_file(const char *source, const char *target, bool replaces) {
    FILE *from = end_sys_open(source, "rb");
    if (!from) return source_error();
    if (!replaces && end_sys_kind(target)) {
        fclose(from);
        return (Outcome){EEXIST, true};
    }
    char *part;
    FILE *to = end_sys_new_beside(target, &part);
    Outcome outcome = to ? FINE : target_error();
    if (to) {
        const size_t size = 1 << 17;
        char *buffer = malloc(size);
        if (!buffer) end_stop_with("out of memory");
        while (!outcome.error) {
            size_t count = fread(buffer, 1, size, from);
            if (ferror(from)) outcome = source_error();
            else if (!count) break;
            else if (fwrite(buffer, 1, count, to) != count) outcome = target_error();
        }
        free(buffer);
        if (fclose(to) && !outcome.error) outcome = target_error();
        if (outcome.error) end_sys_remove_file(part);
    }
    if (outcome.error) free(part);
    else outcome = finish(part, target, replaces);
    fclose(from);
    return outcome;
}

static bool is_link(const wchar_t *name) {
    WIN32_FIND_DATAW found;
    HANDLE search = FindFirstFileW(name, &found);
    if (search == INVALID_HANDLE_VALUE) return false;
    FindClose(search);
    // There are also other files with this attribute, such as those that are only in the cloud.
    bool is_special = found.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT;
    return is_special && (found.dwReserved0 == IO_REPARSE_TAG_SYMLINK || found.dwReserved0 == IO_REPARSE_TAG_MOUNT_POINT);
}

static Outcome move_file(const char *source, const char *target, bool replaces) {
    wchar_t *wide = end_sys_wide_name(source);
    Outcome found = outcome_of(GetFileAttributesW(wide) != INVALID_FILE_ATTRIBUTES, false, wide, NULL);
    if (found.error) return found;
    Outcome outcome = move_to(source, target, replaces);
    if (outcome.error != EXDEV || end_sys_kind(source) != 1) return outcome;
    // To another disk
    outcome = copy_file(source, target, replaces);
    if (!outcome.error && !end_sys_remove_file(source)) return source_error();
    return outcome;
}

static char *real_path(const char *name) {
    wchar_t *wide = end_sys_wide_name(name);
    HANDLE file = CreateFileW(wide, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    DWORD error = GetLastError();
    free(wide);
    if (file == INVALID_HANDLE_VALUE) {
        errno = end_sys_error(error);
        return NULL;
    }
    DWORD length = GetFinalPathNameByHandleW(file, NULL, 0, 0);
    wchar_t *found = space_for(length);
    bool is_fine = length && GetFinalPathNameByHandleW(file, found, length + 1, 0);
    error = GetLastError();
    CloseHandle(file);
    if (is_fine) return with_slashes(found);
    free(found);
    errno = end_sys_error(error);
    return NULL;
}

static Outcome replace_file(const char *path, const void *bytes, size_t count) {
    // A link stays one, and what it leads to is replaced.
    char *real = real_path(path);
    const char *target = real ? real : path;
    int kind = end_sys_kind(target);
    Outcome outcome = FINE;
    if (kind > 1) {
        outcome = (Outcome){kind == 2 ? EISDIR : EINVAL, true};
    } else {
        char *part;
        FILE *file = end_sys_new_beside(target, &part);
        if (!file) {
            outcome = target_error();
        } else {
            // On the disk before it gets its name, so that this is also true after a power failure.
            if (fwrite(bytes, 1, count, file) != count || fflush(file) || _commit(_fileno(file))) outcome = target_error();
            if (fclose(file) && !outcome.error) outcome = target_error();
            if (outcome.error) end_sys_remove_file(part);
        }
        if (outcome.error) free(part);
        else outcome = finish(part, target, true);
    }
    free(real);
    return outcome;
}

// Never goes through a link, also if somebody puts one there in the meantime. `place` is where the first problem was.
static int remove_all(const char *name, char **place) {
    wchar_t *wide = end_sys_wide_name(name);
    // While this is open, nobody can move the directory away, because sharing does not include that.
    HANDLE held = CreateFileW(wide, FILE_LIST_DIRECTORY, FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    free(wide);
    BY_HANDLE_FILE_INFORMATION about = {0};
    bool is_known = held != INVALID_HANDLE_VALUE && GetFileInformationByHandle(held, &about);
    bool is_directory = is_known && about.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY && !(about.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT);
    int error = 0;
    if (is_directory) {
        end_sys_Listing *listing = end_sys_list(name);
        if (!listing) error = errno;
        const char *entry;
        // A failure does not keep the others from being removed.
        while (listing && (entry = end_sys_next(listing))) {
            size_t size = strlen(name) + strlen(entry) + 2;
            char *path = malloc(size);
            if (!path) end_stop_with("out of memory");
            snprintf(path, size, "%s/%s", name, entry);
            int found = remove_all(path, place);
            if (!error) error = found;
            free(path);
        }
    }
    if (held != INVALID_HANDLE_VALUE) CloseHandle(held);
    if (!error && !(is_directory ? end_sys_remove_directory(name) : end_sys_remove_file(name))) {
        error = errno;
        // It could not be opened, but is one.
        if (error == EISDIR) error = end_sys_remove_directory(name) ? 0 : errno == ENOTEMPTY ? EACCES : errno;
    }
    if (error && !*place) *place = strdup(name);
    return error;
}

static int look_at(const char *name, Info *info) {
    wchar_t *wide = end_sys_wide_name(name);
    HANDLE file = CreateFileW(wide, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    DWORD error = file == INVALID_HANDLE_VALUE ? GetLastError() : 0;
    BY_HANDLE_FILE_INFORMATION about = {0};
    if (!error && GetFileType(file) != FILE_TYPE_DISK) {
        info->kind = 3;
    } else if (!error) {
        if (!GetFileInformationByHandle(file, &about)) error = GetLastError();
        info->kind = about.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 2 : 1;
        info->size = (int64_t)about.nFileSizeHigh << 32 | about.nFileSizeLow;
        // Steps of 100 ns since 1601
        int64_t steps = (int64_t)((uint64_t)about.ftLastWriteTime.dwHighDateTime << 32 | about.ftLastWriteTime.dwLowDateTime);
        info->seconds = steps / 10000000 - INT64_C(11644473600);
        info->nanoseconds = (int32_t)(steps % 10000000) * 100;
        // There is only a mark for files that nobody may change. For directories, it means something else.
        info->mode = info->kind == 1 && about.dwFileAttributes & FILE_ATTRIBUTE_READONLY ? 0555 : 0777;
        info->is_link = is_link(wide);
    }
    if (file != INVALID_HANDLE_VALUE) CloseHandle(file);
    free(wide);
    return end_sys_error(error);
}

static Outcome set_mode(const char *name, int mode) {
    wchar_t *wide = end_sys_wide_name(name);
    DWORD known = GetFileAttributesW(wide);
    if (known == INVALID_FILE_ATTRIBUTES) return outcome_of(false, false, wide, NULL);
    DWORD attributes = mode & 0222 || known & FILE_ATTRIBUTE_DIRECTORY ? known & ~FILE_ATTRIBUTE_READONLY : known | FILE_ATTRIBUTE_READONLY;
    return outcome_of(attributes == known || SetFileAttributesW(wide, attributes), false, wide, NULL);
}

static Outcome set_time(const char *name, int64_t seconds, int32_t nanoseconds) {
    wchar_t *wide = end_sys_wide_name(name);
    HANDLE file = CreateFileW(wide, FILE_WRITE_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (file == INVALID_HANDLE_VALUE) return outcome_of(false, false, wide, NULL);
    // Steps of 100 ns since 1601
    uint64_t steps = (uint64_t)((seconds + INT64_C(11644473600)) * 10000000 + nanoseconds / 100);
    FILETIME time = {(DWORD)steps, (DWORD)(steps >> 32)};
    bool is_fine = SetFileTime(file, NULL, NULL, &time);
    DWORD error = GetLastError();
    CloseHandle(file);
    SetLastError(error);
    return outcome_of(is_fine, false, wide, NULL);
}

// What Windows gives for a link. Only its headers for drivers have this.
typedef struct {
    DWORD tag;
    WORD length, unused, substitute_start, substitute_length, print_start, print_length;
    // For a link, there are flags before the names, but not for a junction.
    unsigned char rest[MAXIMUM_REPARSE_DATA_BUFFER_SIZE];
} LinkData;

static int read_link(const char *name, char **target) {
    wchar_t *wide = end_sys_wide_name(name);
    bool is_there = GetFileAttributesW(wide) != INVALID_FILE_ATTRIBUTES;
    DWORD error = is_there ? 0 : GetLastError();
    if (error || !is_link(wide)) {
        free(wide);
        return end_sys_error(error);
    }
    HANDLE file = CreateFileW(wide, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    error = GetLastError();
    free(wide);
    if (file == INVALID_HANDLE_VALUE) return end_sys_error(error);
    LinkData *data = calloc(1, sizeof *data);
    if (!data) end_stop_with("out of memory");
    DWORD count = 0;
    bool is_fine = DeviceIoControl(file, FSCTL_GET_REPARSE_POINT, NULL, 0, data, sizeof *data, &count, NULL);
    error = GetLastError();
    CloseHandle(file);
    if (is_fine) {
        size_t names = data->tag == IO_REPARSE_TAG_SYMLINK ? 4 : 0;
        bool has_print = data->print_length > 0;
        size_t start = names + (has_print ? data->print_start : data->substitute_start);
        size_t length = has_print ? data->print_length : data->substitute_length;
        if (start + length > sizeof data->rest) length = 0;
        wchar_t *text = space_for((DWORD)(length / sizeof(wchar_t)));
        memcpy(text, data->rest + start, length);
        // How Windows itself writes whole paths, which nobody else understands
        if (!wcsncmp(text, L"\\??\\", 4)) text[1] = L'\\';
        *target = with_slashes(text);
    }
    free(data);
    return is_fine ? 0 : end_sys_error(error);
}

static int make_temporary(char **name) {
    DWORD length = GetTempPathW(0, NULL);
    wchar_t *found = space_for(length);
    GetTempPathW(length + 1, found);
    // Only this user can look into it, unless somebody changed that.
    char *around = with_slashes(found);
    size_t size = strlen(around) + 24;
    *name = malloc(size);
    if (!*name) end_stop_with("out of memory");
    int error;
    do {
        uint64_t number;
        end_sys_random(&number, sizeof number);
        snprintf(*name, size, "%send-%016llx", around, (unsigned long long)number);
        error = end_sys_make_directory(*name) ? 0 : errno;
    } while (error == EEXIST);
    if (error) strcpy(*name, around);
    free(around);
    return error;
}

static char *working_directory(void) {
    DWORD length = GetCurrentDirectoryW(0, NULL);
    if (!length) return NULL;
    wchar_t *found = space_for(length);
    GetCurrentDirectoryW(length + 1, found);
    return with_slashes(found);
}

static Outcome link_to(const char *link, const char *target) {
    // Windows wants to know what the link will lead to. A relative target starts at its directory.
    size_t start = strlen(link), size = start + strlen(target) + 1;
    while (start && link[start - 1] != '/') start--;
    char *whole = malloc(size);
    if (!whole) end_stop_with("out of memory");
    snprintf(whole, size, "%.*s%s", end_sys_root(target) ? 0 : (int)start, link, target);
    bool is_directory = end_sys_kind(whole) == 2;
    free(whole);
    wchar_t *from = end_sys_wide_name(link), *to = end_sys_wide(target);
    for (wchar_t *at = to; *at; at++) {
        if (*at == '/') *at = '\\';
    }
    // Without this, only administrators could do it, also where the settings of Windows allow everybody to.
    DWORD flags = 2 /* SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE */ | (is_directory ? SYMBOLIC_LINK_FLAG_DIRECTORY : 0);
    return outcome_of(CreateSymbolicLinkW(from, to, flags), true, from, to);
}

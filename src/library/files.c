#include "system.h"
#include "files.end.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

// 0 means that it worked.
static int32_t problem_of(int error) {
    switch (error) {
        case 0: return 0;
        case ENOENT:
        case ENOTDIR: return 1;
        case EACCES:
        case EPERM: return 2;
        case EEXIST: return 5;
        default: return 4;
    }
}

static end_new_text *reason_of(int error) { return end_make_text_lossy(error ? strerror(error) : "", -1); }

// The target can also be missing or not allowed, and the error should be about the right one.
typedef struct {
    int error;
    bool is_target;
} Outcome;

static const Outcome FINE;
static Outcome source_error(void) { return (Outcome){errno, false}; }
static Outcome target_error(void) { return (Outcome){errno, true}; }

typedef struct {
    // The same numbers as those of `end_sys_kind`
    int kind;
    int64_t size, seconds;
    int32_t nanoseconds;
    // The nine bits for reading, writing and running, as for `chmod`
    int32_t mode;
    bool is_link;
} Info;

// These have the functions that do the work.
#ifdef _WIN32
#include "files_windows.h"
#else
#include "files_posix.h"
#endif

#define GIVE(outcome)                            \
    result->problem = problem_of(outcome.error); \
    result->reason = reason_of(outcome.error);   \
    result->is_target = outcome.is_target

void files_copy(const end_text *source, const end_text *target, bool replaces, files_copy_result *result) {
    const char *from = end_c_text(source), *to = end_c_text(target);
    end_start_waiting();
    Outcome outcome = copy_file(from, to, replaces);
    end_stop_waiting();
    GIVE(outcome);
}

void files_move(const end_text *source, const end_text *target, bool replaces, files_move_result *result) {
    const char *from = end_c_text(source), *to = end_c_text(target);
    end_start_waiting();
    Outcome outcome = move_file(from, to, replaces);
    end_stop_waiting();
    GIVE(outcome);
}

void files_replaceWith(const end_text *path, const end_u8s *bytes, files_replaceWith_result *result) {
    const char *to = end_c_text(path);
    end_start_waiting();
    Outcome outcome = replace_file(to, bytes->items, bytes->count);
    end_stop_waiting();
    GIVE(outcome);
}

void files_info(const end_text *path, files_info_result *result) {
    Info info = {0};
    int error = look_at(end_c_text(path), &info);
    result->problem = problem_of(error);
    result->reason = reason_of(error);
    result->kind = info.kind;
    result->size = info.size;
    result->seconds = info.seconds;
    result->nanoseconds = info.nanoseconds;
    result->mode = info.mode;
    result->is_link = info.is_link;
}

void files_setMode(const end_text *path, int32_t mode, files_setMode_result *result) {
    Outcome outcome = set_mode(end_c_text(path), mode);
    GIVE(outcome);
}

void files_setTime(const end_text *path, int64_t seconds, int32_t nanoseconds, files_setTime_result *result) {
    Outcome outcome = set_time(end_c_text(path), seconds, nanoseconds);
    GIVE(outcome);
}

// Without a problem, there is no name if it is not a link.
void files_readLink(const end_text *path, files_readLink_result *result) {
    char *target = NULL;
    int error = read_link(end_c_text(path), &target);
    result->problem = problem_of(error);
    result->reason = reason_of(error);
    result->is_link = target != NULL;
    result->target = end_make_text_lossy(target ? target : "", -1);
    free(target);
}

void files_makeTemporary(files_makeTemporary_result *result) {
    char *name = NULL;
    int error = make_temporary(&name);
    result->problem = problem_of(error);
    result->reason = reason_of(error);
    result->path = end_make_text_lossy(name, -1);
    free(name);
}

void files_removeAll(const end_text *path, files_removeAll_result *result) {
    const char *name = end_c_text(path);
    // Almost always a mistake, such as a variable that is empty.
    if (!*name) end_stop_with("`removeTree` got an empty path");
    size_t root = end_sys_root(name);
    size_t length = root + strspn(name + root, "/.");
    if (!name[length]) end_stop_with("`removeTree` is not for `/`, `.` or `..`");
    char *place = NULL;
    end_start_waiting();
    int error = remove_all(name, &place);
    end_stop_waiting();
    result->problem = problem_of(error);
    result->reason = reason_of(error);
    result->place = end_make_text_lossy(place ? place : "", -1);
    free(place);
}

end_new_text *files_workingDirectory(void) {
    char *path = working_directory();
    if (!path) end_stop_with("the current directory is gone");
    end_new_text *text = end_make_text_lossy(path, -1);
    free(path);
    return text;
}

void files_realPath(const end_text *path, files_realPath_result *result) {
    char *found = real_path(end_c_text(path));
    int error = found ? 0 : errno;
    result->problem = problem_of(error);
    result->reason = reason_of(error);
    result->path = end_make_text_lossy(found ? found : "", -1);
    free(found);
}

void files_linkTo(const end_text *link, const end_text *target, files_linkTo_result *result) {
    Outcome outcome = link_to(end_c_text(link), end_c_text(target));
    GIVE(outcome);
}

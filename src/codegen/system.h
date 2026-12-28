// What Windows does in another way than all other systems. `posix.c` and `windows.c` have these functions, and nothing else in the
// runtime and the library calls the system itself, except for what C has everywhere. The C files of the library can include this too.
//
// Names of files are in UTF-8. A function that fails says why with `errno`.

#pragma once
// For what some systems have besides the standard. It has no effect if other headers come before this one.
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

// Parts of the runtime that both need.
_Noreturn void end_panic(const char *message);
void end_stack_overflow(void);
void end_start_waiting(void);
void end_stop_waiting(void);

// Files

// The mode is `rb`, `wb` or `ab`. Programs that are started do not get the file. Directories can fail with `EISDIR` later, when they are read.
FILE *end_sys_open(const char *name, const char *mode);
// 0 if nothing is there, 1 for a file, 2 for a directory, and 3 for something else.
int end_sys_kind(const char *name);
bool end_sys_is_directory(FILE *file);
// A new file in the directory of `target`. Its name belongs to the caller.
FILE *end_sys_new_beside(const char *target, char **name);
// Those who can read or run one can do the same with the other.
bool end_sys_copy_mode(FILE *from, FILE *to);
// Also if there is a file at `target`.
bool end_sys_replace(const char *name, const char *target);
bool end_sys_remove_file(const char *name);
bool end_sys_remove_directory(const char *name);
bool end_sys_make_directory(const char *name);
// How much of a name says where it starts, and is no directory that can be made, such as `/` or `C:/`.
size_t end_sys_root(const char *name);

typedef struct end_sys_Listing end_sys_Listing;
end_sys_Listing *end_sys_list(const char *name);
// Without `.` and `..`. NULL at the end, where `errno` is 0, unless there is a problem. Closes the listing then.
const char *end_sys_next(end_sys_Listing *listing);

// Time. In nanoseconds, of a clock that nobody can change.
#define END_FOREVER INT64_MAX
int64_t end_sys_now(void);
void end_sys_time(int64_t *seconds, int32_t *nanoseconds);
// How many seconds the time zone of this computer is ahead of UTC at a time.
int32_t end_sys_offset(int64_t seconds);
void end_sys_init_cond(pthread_cond_t *cond);
// Until it is signalled, or this time has come. Can also return earlier.
void end_sys_wait(pthread_cond_t *cond, pthread_mutex_t *lock, int64_t end);

// The program itself

// Once, before anything else. The values are those of `main`.
void end_sys_start(int count, char **values);
// Whether somebody sees the output while it is written.
bool end_sys_has_terminal(void);
// Before it ends in any way.
void end_sys_finish(void);
char **end_sys_arguments(int *count);
// NULL if it is not set. Belongs to the caller.
char *end_sys_variable(const char *name);
int end_sys_processors(void);
_Noreturn void end_sys_pause(void);
// Nobody can guess these.
void end_sys_random(void *bytes, size_t count);
// Every thread calls this, so that a recursion which is too deep calls `end_stack_overflow`.
void end_sys_watch_stack(void);
void end_sys_unwatch_stack(void);
// Whether the input comes from a keyboard in a way that C cannot read. Then `line` is the next line, or NULL at the end.
bool end_sys_typed_line(char **line, size_t *length);

// Other programs

typedef struct {
    bool is_done;
    int32_t code;
    // What it wrote.
    char *bytes[2];
    size_t lengths[2];
    // If something better can be said than what the number of the error means.
    const char *reason;
} end_sys_Ended;

// The lists end with NULL. `variables` are changes, such as `NAME=value`. Waits until the program has ended, or stops it at `end`. The
// result is the number of an error if it could not be started.
int end_sys_run(char **words, char **variables, const char *directory, const char *input, size_t input_length, bool keeps_output,
                int64_t end, end_sys_Ended *result);

#ifdef _WIN32
#include <wchar.h>
// For functions of Windows. These belong to the caller. Texts that are not valid stay different from each other.
wchar_t *end_sys_wide(const char *text);
// The same for the name of a file, which can be longer than 260 characters then.
wchar_t *end_sys_wide_name(const char *name);
char *end_sys_narrow(const wchar_t *text);
// The number for `errno` of an error of Windows.
int end_sys_error(unsigned long error);

#define flockfile _lock_file
#define funlockfile _unlock_file
#define getc_unlocked _getc_nolock
#endif

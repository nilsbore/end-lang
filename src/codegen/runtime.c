// What compiled programs need besides their own code.

#include <errno.h>
#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

// Everything on the heap starts with the number of its owners. Constants are not on the heap, and
// have a count of zero that never changes.

// Set before the first other thread starts. From then on, counts are changed atomically. A thread
// that sees a count of one is the only owner, so nobody else can change it.
char end_threads;

// Seeing a count of one also means seeing everything that former owners did before.
static int64_t owners(const int64_t *count) { return __atomic_load_n(count, __ATOMIC_ACQUIRE); }

static bool drop_owner(int64_t *count) {
    if (!end_threads) return --*count == 0;
    return __atomic_fetch_sub(count, 1, __ATOMIC_ACQ_REL) == 1;
}

static void add_owner(int64_t *count) {
    if (!end_threads) ++*count;
    else __atomic_fetch_add(count, 1, __ATOMIC_RELAXED);
}

static void save_files(void);

// Stop the program, from any thread. Others may still run, so this does not clean up.
static _Noreturn void stop(int code) {
    static char stopping;
    if (__atomic_exchange_n(&stopping, 1, __ATOMIC_ACQ_REL)) {
        for (;;) pause();
    }
    fflush(stdout);
    fflush(stderr);
    save_files();
    _exit(code);
}

// Values of type `String` point to one of these. Strings are never changed.
typedef struct {
    int64_t count;
    int64_t length;
    char bytes[];
} String;

_Noreturn void end_panic(const char *message) {
    fflush(stdout);
    fprintf(stderr, "%s\n", message);
    stop(101);
}

// A box holds a value whose type contains itself.
typedef struct {
    int64_t count;
    char contents[];
} Box;

void *end_box(size_t size) {
    Box *box = malloc(sizeof(Box) + size);
    if (!box) end_panic("out of memory");
    box->count = 1;
    return box;
}

// Boxes that have no owners left, and how to release what is in them. Doing this one by one
// instead of recursively keeps long lists from overflowing the stack.
typedef struct {
    Box *box;
    void (*release)(void *contents);
} Unowned;

// Each thread releases its own.
static _Thread_local Unowned *unowned;
static _Thread_local size_t unowned_length, unowned_capacity;

void end_free_box(Box *box, void (*release)(void *contents)) {
    static _Thread_local int busy;
    if (unowned_length == unowned_capacity) {
        unowned_capacity = unowned_capacity ? unowned_capacity * 2 : 64;
        unowned = realloc(unowned, unowned_capacity * sizeof(Unowned));
        if (!unowned) end_panic("out of memory");
    }
    unowned[unowned_length++] = (Unowned){box, release};
    if (busy) return;
    busy = 1;
    while (unowned_length) {
        Unowned next = unowned[--unowned_length];
        next.release(next.box->contents);
        free(next.box);
    }
    busy = 0;
}

// What a function captured, counting from the end of the header. `release` is NULL if there is
// nothing to do.
typedef struct {
    void *code;
    void (*release)(void *captures);
    char captures[];
} Closure;

void end_release_closure(void *contents) {
    Closure *closure = contents;
    if (closure->release) closure->release(closure->captures);
}

static String *allocate(size_t length) {
    String *string = malloc(sizeof(String) + length);
    if (!string) end_panic("out of memory");
    string->count = 1;
    string->length = length;
    return string;
}

static const String *from_bytes(const char *bytes, size_t length) {
    String *string = allocate(length);
    memcpy(string->bytes, bytes, length);
    return string;
}

const String *end_string_add(const String *a, const String *b) {
    String *string = allocate(a->length + b->length);
    memcpy(string->bytes, a->bytes, a->length);
    memcpy(string->bytes + a->length, b->bytes, b->length);
    return string;
}

// Negative, zero or positive. Orders by bytes, which for UTF-8 is the order of the characters.
int32_t end_string_compare(const String *a, const String *b) {
    size_t shorter = a->length < b->length ? a->length : b->length;
    int order = memcmp(a->bytes, b->bytes, shorter);
    if (order) return order;
    return (a->length > b->length) - (a->length < b->length);
}

void end_printLine(const String *line) {
    // Keeps lines of several threads apart.
    flockfile(stdout);
    fwrite(line->bytes, 1, line->length, stdout);
    putchar('\n');
    funlockfile(stdout);
}

const String *end_int_to_string(int64_t value) {
    char buffer[32];
    return from_bytes(buffer, snprintf(buffer, sizeof buffer, "%lld", (long long)value));
}

const String *end_uint_to_string(uint64_t value) {
    char buffer[32];
    return from_bytes(buffer, snprintf(buffer, sizeof buffer, "%llu", (unsigned long long)value));
}

const String *end_bool_to_string(int32_t value) {
    return value ? from_bytes("true", 4) : from_bytes("false", 5);
}

const String *end_char_to_string(uint32_t c) {
    char bytes[4];
    if (c < 0x80) {
        bytes[0] = c;
        return from_bytes(bytes, 1);
    }
    size_t length = c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
    for (size_t i = length - 1; i > 0; i--) {
        bytes[i] = 0x80 | (c & 0x3f);
        c >>= 6;
    }
    bytes[0] = (length == 2 ? 0xc0 : length == 3 ? 0xe0 : 0xf0) | c;
    return from_bytes(bytes, length);
}

// The fewest digits that read back as the same number. Always looks like a float.
static const String *float_to_string(double value, int is_single) {
    if (isnan(value)) return from_bytes("nan", 3);
    if (isinf(value)) return value < 0 ? from_bytes("-inf", 4) : from_bytes("inf", 3);
    char buffer[64];
    int decimals = 0;
    for (; decimals < 17; decimals++) {
        snprintf(buffer, sizeof buffer, "%.*e", decimals, value);
        if (is_single ? strtof(buffer, NULL) == (float)value : strtod(buffer, NULL) == value) break;
    }
    int exponent = atoi(strchr(buffer, 'e') + 1);
    if (exponent >= -5 && exponent < 16) {
        int places = decimals > exponent ? decimals - exponent : 0;
        snprintf(buffer, sizeof buffer, "%.*f", places > 0 ? places : 1, value);
    }
    return from_bytes(buffer, strlen(buffer));
}

const String *end_f64_to_string(double value) { return float_to_string(value, 0); }
const String *end_f32_to_string(float value) { return float_to_string(value, 1); }

// Messages with a position

_Noreturn void end_stop(const char *position, const String *message) {
    fflush(stdout);
    fprintf(stderr, "%s: ", position);
    fwrite(message->bytes, 1, message->length, stderr);
    fputc('\n', stderr);
    stop(101);
}

_Noreturn void end_bad_index(const char *position, int64_t index, int64_t length) {
    fflush(stdout);
    // What `Map.positionOf` gives.
    if (index == INT32_MIN) {
        fprintf(stderr, "%s: there is no such key in this Map with %lld entries\n", position, (long long)length);
        stop(101);
    }
    fprintf(stderr, "%s: index %lld is outside of the %lld elements\n", position,
            (long long)index, (long long)length);
    stop(101);
}

_Noreturn void end_exit(int32_t code) { stop(code); }

// Vec

typedef struct {
    int64_t count;
    int64_t length;
    int64_t capacity;
    char elements[];
} Vec;

// Adds an owner to everything in an element. NULL if there is nothing to do.
typedef void Retain(void *element);

// Releases all elements of a `Vec`. Gets what follows the count.
typedef void Release(void *contents);

static Vec *vec_with(int64_t capacity, size_t size) {
    Vec *vec = malloc(sizeof(Vec) + capacity * size);
    if (!vec) end_panic("out of memory");
    vec->count = 1;
    vec->length = 0;
    vec->capacity = capacity;
    return vec;
}

// Without elements, this needs no space of its own.
static Vec no_elements;

void *end_vec_new(int64_t length, int64_t size) {
    if (length == 0) return &no_elements;
    Vec *vec = vec_with(length, size);
    vec->length = length;
    return vec;
}

// Replace the `Vec` in a variable by one with this capacity that has no other owners.
static Vec *move_vec(Vec **variable, size_t size, Retain *retain, Release *release, int64_t capacity) {
    Vec *old = *variable;
    if (owners(&old->count) == 1) {
        Vec *vec = realloc(old, sizeof(Vec) + capacity * size);
        if (!vec) end_panic("out of memory");
        vec->capacity = capacity;
        return *variable = vec;
    }
    Vec *vec = vec_with(capacity, size);
    vec->length = old->length;
    memcpy(vec->elements, old->elements, old->length * size);
    if (retain) {
        for (int64_t i = 0; i < vec->length; i++) retain(vec->elements + i * size);
    }
    // The other owners can be threads that gave it up in the meantime.
    if (owners(&old->count) && drop_owner(&old->count)) end_free_box((Box *)old, release);
    return *variable = vec;
}

void end_vec_own(Vec **variable, int64_t size, Retain *retain, Release *release) {
    if (owners(&(*variable)->count) != 1) move_vec(variable, size, retain, release, (*variable)->length);
}

// Where to put the new element.
void *end_vec_push(Vec **variable, int64_t size, Retain *retain, Release *release) {
    Vec *vec = *variable;
    if (vec->length == INT32_MAX) end_panic("a Vec cannot have more than 2147483647 elements");
    if (owners(&vec->count) != 1 || vec->length == vec->capacity) {
        int64_t capacity = vec->length < vec->capacity ? vec->capacity : vec->length * 2;
        vec = move_vec(variable, size, retain, release, capacity < 4 ? 4 : capacity);
    }
    return vec->elements + vec->length++ * size;
}

// The element, which the caller moves out. There must be one.
void *end_vec_take_last(Vec **variable, int64_t size, Retain *retain, Release *release) {
    end_vec_own(variable, size, retain, release);
    Vec *vec = *variable;
    if (vec->length == 0) end_panic("there is no last element in an empty Vec");
    return vec->elements + --vec->length * size;
}

void end_vec_swap(Vec **variable, int64_t size, Retain *retain, Release *release, int32_t i, int32_t j) {
    int64_t length = (*variable)->length;
    if (i < 0 || i >= length) end_bad_index("swap", i, length);
    if (j < 0 || j >= length) end_bad_index("swap", j, length);
    if (i == j) return;
    end_vec_own(variable, size, retain, release);
    char *a = (*variable)->elements + i * size, *b = (*variable)->elements + j * size;
    char part[64];
    for (size_t done = 0; done < (size_t)size; done += sizeof part) {
        size_t rest = size - done < sizeof part ? size - done : sizeof part;
        memcpy(part, a + done, rest);
        memcpy(a + done, b + done, rest);
        memcpy(b + done, part, rest);
    }
}

// Strings

static void push_string(Vec **vec, const String *string) {
    *(const String **)end_vec_push(vec, sizeof string, NULL, NULL) = string;
}

const Vec *end_chars(const String *string) {
    int64_t length = 0;
    for (int64_t i = 0; i < string->length; i++) length += (string->bytes[i] & 0xc0) != 0x80;
    if (length == 0) return &no_elements;
    Vec *vec = end_vec_new(length, sizeof(uint32_t));
    uint32_t *next = (uint32_t *)vec->elements;
    const unsigned char *bytes = (const unsigned char *)string->bytes, *end = bytes + string->length;
    while (bytes < end) {
        uint32_t c = *bytes++;
        int more = c < 0x80 ? 0 : c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (more) c &= 0x3f >> more;
        while (more--) c = c << 6 | (*bytes++ & 0x3f);
        *next++ = c;
    }
    return vec;
}

const String *end_fromChars(const Vec *chars) {
    const uint32_t *next = (const uint32_t *)chars->elements;
    size_t length = 0;
    for (int64_t i = 0; i < chars->length; i++) {
        length += next[i] < 0x80 ? 1 : next[i] < 0x800 ? 2 : next[i] < 0x10000 ? 3 : 4;
    }
    String *string = allocate(length);
    char *to = string->bytes;
    for (int64_t i = 0; i < chars->length; i++) {
        String *c = (String *)end_char_to_string(next[i]);
        memcpy(to, c->bytes, c->length);
        to += c->length;
        free(c);
    }
    return string;
}

// Multiplies to twice the size, which mixes well, and folds the halves together.
static uint64_t folded(uint64_t a, uint64_t b) {
    unsigned __int128 product = (unsigned __int128)a * b;
    return (uint64_t)product ^ (uint64_t)(product >> 64);
}

uint64_t end_hash_string(const String *text) {
    const char *bytes = text->bytes;
    int64_t length = text->length;
    uint64_t hash = length ^ 0x9e3779b97f4a7c15u, part;
    for (; length >= 8; bytes += 8, length -= 8) {
        memcpy(&part, bytes, 8);
        hash = folded(hash ^ part, 0xc4ceb9fe1a85ec53u);
    }
    part = 0;
    memcpy(&part, bytes, length);
    return folded(hash ^ part ^ 0xff51afd7ed558ccdu, 0xc4ceb9fe1a85ec53u);
}

static const char *find(const char *text, size_t length, const String *part) {
    for (size_t i = 0; i + part->length <= length; i++) {
        if (!memcmp(text + i, part->bytes, part->length)) return text + i;
    }
    return NULL;
}

bool end_containsText(const String *text, const String *part) {
    return find(text->bytes, text->length, part);
}

bool end_startsWith(const String *text, const String *part) {
    return part->length <= text->length && !memcmp(text->bytes, part->bytes, part->length);
}

const Vec *end_splitAt(const String *text, const String *separator) {
    if (separator->length == 0) end_panic("a text cannot be split at an empty text");
    Vec *parts = &no_elements;
    const char *start = text->bytes, *end = text->bytes + text->length, *next;
    while ((next = find(start, end - start, separator))) {
        push_string(&parts, from_bytes(start, next - start));
        start = next + separator->length;
    }
    push_string(&parts, from_bytes(start, end - start));
    return parts;
}

static bool is_space(char c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

const String *end_trimmed(const String *text) {
    const char *start = text->bytes, *end = text->bytes + text->length;
    while (start < end && is_space(*start)) start++;
    while (start < end && is_space(end[-1])) end--;
    return from_bytes(start, end - start);
}

const String *end_joined(const Vec *parts, const String *separator) {
    const String **strings = (const String **)parts->elements;
    size_t length = 0;
    for (int64_t i = 0; i < parts->length; i++) length += strings[i]->length + (i ? separator->length : 0);
    String *joined = allocate(length);
    char *to = joined->bytes;
    for (int64_t i = 0; i < parts->length; i++) {
        if (i) {
            memcpy(to, separator->bytes, separator->length);
            to += separator->length;
        }
        memcpy(to, strings[i]->bytes, strings[i]->length);
        to += strings[i]->length;
    }
    return joined;
}

// These fill in a tuple `(bool, T)`, which says whether there is a result.

typedef struct {
    bool ok;
    int64_t value;
} MaybeInt;
typedef struct {
    bool ok;
    double value;
} MaybeFloat;
typedef struct {
    bool ok;
    const String *value;
} MaybeString;

// Copy with a zero at the end, as C wants it. NULL if there is one inside.
static char *c_string(const String *string) {
    if (memchr(string->bytes, 0, string->length)) return NULL;
    char *copy = malloc(string->length + 1);
    if (!copy) end_panic("out of memory");
    memcpy(copy, string->bytes, string->length);
    copy[string->length] = 0;
    return copy;
}

void end_tryToInt(MaybeInt *result, const String *text) {
    *result = (MaybeInt){false, 0};
    size_t i = 0, length = text->length;
    bool negative = length && text->bytes[0] == '-';
    if (length && (negative || text->bytes[0] == '+')) i++;
    if (i == length) return;
    int64_t value = 0;
    for (; i < length; i++) {
        int digit = text->bytes[i] - '0';
        if (digit < 0 || digit > 9 || __builtin_mul_overflow(value, 10, &value)) return;
        // Counting down reaches the smallest number as well.
        if (negative ? __builtin_sub_overflow(value, digit, &value) : __builtin_add_overflow(value, digit, &value))
            return;
    }
    *result = (MaybeInt){true, value};
}

void end_tryToFloat(MaybeFloat *result, const String *text) {
    *result = (MaybeFloat){false, 0};
    // Leaves out what only C accepts, such as spaces and hexadecimal numbers.
    for (int64_t i = 0; i < text->length; i++) {
        if (!strchr("0123456789+-.eE", text->bytes[i]) || !text->bytes[i]) return;
    }
    char *copy = c_string(text), *end;
    double value = strtod(copy, &end);
    if (text->length && !*end) *result = (MaybeFloat){true, value};
    free(copy);
}

static const String no_text;

static bool is_utf8(const unsigned char *s, size_t length) {
    for (size_t i = 0; i < length;) {
        uint32_t c = s[i++];
        int more = c < 0x80 ? 0 : (c & 0xe0) == 0xc0 ? 1 : (c & 0xf0) == 0xe0 ? 2 : (c & 0xf8) == 0xf0 ? 3 : -1;
        if (more < 0 || i + more > length) return false;
        if (more) c &= 0x3f >> more;
        for (int k = 0; k < more; k++, i++) {
            if ((s[i] & 0xc0) != 0x80) return false;
            c = c << 6 | (s[i] & 0x3f);
        }
        static const uint32_t smallest[] = {0, 0x80, 0x800, 0x10000};
        if (c < smallest[more] || c > 0x10ffff || (c >= 0xd800 && c < 0xe000)) return false;
    }
    return true;
}

// Reads until a line ends or, if `whole`, until the file does. NULL at the end of the file.
static String *read_locked(FILE *file, bool whole) {
    size_t length = 0, capacity = 128;
    String *text = allocate(capacity);
    int c;
    while ((c = getc_unlocked(file)) != EOF) {
        if (length == capacity) {
            capacity *= 2;
            text = realloc(text, sizeof(String) + capacity);
            if (!text) end_panic("out of memory");
        }
        text->bytes[length++] = c;
        if (c == '\n' && !whole) break;
    }
    if (length == 0 && !whole) {
        free(text);
        return NULL;
    }
    text->length = length;
    return text;
}

static String *read_text(FILE *file, bool whole) {
    flockfile(file);
    String *text = read_locked(file, whole);
    funlockfile(file);
    return text;
}

void end_tryReadLine(MaybeString *result) {
    fflush(stdout);
    String *line = read_text(stdin, false);
    *result = (MaybeString){line, line ? line : &no_text};
    if (!line) return;
    if (!is_utf8((unsigned char *)line->bytes, line->length)) end_panic("the input is not valid UTF-8");
    if (line->bytes[line->length - 1] == '\n') line->length--;
    if (line->length && line->bytes[line->length - 1] == '\r') line->length--;
}

// What the library turns into its types of errors.
typedef enum { FINE = 0, NOT_FOUND = 1, NO_PERMISSION = 2, NOT_TEXT = 3, OTHER = 4 } Problem;

static const char *const not_text = "the file is not valid UTF-8";

typedef struct {
    int32_t problem;
    // The result, or the reason if there is a problem.
    const String *text;
} Outcome;

static Problem problem_of(int error) {
    switch (error) {
        case ENOENT:
        case ENOTDIR: return NOT_FOUND;
        case EACCES:
        case EPERM: return NO_PERMISSION;
        default: return OTHER;
    }
}

static Outcome failure(Problem problem, const char *reason) {
    return (Outcome){problem, from_bytes(reason, strlen(reason))};
}

static Outcome system_failure(int error) {
    return failure(problem_of(error), strerror(error));
}

static FILE *open_file(const String *path, const char *mode) {
    char *name = c_string(path);
    if (!name) {
        errno = EINVAL;
        return NULL;
    }
    FILE *file = fopen(name, mode);
    int error = errno;
    free(name);
    errno = error;
    return file;
}

void end_tryReadFile(Outcome *result, const String *path) {
    FILE *file = open_file(path, "rb");
    if (!file) {
        *result = system_failure(errno);
        return;
    }
    String *text = read_text(file, true);
    if (ferror(file)) {
        *result = system_failure(errno);
        free(text);
    } else if (!is_utf8((unsigned char *)text->bytes, text->length)) {
        *result = failure(NOT_TEXT, not_text);
        free(text);
    } else {
        *result = (Outcome){FINE, text};
    }
    fclose(file);
}

// The text is the reason if it failed, and empty otherwise.
void end_tryWriteFile(Outcome *result, const String *path, const String *text) {
    FILE *file = open_file(path, "wb");
    if (!file) {
        *result = system_failure(errno);
        return;
    }
    bool ok = fwrite(text->bytes, 1, text->length, file) == (size_t)text->length;
    int error = errno;
    if (fclose(file)) ok = false, error = errno;
    *result = ok ? (Outcome){FINE, &no_text} : system_failure(error);
}

void end_printErrorLine(const String *line) {
    fflush(stdout);
    flockfile(stderr);
    fwrite(line->bytes, 1, line->length, stderr);
    fputc('\n', stderr);
    funlockfile(stderr);
}

static int argument_count;
static char **argument_values;

void end_start(int32_t count, char **values) {
    argument_count = count;
    argument_values = values;
}

const Vec *end_args(void) {
    Vec *args = &no_elements;
    for (int i = 1; i < argument_count; i++) {
        size_t length = strlen(argument_values[i]);
        if (!is_utf8((unsigned char *)argument_values[i], length)) end_panic("an argument is not valid UTF-8");
        push_string(&args, from_bytes(argument_values[i], length));
    }
    return args;
}

// Threads
//
// `spawn` puts a task in a queue. Up to `limit` threads run code of the program at the same time.
// One that waits does not count, and another can go on in its place. So tasks that wait for each
// other always have a thread. If all threads wait, they would do so forever, and the program stops.
//
// One lock protects all of this, and whatever it is held for is short.

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

// A thread in the list of what it waits for. Whoever wakes it up takes it out, and counts it as
// running from that point on.
typedef struct Waiter {
    struct Waiter *next;
    pthread_cond_t awake;
    bool woken;
} Waiter;

typedef struct {
    Waiter *first, **last;
} Waiters;

// What a `Task`, `Sender`, `Receiver` or `Cleanup` points at. The count is that of the owners.
typedef struct {
    int64_t count;
    enum { TASK, SENDER, RECEIVER, CLEANUP } kind;
} Handle;

// A function value of the program. Its captures come after the count, code and release function.
typedef struct {
    int64_t count;
    Closure closure;
} Function;

typedef struct Task {
    Handle handle;
    enum { QUEUED, RUNNING, DONE } state;
    struct Task *next, *previous;
    Function *work;
    // A `Vec` with one element.
    Vec *result;
    Release *release;
    Waiters waiters;
} Task;

static Task *first_task, *last_task;
static Waiters idle, finish;
static pthread_t *workers;
static size_t worker_count, worker_capacity;
static int limit, running = 1;
static int64_t unfinished;
static bool leaving;

static void wait_in(Waiters *waiters, Waiter *waiter) {
    pthread_cond_init(&waiter->awake, NULL);
    waiter->woken = false;
    waiter->next = NULL;
    if (!waiters->first) waiters->last = &waiters->first;
    *waiters->last = waiter;
    waiters->last = &waiter->next;
    while (!waiter->woken) pthread_cond_wait(&waiter->awake, &lock);
    pthread_cond_destroy(&waiter->awake);
}

static bool wake_one(Waiters *waiters) {
    Waiter *waiter = waiters->first;
    if (!waiter) return false;
    waiters->first = waiter->next;
    waiter->woken = true;
    running++;
    pthread_cond_signal(&waiter->awake);
    return true;
}

static void wake_all(Waiters *waiters) {
    while (wake_one(waiters)) {}
}

static void *worker(void *unused);

// Let another thread run tasks, if there are any and not too many threads run already.
static void provide(void) {
    if (!first_task || running >= limit || wake_one(&idle)) return;
    if (worker_count == worker_capacity) {
        worker_capacity = worker_capacity ? worker_capacity * 2 : 16;
        workers = realloc(workers, worker_capacity * sizeof *workers);
        if (!workers) end_panic("out of memory");
    }
    pthread_attr_t attributes;
    pthread_attr_init(&attributes);
    // As much as the first thread normally has.
    pthread_attr_setstacksize(&attributes, 8 << 20);
    running++;
    if (pthread_create(&workers[worker_count], &attributes, worker, NULL)) end_panic("cannot start another thread");
    worker_count++;
    pthread_attr_destroy(&attributes);
}

// Give up the turn of this thread until something wakes it up.
static void block(Waiters *waiters) {
    // The first thread is one of those that wait, or the program would have ended.
    if (--running == 0 && !first_task) end_panic("all threads wait for each other, so none can go on");
    provide();
    Waiter waiter;
    wait_in(waiters, &waiter);
}

static void unqueue(Task *task) {
    *(task->previous ? &task->previous->next : &first_task) = task->next;
    *(task->next ? &task->next->previous : &last_task) = task->previous;
}

void end_release_handle(void *handle);

static void release_function(Function *function) {
    if (owners(&function->count) && drop_owner(&function->count)) end_free_box((Box *)function, end_release_closure);
}

static void release_vec(Vec *vec, Release *release) {
    if (owners(&vec->count) && drop_owner(&vec->count)) end_free_box((Box *)vec, release);
}

// Called without the lock. The task is not in the queue any more.
static void run(Task *task) {
    Vec *(*code)(void *) = (Vec * (*)(void *)) task->work->closure.code;
    Vec *result = code(task->work);
    // What it captured can be the last sender of a channel.
    release_function(task->work);
    pthread_mutex_lock(&lock);
    task->result = result;
    task->state = DONE;
    wake_all(&task->waiters);
    if (--unfinished == 0) wake_all(&finish);
    pthread_mutex_unlock(&lock);
    if (drop_owner(&task->handle.count)) end_release_handle(task);
}

static void *worker(void *unused) {
    (void)unused;
    pthread_mutex_lock(&lock);
    while (!leaving) {
        if (first_task && running <= limit) {
            Task *task = first_task;
            unqueue(task);
            task->state = RUNNING;
            // There may be more than one.
            provide();
            pthread_mutex_unlock(&lock);
            run(task);
            pthread_mutex_lock(&lock);
        } else {
            block(&idle);
        }
    }
    pthread_mutex_unlock(&lock);
    free(unowned);
    return NULL;
}

int32_t end_threadCount(void) {
    static int known;
    int count = __atomic_load_n(&known, __ATOMIC_RELAXED);
    if (!count) {
        const char *wanted = getenv("END_THREADS");
        count = wanted ? atoi(wanted) : (int)sysconf(_SC_NPROCESSORS_ONLN);
        if (count < 1) count = 1;
        if (count > 1024) count = 1024;
        __atomic_store_n(&known, count, __ATOMIC_RELAXED);
    }
    return count;
}

// Owns the function, which gives a `Vec` with one element.
void *end_start_task(Function *work, Release *release) {
    Task *task = calloc(1, sizeof(Task));
    if (!task) end_panic("out of memory");
    // One owner is whoever runs it.
    task->handle = (Handle){2, TASK};
    task->work = work;
    task->release = release;
    if (!end_threads) end_threads = 1;
    pthread_mutex_lock(&lock);
    limit = end_threadCount();
    unfinished++;
    task->previous = last_task;
    *(last_task ? &last_task->next : &first_task) = task;
    last_task = task;
    provide();
    pthread_mutex_unlock(&lock);
    return task;
}

// Gives another owner of the result.
Vec *end_taskResult(Task *task) {
    pthread_mutex_lock(&lock);
    if (task->state == QUEUED) {
        // Nobody works on it, so this thread does instead of waiting.
        unqueue(task);
        task->state = RUNNING;
        pthread_mutex_unlock(&lock);
        run(task);
        pthread_mutex_lock(&lock);
    }
    while (task->state != DONE) block(&task->waiters);
    Vec *result = task->result;
    pthread_mutex_unlock(&lock);
    if (owners(&result->count)) add_owner(&result->count);
    return result;
}

// After `main`: wait for all tasks, and end the threads.
void end_finish(void) {
    if (!end_threads) return;
    pthread_mutex_lock(&lock);
    while (unfinished) block(&finish);
    leaving = true;
    wake_all(&idle);
    pthread_mutex_unlock(&lock);
    for (size_t i = 0; i < worker_count; i++) pthread_join(workers[i], NULL);
    free(workers);
}

// Channels

typedef struct Message {
    struct Message *next;
    // With one element.
    Vec *value;
} Message;

// Both ends together. Each is released when it has no owners left.
typedef struct Channel {
    Handle receiver, sender;
    bool has_receiver, has_sender;
    Message *first, **last;
    int64_t length, limit;
    Release *release;
    Waiters receiving, sending;
} Channel;

static Channel *of_sender(Handle *sender) { return (Channel *)((char *)sender - offsetof(Channel, sender)); }

// A limit of zero means that there is none.
void *end_new_channel(int32_t limit, Release *release) {
    Channel *channel = calloc(1, sizeof(Channel));
    if (!channel) end_panic("out of memory");
    channel->receiver = (Handle){1, RECEIVER};
    channel->has_receiver = true;
    channel->last = &channel->first;
    channel->limit = limit;
    channel->release = release;
    return &channel->receiver;
}

// The one sender of a new channel.
void *end_senderOf(Handle *receiver) {
    Channel *channel = (Channel *)receiver;
    channel->sender = (Handle){1, SENDER};
    channel->has_sender = true;
    return &channel->sender;
}

// Owns the value. Drops it if nobody can receive it any more.
void end_channelPut(Handle *sender, Vec *value) {
    Channel *channel = of_sender(sender);
    Message *message = malloc(sizeof(Message));
    if (!message) end_panic("out of memory");
    *message = (Message){NULL, value};
    pthread_mutex_lock(&lock);
    while (channel->has_receiver && channel->limit && channel->length >= channel->limit) block(&channel->sending);
    bool is_open = channel->has_receiver;
    if (is_open) {
        *channel->last = message;
        channel->last = &message->next;
        channel->length++;
        wake_one(&channel->receiving);
    }
    pthread_mutex_unlock(&lock);
    if (!is_open) {
        free(message);
        release_vec(value, channel->release);
    }
}

bool end_channelIsOpen(Handle *sender) {
    pthread_mutex_lock(&lock);
    bool is_open = of_sender(sender)->has_receiver;
    pthread_mutex_unlock(&lock);
    return is_open;
}

// Without an element if there is nothing left, and nobody who could send more.
Vec *end_channelGet(Handle *receiver) {
    Channel *channel = (Channel *)receiver;
    pthread_mutex_lock(&lock);
    while (!channel->first && channel->has_sender) block(&channel->receiving);
    Message *message = channel->first;
    if (message) {
        channel->first = message->next;
        if (!channel->first) channel->last = &channel->first;
        channel->length--;
        wake_one(&channel->sending);
    }
    pthread_mutex_unlock(&lock);
    if (!message) return &no_elements;
    Vec *value = message->value;
    free(message);
    return value;
}

// Calls a function when it is released.
typedef struct {
    Handle handle;
    Function *work;
} Cleanup;

void *end_cleanupWith(Function *work) {
    Cleanup *cleanup = malloc(sizeof(Cleanup));
    if (!cleanup) end_panic("out of memory");
    *cleanup = (Cleanup){{1, CLEANUP}, work};
    return cleanup;
}

// Nobody has this any more.
void end_release_handle(void *pointer) {
    Handle *handle = pointer;
    if (handle->kind == CLEANUP) {
        Function *work = ((Cleanup *)pointer)->work;
        free(pointer);
        ((void (*)(void *))work->closure.code)(work);
        release_function(work);
        return;
    }
    if (handle->kind == TASK) {
        Task *task = pointer;
        release_vec(task->result, task->release);
        free(task);
        return;
    }
    Channel *channel = handle->kind == SENDER ? of_sender(handle) : (Channel *)handle;
    pthread_mutex_lock(&lock);
    Message *message = NULL;
    if (handle->kind == SENDER) {
        channel->has_sender = false;
        wake_all(&channel->receiving);
    } else {
        channel->has_receiver = false;
        message = channel->first;
        channel->first = NULL;
        wake_all(&channel->sending);
    }
    bool is_last = !channel->has_sender && !channel->has_receiver;
    Release *release = channel->release;
    pthread_mutex_unlock(&lock);
    if (is_last) free(channel);
    while (message) {
        Message *next = message->next;
        release_vec(message->value, release);
        free(message);
        message = next;
    }
}

// Constants
//
// They are computed when first used, by one thread. It can use other constants for that.

static Waiters constants;
static pthread_t constant_owner;
static int constant_depth;

void end_enter_constant(void) {
    if (!end_threads) return;
    pthread_mutex_lock(&lock);
    while (constant_depth && !pthread_equal(constant_owner, pthread_self())) block(&constants);
    constant_owner = pthread_self();
    constant_depth++;
    pthread_mutex_unlock(&lock);
}

void end_leave_constant(void) {
    if (!end_threads) return;
    pthread_mutex_lock(&lock);
    // The first thread can have started before there were others.
    if (constant_depth && --constant_depth == 0) wake_all(&constants);
    pthread_mutex_unlock(&lock);
}

// Files
//
// A program has the number of an open file. It says which entry of a table it is, and how often that
// was used before, so a number of a file that was closed is never one of another file.

typedef struct {
    pthread_mutex_t lock;
    FILE *file;
    int64_t id;
    // The first thing that went wrong, until somebody asks.
    char *problem;
    char *name;
} OpenFile;

typedef struct {
    int32_t problem;
    int64_t id;
    const String *reason;
} MaybeFile;

// Entries stay where they are, and are used again.
static OpenFile **open_files;
static int64_t open_files_count;
static pthread_mutex_t files_lock = PTHREAD_MUTEX_INITIALIZER;

// Also the part of the number for how often an entry was used.
enum { FILES_PER_USE = 1 << 20 };

static OpenFile *free_entry(void) {
    for (int64_t i = 0; i < open_files_count; i++) {
        if (pthread_mutex_trylock(&open_files[i]->lock)) continue;
        if (!open_files[i]->file) return open_files[i];
        pthread_mutex_unlock(&open_files[i]->lock);
    }
    if (open_files_count == FILES_PER_USE) end_panic("too many open files");
    open_files = realloc(open_files, (open_files_count + 1) * sizeof *open_files);
    OpenFile *entry = calloc(1, sizeof *entry);
    if (!open_files || !entry) end_panic("out of memory");
    pthread_mutex_init(&entry->lock, NULL);
    pthread_mutex_lock(&entry->lock);
    entry->id = open_files_count;
    open_files[open_files_count++] = entry;
    return entry;
}

// 0 is for reading, 1 for a new file, and 2 for adding to one.
void end_tryOpen(MaybeFile *result, const String *path, int32_t mode) {
    static const char *const modes[] = {"rb", "wb", "ab"};
    FILE *file = open_file(path, modes[mode]);
    if (file && mode == 0) {
        // Directories can be opened, but not read.
        int first = getc(file);
        if (first != EOF) {
            ungetc(first, file);
        } else if (ferror(file)) {
            int error = errno;
            fclose(file);
            file = NULL;
            errno = error;
        }
    }
    if (!file) {
        Outcome failed = system_failure(errno);
        *result = (MaybeFile){failed.problem, 0, failed.text};
        return;
    }
    pthread_mutex_lock(&files_lock);
    OpenFile *entry = free_entry();
    entry->file = file;
    entry->id += FILES_PER_USE;
    entry->name = c_string(path);
    *result = (MaybeFile){FINE, entry->id, &no_text};
    pthread_mutex_unlock(&entry->lock);
    pthread_mutex_unlock(&files_lock);
}

// With its lock, or NULL if this one was closed.
static OpenFile *find_file(int64_t id) {
    pthread_mutex_lock(&files_lock);
    int64_t index = id % FILES_PER_USE;
    OpenFile *entry = index >= 0 && index < open_files_count ? open_files[index] : NULL;
    pthread_mutex_unlock(&files_lock);
    if (!entry) return NULL;
    pthread_mutex_lock(&entry->lock);
    if (entry->id == id && entry->file) return entry;
    pthread_mutex_unlock(&entry->lock);
    return NULL;
}

static OpenFile *need_file(int64_t id) {
    OpenFile *entry = find_file(id);
    if (!entry) end_panic("this file was closed already");
    return entry;
}

static void note_problem(OpenFile *entry, const char *problem) {
    if (!entry->problem) entry->problem = strdup(problem);
}

// Without its line break. Nothing at the end, or if it cannot be read, which is noted.
void end_fileLine(MaybeString *result, int64_t id) {
    OpenFile *entry = need_file(id);
    *result = (MaybeString){false, &no_text};
    errno = 0;
    String *line = entry->problem ? NULL : read_text(entry->file, false);
    if (ferror(entry->file)) note_problem(entry, strerror(errno));
    if (line && !is_utf8((unsigned char *)line->bytes, line->length)) note_problem(entry, not_text);
    if (line && entry->problem) {
        free(line);
    } else if (line) {
        if (line->bytes[line->length - 1] == '\n') line->length--;
        if (line->length && line->bytes[line->length - 1] == '\r') line->length--;
        *result = (MaybeString){true, line};
    }
    pthread_mutex_unlock(&entry->lock);
}

void end_fileWrite(int64_t id, const String *text) {
    OpenFile *entry = need_file(id);
    errno = 0;
    if (fwrite(text->bytes, 1, text->length, entry->file) != (size_t)text->length) {
        note_problem(entry, strerror(errno ? errno : EIO));
    }
    pthread_mutex_unlock(&entry->lock);
}

// Gives the first problem, which belongs to the caller. Keeps the lock.
static char *close_entry(OpenFile *entry) {
    if (fclose(entry->file)) note_problem(entry, strerror(errno));
    char *problem = entry->problem;
    entry->file = NULL;
    entry->problem = NULL;
    return problem;
}

// The text is the reason if anything went wrong since the file was opened.
void end_fileClose(Outcome *result, int64_t id) {
    OpenFile *entry = need_file(id);
    char *problem = close_entry(entry);
    free(entry->name);
    pthread_mutex_unlock(&entry->lock);
    // Apart from this, the reasons are those of the system.
    Problem kind = problem && !strcmp(problem, not_text) ? NOT_TEXT : OTHER;
    *result = problem ? failure(kind, problem) : (Outcome){FINE, &no_text};
    free(problem);
}

// When nobody has the file any more. Nobody can ask what went wrong either, so it is printed.
void end_fileRelease(int64_t id) {
    OpenFile *entry = find_file(id);
    if (!entry) return;
    char *problem = close_entry(entry);
    if (problem) {
        fflush(stdout);
        fprintf(stderr, "%s: %s\n", entry->name, problem);
    }
    free(problem);
    free(entry->name);
    pthread_mutex_unlock(&entry->lock);
}

// Before the program stops without releasing anything. Does not wait for a thread that uses a file.
static void save_files(void) {
    if (pthread_mutex_trylock(&files_lock)) return;
    for (int64_t i = 0; i < open_files_count; i++) {
        if (pthread_mutex_trylock(&open_files[i]->lock)) continue;
        if (open_files[i]->file) fflush(open_files[i]->file);
        pthread_mutex_unlock(&open_files[i]->lock);
    }
    pthread_mutex_unlock(&files_lock);
}

void end_tryRemoveFile(Outcome *result, const String *path) {
    char *name = c_string(path);
    bool ok = name && !unlink(name);
    *result = ok ? (Outcome){FINE, &no_text} : system_failure(name ? errno : EINVAL);
    free(name);
}

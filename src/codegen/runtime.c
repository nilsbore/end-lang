// What compiled programs need besides their own code.

// With MinGW, `snprintf` is its own one then, since those of older versions of Windows round differently.
#define __USE_MINGW_ANSI_STDIO 1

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
static bool is_wanted(const char *message);

// Stop the program, from any thread. Others may still run, so this does not clean up.
static _Noreturn void stop(int code) {
    static char stopping;
    if (__atomic_exchange_n(&stopping, 1, __ATOMIC_ACQ_REL)) {
        end_sys_pause();
    }
    fflush(stdout);
    fflush(stderr);
    save_files();
    end_sys_finish();
    _exit(code);
}

// This thread may be in the middle of anything.
void end_stack_overflow(void) {
    static const char message[] = "too many calls inside each other, such as a recursion without an end\n";
    if (is_wanted(message)) stop(0);
    // Without the lock of `stderr`, which could be held by a thread that waits.
    ssize_t written = write(STDERR_FILENO, message, sizeof message - 1);
    (void)written;
    stop(101);
}

// Values of type `String` point to one of these. Strings are never changed. Most have their bytes in `own`, with a zero after them for C. A part of another
// text only points into that one, and has the address of it in `own`. So it has no zero at the end.
typedef struct {
    int64_t count;
    int64_t length;
    char *bytes;
    char own[];
} String;

// A test can be about a program that has to stop. Then it stops with zero, if the message has this in it.
static const String *wanted_message;

static bool is_wanted(const char *message) {
    if (!wanted_message) return false;
    char wanted[1024];
    snprintf(wanted, sizeof wanted, "%.*s", (int)wanted_message->length, wanted_message->bytes);
    return strstr(message, wanted);
}

void end_shouldStop(const String *message) {
    // Until the end of the program
    if (owners(&message->count)) add_owner((int64_t *)&message->count);
    wanted_message = message;
}

// Where a debugger finds variables that have no value any more. `emit.rs` knows its size.
const unsigned char end_nowhere[4096] = {[0 ... 4095] = 0xff};

// Debuggers stop here when something has gone wrong (`debugger.py`), so it must not become a part of its caller.
__attribute__((noinline)) void end_has_failed(void) { __asm__ volatile(""); }

static _Noreturn void stop_with(const char *message) {
    fflush(stdout);
    if (is_wanted(message)) stop(0);
    fprintf(stderr, "%s\n", message);
    if (wanted_message) {
        fprintf(stderr, "the message should have this in it: %.*s\n", (int)wanted_message->length, wanted_message->bytes);
    }
    end_has_failed();
    stop(101);
}

_Noreturn void end_panic(const char *message) { stop_with(message); }

_Noreturn void end_panic_at(const char *position, const char *message) {
    char text[1024];
    snprintf(text, sizeof text, "%s: %s", position, message);
    stop_with(text);
}

// The arms of a `match` cover everything, which the type checker has found out, but nobody else.
_Noreturn void end_cannot_happen(void) { stop_with("the compiler has made a mistake: no arm of a `match` fits"); }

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

// How much memory a text with this length has. That is up to a quarter more than it needs, so that one that grows a bit at a time is seldom moved. All texts with
// the same size have room for the longest of them, so nothing else has to remember the capacity.
static size_t text_size(size_t length) {
    size_t size = sizeof(String) + length + 1, step = 16;
    while (size > step * 8) step *= 2;
    return (size + step - 1) / step * step;
}

static String *allocate(size_t length) {
    String *string = malloc(text_size(length));
    if (!string) end_panic("out of memory");
    string->count = 1;
    string->length = length;
    string->bytes = string->own;
    string->bytes[length] = 0;
    return string;
}

// The text that this is a part of, which is never a part itself. NULL for all others.
static String *whole_of(const String *text) { return text->bytes == text->own ? NULL : *(String **)text->own; }

// Nobody has this text any more.
void end_free_text(String *text) {
    String *whole = whole_of(text);
    if (whole && owners(&whole->count) && drop_owner(&whole->count)) free(whole);
    free(text);
}

static const String *from_bytes(const char *bytes, size_t length) {
    String *string = allocate(length);
    memcpy(string->bytes, bytes, length);
    return string;
}

// Shorter parts are copied, since that takes no longer, and a few letters should not keep a large text in the memory.
enum { SHORTEST_PART = 65 };

static const String *part_of(const String *text, const char *bytes, size_t length) {
    if (length == (size_t)text->length) {
        if (owners(&text->count)) add_owner((int64_t *)&text->count);
        return text;
    }
    if (length < SHORTEST_PART) return from_bytes(bytes, length);
    String *whole = whole_of(text);
    if (!whole) whole = (String *)text;
    if (owners(&whole->count)) add_owner(&whole->count);
    String *part = malloc(sizeof(String) + sizeof whole);
    if (!part) end_panic("out of memory");
    *part = (String){1, length, (char *)bytes};
    memcpy(part->own, &whole, sizeof whole);
    return part;
}

const String *end_string_add(const String *a, const String *b) {
    String *string = allocate(a->length + b->length);
    memcpy(string->bytes, a->bytes, a->length);
    memcpy(string->bytes + a->length, b->bytes, b->length);
    return string;
}

// `text += other`, where the text only moves if it has other owners, or no room left.
void end_addInPlace(const String **variable, const String *other) {
    String *text = (String *)*variable;
    size_t length = text->length, more = other->length;
    if (owners(&text->count) != 1 || whole_of(text)) {
        *variable = end_string_add(text, other);
        // The other owners can be threads that gave it up in the meantime.
        if (owners(&text->count) && drop_owner(&text->count)) end_free_text(text);
        return;
    }
    bool is_same = text == other;
    if (text_size(length + more) != text_size(length)) {
        text = realloc(text, text_size(length + more));
        if (!text) end_panic("out of memory");
        text->bytes = text->own;
        *variable = text;
    }
    memcpy(text->bytes + length, is_same ? text->bytes : other->bytes, more);
    text->length = length + more;
    text->bytes[length + more] = 0;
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

static char *encode(char *to, uint32_t c);

const String *end_char_to_string(uint32_t c) {
    char bytes[4];
    return from_bytes(bytes, encode(bytes, c) - bytes);
}

// C writes and reads numbers with the decimal point of the user's country, if a library such as GTK has called `setlocale`. Texts
// always have a `.`, so whatever is between the digits becomes one.
static void use_point(char *text) {
    char *to = text;
    for (const char *from = text; *from; from++) {
        if (strchr("0123456789+-e", *from)) *to++ = *from;
        else if (to == text || to[-1] != '.') *to++ = '.';
    }
    *to = 0;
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
    use_point(buffer);
    return from_bytes(buffer, strlen(buffer));
}

// With this many digits after the point. Rounds the exact value, to an even digit if two are equally near. Zero never has a `-`.
const String *end_fixedText(double value, int32_t digits) {
    if (!isfinite(value)) return float_to_string(value, 0);
    size_t size = snprintf(NULL, 0, "%.*f", digits, value) + 1;
    char *text = malloc(size);
    if (!text) end_panic("out of memory");
    snprintf(text, size, "%.*f", digits, value);
    use_point(text);
    const char *start = text;
    if (*text == '-' && !text[strspn(text, "-0.")]) start++;
    const String *string = from_bytes(start, strlen(start));
    free(text);
    return string;
}

const String *end_f64_to_string(double value) { return float_to_string(value, 0); }
const String *end_f32_to_string(float value) { return float_to_string(value, 1); }

// Messages with a position

_Noreturn void end_stop(const char *position, const String *message) {
    size_t size = strlen(position) + message->length + 3;
    char *text = malloc(size);
    if (!text) end_panic("out of memory");
    snprintf(text, size, "%s: %.*s", position, (int)message->length, message->bytes);
    stop_with(text);
}

_Noreturn void end_bad_index(const char *position, int64_t index, int64_t length) {
    char text[200];
    // What `Map.positionOf` gives.
    if (index == INT32_MIN) {
        snprintf(text, sizeof text, "there is no such key in this Map with %lld entries", (long long)length);
    } else {
        snprintf(text, sizeof text, "index %lld is outside of the %lld elements", (long long)index, (long long)length);
    }
    end_panic_at(position, text);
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

// Without elements, but with space for them.
void *end_vec_room(int32_t count, int64_t size) { return count > 0 ? vec_with(count, size) : &no_elements; }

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
        // Programs push without asking here as long as there is room, so there may not be too much.
        int64_t capacity = vec->length < vec->capacity ? vec->capacity : vec->length * 2;
        if (capacity > INT32_MAX) capacity = INT32_MAX;
        vec = move_vec(variable, size, retain, release, capacity < 4 ? 4 : capacity);
    }
    return vec->elements + vec->length++ * size;
}

// Copies the elements from `start` up to `end` of another one, which has them.
void end_vec_add_range(Vec **variable, int64_t size, Retain *retain, Release *release, const Vec *other, int32_t start, int32_t end) {
    if (start < 0 || end > other->length) end_bad_index("end", end, other->length);
    if (start >= end) return;
    Vec *vec = *variable;
    int64_t count = end - start, length = vec->length + count;
    if (length > INT32_MAX) end_panic("a Vec cannot have more than 2147483647 elements");
    if (owners(&vec->count) != 1 || length > vec->capacity) {
        int64_t capacity = vec->length ? vec->length * 2 : 0;
        if (capacity > INT32_MAX) capacity = INT32_MAX;
        vec = move_vec(variable, size, retain, release, length > capacity ? length : capacity);
    }
    char *place = vec->elements + vec->length * size;
    memcpy(place, other->elements + start * size, count * size);
    if (retain) {
        for (int64_t i = 0; i < count; i++) retain(place + i * size);
    }
    vec->length = length;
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

// The bytes of a `String` are always valid UTF-8. Everything that makes one from bytes of unknown origin checks that
// with `valid_utf8`.

static int utf8_length(uint32_t c) { return c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4; }

static char *encode(char *to, uint32_t c) {
    if (c < 0x80) {
        *to++ = c;
        return to;
    }
    int more = utf8_length(c) - 1;
    *to++ = (0xff00 >> (more + 1) & 0xff) | c >> 6 * more;
    while (more--) *to++ = 0x80 | (c >> 6 * more & 0x3f);
    return to;
}

// The character that starts here, which is moved behind it.
static uint32_t decode(const char **from) {
    const unsigned char *bytes = (const unsigned char *)*from;
    uint32_t c = *bytes++;
    if (c >= 0x80) {
        int more = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        c &= 0x3f >> more;
        while (more--) c = c << 6 | (*bytes++ & 0x3f);
    }
    *from = (const char *)bytes;
    return c;
}

static bool is_boundary(char byte) { return (byte & 0xc0) != 0x80; }

// How many bytes at the start are valid. If those are not all, `*wrong` bytes after them belong to the same mistake,
// or all that are left if a character is not complete at the end.
static size_t valid_utf8(const char *text, size_t length, size_t *wrong) {
    const unsigned char *s = (const unsigned char *)text;
    size_t i = 0;
    while (i < length) {
        unsigned char c = s[i];
        if (c < 0x80) {
            i++;
            continue;
        }
        int more = c >= 0xc2 && c <= 0xdf ? 1 : c >= 0xe0 && c <= 0xef ? 2 : c >= 0xf0 && c <= 0xf4 ? 3 : 0;
        // The second byte has limits, for the shortest form, no surrogates, and nothing above U+10FFFF.
        unsigned char low = c == 0xe0 ? 0xa0 : c == 0xf0 ? 0x90 : 0x80, high = c == 0xed ? 0x9f : c == 0xf4 ? 0x8f : 0xbf;
        int k = 1;
        for (; k <= more && i + k < length; k++) {
            if (s[i + k] < low || s[i + k] > high) break;
            low = 0x80;
            high = 0xbf;
        }
        if (!more || k <= more) {
            *wrong = k;
            return i;
        }
        i += more + 1;
    }
    *wrong = 0;
    return length;
}

static bool is_utf8(const char *text, size_t length) {
    size_t wrong;
    return valid_utf8(text, length, &wrong) == length;
}

int32_t end_textLength(const String *text) {
    if (text->length > INT32_MAX) end_panic("a text with more than 2 GB has no length");
    return text->length;
}

bool end_isCharBoundary(const String *text, int32_t at) {
    return at == text->length || (at >= 0 && at < text->length && is_boundary(text->bytes[at]));
}

// Only for positions that were checked.
const String *end_sliceText(const String *text, int32_t start, int32_t end) {
    return part_of(text, text->bytes + start, end - start);
}

uint32_t end_charAt(const String *text, int32_t at) {
    const char *from = text->bytes + at;
    return decode(&from);
}

const Vec *end_bytes(const String *text) {
    if (!text->length) return &no_elements;
    Vec *vec = end_vec_new(end_textLength(text), 1);
    memcpy(vec->elements, text->bytes, text->length);
    return vec;
}

int32_t end_validBytes(const Vec *bytes) {
    size_t wrong;
    return valid_utf8(bytes->elements, bytes->length, &wrong);
}

// Only for bytes that were checked.
const String *end_textOf(const Vec *bytes) { return from_bytes(bytes->elements, bytes->length); }

static const String *lossy(const char *from, size_t length) {
    size_t used = 0, wrong;
    // One wrong byte becomes three.
    String *text = allocate(length * 3);
    while (length) {
        size_t valid = valid_utf8(from, length, &wrong);
        memcpy(text->bytes + used, from, valid);
        used += valid;
        if (wrong) used = encode(text->bytes + used, 0xfffd) - text->bytes;
        from += valid + wrong;
        length -= valid + wrong;
    }
    text->length = used;
    text->bytes[used] = 0;
    return text;
}

const String *end_lossyText(const Vec *bytes) { return lossy(bytes->elements, bytes->length); }

const String *end_textOfChars(const Vec *chars) {
    const uint32_t *codes = (const uint32_t *)chars->elements;
    size_t length = 0;
    for (int64_t i = 0; i < chars->length; i++) length += utf8_length(codes[i]);
    String *string = allocate(length);
    char *to = string->bytes;
    for (int64_t i = 0; i < chars->length; i++) to = encode(to, codes[i]);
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
    if (!part->length) return text;
    const char *end = text + length;
    while (end - text >= part->length && (text = memchr(text, part->bytes[0], end - text - part->length + 1))) {
        if (!memcmp(text, part->bytes, part->length)) return text;
        text++;
    }
    return NULL;
}

// -1 if it is not there. A valid part never starts in the middle of a character.
int32_t end_findText(const String *text, const String *part) {
    const char *found = find(text->bytes, text->length, part);
    return found ? found - text->bytes : -1;
}

int32_t end_findLastText(const String *text, const String *part) {
    for (int64_t at = text->length - part->length; at >= 0; at--) {
        if (!memcmp(text->bytes + at, part->bytes, part->length)) return at;
    }
    return -1;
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
        push_string(&parts, part_of(text, start, next - start));
        start = next + separator->length;
    }
    push_string(&parts, part_of(text, start, end - start));
    return parts;
}

bool end_endsWith(const String *text, const String *part) {
    int64_t at = text->length - part->length;
    return at >= 0 && !memcmp(text->bytes + at, part->bytes, part->length);
}

// Properties of characters, from the tables in `unicode.c`

static bool in_ranges(uint32_t c, const CharRange *ranges, size_t count) {
    // The last range that starts at `c` or before.
    size_t from = 0, to = count;
    while (from < to) {
        size_t middle = (from + to) / 2;
        if (ranges[middle].first <= c) from = middle + 1;
        else to = middle;
    }
    if (!from) return false;
    const CharRange *range = &ranges[from - 1];
    return c <= range->last && (c - range->first) % range->step == 0;
}

#define COUNT(table) (sizeof table / sizeof *table)
#define IS(c, table) in_ranges(c, table, COUNT(table))

bool end_isAlphabetic(uint32_t c) {
    if (c < 0x80) return (c | 32) >= 'a' && (c | 32) <= 'z';
    return IS(c, alphabetic);
}
bool end_isNumeric(uint32_t c) { return c < 0x80 ? c >= '0' && c <= '9' : IS(c, numeric); }
bool end_isWhitespace(uint32_t c) { return c < 0x80 ? c == ' ' || (c >= '\t' && c <= '\r') : IS(c, white_space); }
bool end_isUppercase(uint32_t c) { return c < 0x80 ? c >= 'A' && c <= 'Z' : IS(c, upper_case); }
bool end_isLowercase(uint32_t c) { return c < 0x80 ? c >= 'a' && c <= 'z' : IS(c, lower_case); }

typedef struct {
    const CaseRange *ranges;
    size_t count;
    const SpecialCase *special;
    size_t special_count;
} CaseTable;

static const CaseTable upper_table = {to_upper, COUNT(to_upper), to_upper_special, COUNT(to_upper_special)};
static const CaseTable lower_table = {to_lower, COUNT(to_lower), to_lower_special, COUNT(to_lower_special)};

// A character that would become several stays the same.
static uint32_t change_case(uint32_t c, const CaseTable *table) {
    size_t from = 0, to = table->count;
    while (from < to) {
        size_t middle = (from + to) / 2;
        if (table->ranges[middle].range.first <= c) from = middle + 1;
        else to = middle;
    }
    if (!from) return c;
    const CaseRange *found = &table->ranges[from - 1];
    return in_ranges(c, &found->range, 1) ? c + found->change : c;
}

uint32_t end_upperCase(uint32_t c) {
    if (c < 0x80) return c >= 'a' && c <= 'z' ? c - 32 : c;
    return change_case(c, &upper_table);
}

uint32_t end_lowerCase(uint32_t c) {
    if (c < 0x80) return c >= 'A' && c <= 'Z' ? c + 32 : c;
    return change_case(c, &lower_table);
}

// Whether a `Σ` between these is the last letter of a word.
static bool ends_word(const String *text, const char *before, const char *after) {
    const char *start = text->bytes, *end = text->bytes + text->length;
    uint32_t c;
    do {
        if (before == start) return false;
        do before--;
        while (!is_boundary(*before));
        const char *at = before;
        c = decode(&at);
    } while (IS(c, case_ignorable));
    if (!IS(c, cased)) return false;
    do {
        if (after == end) return true;
        c = decode(&after);
    } while (IS(c, case_ignorable));
    return !IS(c, cased);
}

static const String *changed_text(const String *text, const CaseTable *table) {
    // Nothing becomes more than three times as long.
    String *changed = allocate(text->length * 3);
    char *to = changed->bytes;
    const char *from = text->bytes, *end = text->bytes + text->length;
    bool is_upper = table == &upper_table;
    while (from < end) {
        const char *before = from;
        uint32_t c = decode(&from);
        if (c < 0x80) {
            *to++ = is_upper ? end_upperCase(c) : end_lowerCase(c);
            continue;
        }
        if (!is_upper && c == 0x3a3) {
            to = encode(to, ends_word(text, before, from) ? 0x3c2 : 0x3c3);
            continue;
        }
        const SpecialCase *special = NULL;
        for (size_t i = 0; i < table->special_count && table->special[i].from <= c; i++) {
            if (table->special[i].from == c) special = &table->special[i];
        }
        if (special) {
            for (int i = 0; i < 3 && special->to[i]; i++) to = encode(to, special->to[i]);
        } else {
            to = encode(to, change_case(c, table));
        }
    }
    const String *result = from_bytes(changed->bytes, to - changed->bytes);
    free(changed);
    return result;
}

const String *end_upperText(const String *text) { return changed_text(text, &upper_table); }
const String *end_lowerText(const String *text) { return changed_text(text, &lower_table); }

// Characters as people see them, which can be several of Unicode: extended grapheme clusters, by the rules of
// https://www.unicode.org/reports/tr29/

static GraphemeClass class_of(uint32_t c) {
    if (c < 0x300) {
        if (c >= ' ' && c < 0x7f) return OTHER_CLASS;
        if (c < ' ') return c == '\r' ? CR : c == '\n' ? LF : CONTROL;
    }
    // Syllables of a first letter and a vowel, and 27 for each with a last letter.
    if (c >= 0xac00 && c <= 0xd7a3) return (c - 0xac00) % 28 ? HANGUL_LVT : HANGUL_LV;
    size_t from = 0, to = COUNT(grapheme_classes);
    while (from < to) {
        size_t middle = (from + to) / 2;
        if (grapheme_classes[middle].first <= c) from = middle + 1;
        else to = middle;
    }
    if (!from || c > grapheme_classes[from - 1].last) return OTHER_CLASS;
    return grapheme_classes[from - 1].class;
}

// What came before in the same grapheme.
typedef struct {
    GraphemeClass last;
    // An odd number of halves of a flag.
    bool half_flag;
    // A pictograph, and only `EXTEND` and the like after it.
    bool pictograph;
    // That, and a joiner at the end.
    bool joined;
    // A consonant of an Indic script, only `EXTEND` and the like after it, and a linker among those.
    bool consonant, linked;
} Cluster;

static bool is_extending(GraphemeClass class) {
    return class == EXTEND || class == LINKER || class == NON_JOINER || class == JOINER;
}

static bool continues(const Cluster *before, GraphemeClass next) {
    GraphemeClass last = before->last;
    if (last == CR) return next == LF;
    if (last == LF || last == CONTROL || next == CR || next == LF || next == CONTROL) return false;
    if (is_extending(next) || next == SPACING || last == PREPEND) return true;
    switch (next) {
        case HANGUL_L:
        case HANGUL_LV:
        case HANGUL_LVT: return last == HANGUL_L;
        case HANGUL_V: return last == HANGUL_L || last == HANGUL_LV || last == HANGUL_V;
        case HANGUL_T: return last == HANGUL_LV || last == HANGUL_V || last == HANGUL_LVT || last == HANGUL_T;
        case CONSONANT: return before->linked;
        case PICTOGRAPH: return before->joined;
        case REGIONAL: return before->half_flag;
        default: return false;
    }
}

static void add_to_cluster(Cluster *cluster, GraphemeClass next) {
    cluster->half_flag = next == REGIONAL && !cluster->half_flag;
    cluster->joined = next == JOINER && cluster->pictograph;
    cluster->pictograph = next == PICTOGRAPH || (cluster->pictograph && is_extending(next) && next != JOINER);
    cluster->consonant = next == CONSONANT || (cluster->consonant && is_extending(next) && next != NON_JOINER);
    cluster->linked = cluster->consonant && next != CONSONANT && (cluster->linked || next == LINKER);
    cluster->last = next;
}

// The end of the grapheme that starts at `at`, which is not after `end`.
int32_t end_graphemeEnd(const String *text, int32_t at, int32_t end) {
    const char *from = text->bytes + at, *stop = text->bytes + end;
    // Most texts are simple.
    if (end - at >= 2 && !(from[0] & 0x80) && !(from[1] & 0x80) && from[0] != '\r') return at + 1;
    Cluster cluster = {0};
    add_to_cluster(&cluster, class_of(decode(&from)));
    while (from < stop) {
        const char *next = from;
        GraphemeClass class = class_of(decode(&next));
        if (!continues(&cluster, class)) break;
        add_to_cluster(&cluster, class);
        from = next;
    }
    return from - text->bytes;
}

// The start of the grapheme that ends at `end`, which is not before `start`.
int32_t end_graphemeStart(const String *text, int32_t start, int32_t end) {
    const char *bytes = text->bytes, *at = bytes + end, *stop = bytes + start;
    if (end - start >= 2 && !(at[-1] & 0x80) && !(at[-2] & 0x80) && at[-1] != '\n') return end - 1;
    // Go back to a place where a grapheme surely ends, and then forward again.
    GraphemeClass after = OTHER_CLASS;
    while (at > stop) {
        const char *before = at - 1;
        while (!is_boundary(*before)) before--;
        const char *next = before;
        GraphemeClass class = class_of(decode(&next));
        // Whatever is before this character, the next one does not continue it.
        Cluster possible = {.last = class, .half_flag = class == REGIONAL, .joined = class == JOINER, .linked = is_extending(class)};
        if (at < bytes + end && !continues(&possible, after)) break;
        at = before;
        after = class;
    }
    int32_t from = at - bytes;
    for (;;) {
        int32_t next = end_graphemeEnd(text, from, end);
        if (next >= end) return from;
        from = next;
    }
}

const String *end_trimmed(const String *text, bool at_start, bool at_end) {
    const char *start = text->bytes, *end = text->bytes + text->length;
    while (at_start && start < end) {
        const char *next = start;
        if (!end_isWhitespace(decode(&next))) break;
        start = next;
    }
    while (at_end && start < end) {
        const char *last = end - 1;
        while (!is_boundary(*last)) last--;
        const char *at = last;
        if (!end_isWhitespace(decode(&at))) break;
        end = last;
    }
    return part_of(text, start, end - start);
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
    // `strtod` wants the decimal point that `snprintf` writes, see `use_point`.
    char zero[16];
    int point = snprintf(zero, sizeof zero, "%.1f", 0.0) - 2;
    char *copy = malloc(text->length * point + 1), *to = copy, *end;
    if (!copy) end_panic("out of memory");
    for (int64_t i = 0; i < text->length; i++) {
        if (text->bytes[i] != '.') *to++ = text->bytes[i];
        else {
            memcpy(to, zero + 1, point);
            to += point;
        }
    }
    *to = 0;
    double value = strtod(copy, &end);
    if (text->length && !*end) *result = (MaybeFloat){true, value};
    free(copy);
}

static const String no_text = {0, 0, (char *)no_text.own, {0}};

// Reads until a line ends or, if `whole`, until the file does. NULL at the end of the file.
static String *read_locked(FILE *file, bool whole) {
    size_t length = 0, capacity = 128;
    String *text = allocate(capacity);
    int c;
    while ((c = getc_unlocked(file)) != EOF) {
        if (length == capacity) {
            capacity *= 2;
            text = realloc(text, text_size(capacity));
            if (!text) end_panic("out of memory");
            text->bytes = text->own;
        }
        text->bytes[length++] = c;
        if (c == '\n' && !whole) break;
    }
    if (length == 0 && !whole) {
        free(text);
        return NULL;
    }
    text->length = length;
    text->bytes[length] = 0;
    return text;
}

static String *read_text(FILE *file, bool whole) {
    flockfile(file);
    String *text = read_locked(file, whole);
    funlockfile(file);
    return text;
}

// What the library turns into its types of errors.
typedef enum { FINE = 0, NOT_FOUND = 1, NO_PERMISSION = 2, NOT_TEXT = 3, OTHER = 4, CLOSED = 5 } Problem;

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

// Says which line has the mistake, if the first `length` bytes are valid.
static void describe_bad_line(char *message, size_t size, const char *text, size_t length, int64_t line) {
    for (size_t i = 0; i < length; i++) line += text[i] == '\n';
    snprintf(message, size, "line %lld is not valid UTF-8", (long long)line);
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
    FILE *file = end_sys_open(name, mode);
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
    } else if (!is_utf8(text->bytes, text->length)) {
        char message[64];
        size_t wrong, valid = valid_utf8(text->bytes, text->length, &wrong);
        describe_bad_line(message, sizeof message, text->bytes, valid, 1);
        *result = failure(NOT_TEXT, message);
        free(text);
    } else {
        *result = (Outcome){FINE, text};
    }
    fclose(file);
}

typedef struct {
    int32_t problem;
    const Vec *bytes;
    const String *reason;
} MaybeBytes;

void end_tryReadBytes(MaybeBytes *result, const String *path) {
    *result = (MaybeBytes){FINE, &no_elements, &no_text};
    FILE *file = open_file(path, "rb");
    String *text = file ? read_text(file, true) : NULL;
    if (!file || ferror(file)) {
        Outcome failed = system_failure(errno);
        result->problem = failed.problem;
        result->reason = failed.text;
    } else {
        result->bytes = end_bytes(text);
    }
    free(text);
    if (file) fclose(file);
}

static void write_bytes(Outcome *result, const String *path, const char *bytes, int64_t length);

// The text is the reason if it failed, and empty otherwise.
void end_tryWriteFile(Outcome *result, const String *path, const String *text) {
    write_bytes(result, path, text->bytes, text->length);
}

void end_tryWriteBytes(Outcome *result, const String *path, const Vec *bytes) {
    write_bytes(result, path, bytes->elements, bytes->length);
}

static void write_bytes(Outcome *result, const String *path, const char *bytes, int64_t length) {
    FILE *file = open_file(path, "wb");
    if (!file) {
        *result = system_failure(errno);
        return;
    }
    bool ok = fwrite(bytes, 1, length, file) == (size_t)length;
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

static void own_this_thread(void);

void end_start(int32_t count, char **values) {
    own_this_thread();
    end_sys_start(count, values);
    end_sys_watch_stack();
}

// The one that it has is not for the program itself.
static bool has_no_arguments;

const Vec *end_args(void) {
    Vec *args = &no_elements;
    int count;
    char **values = end_sys_arguments(&count);
    for (int i = 1; i < count && !has_no_arguments; i++) {
        size_t length = strlen(values[i]);
        if (!is_utf8(values[i], length)) end_panic("an argument is not valid UTF-8");
        push_string(&args, from_bytes(values[i], length));
    }
    return args;
}

// How this program was started, or nothing if that is no text
const String *end_programPath(void) {
    int count;
    char **values = end_sys_arguments(&count);
    size_t length = count > 0 ? strlen(values[0]) : 0;
    return is_utf8(length ? values[0] : "", length) ? from_bytes(length ? values[0] : "", length) : from_bytes("", 0);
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

// What a `Task`, `Sender`, `Receiver`, `Cleanup`, `Timer` or `Weak` points at. The count is that of the owners.
typedef struct {
    int64_t count;
    enum { TASK, SENDER, RECEIVER, CLEANUP, TIMER, FOREIGN, WEAK } kind;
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
    // If it calls the function of a timer, which has no result.
    struct Timer *timer;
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
// Those of them that wait for something outside, such as the input. Others can run in the meantime.
static int reading;
// Threads that wait for some time to pass at most. They go on by themselves.
static int sleeping;
static struct Timer *next_timer;
static int64_t unfinished;
static bool leaving;
// Functions that C keeps. As long as there are some, it can still call them, also if all threads of the program wait.
static int64_t kept;
// Threads that C has started are only counted while they are in such a function.
static _Thread_local bool is_own_thread;
static _Thread_local int visits;

#define FOREVER END_FOREVER

static int64_t now(void) { return end_sys_now(); }

static int64_t time_after(double seconds) {
    // Also if it is not a number.
    if (!(seconds > 0)) return now();
    return seconds > 1e9 ? FOREVER : now() + (int64_t)(seconds * 1e9);
}

// Whether something woke it up before `end`.
static bool wait_in(Waiters *waiters, Waiter *waiter, int64_t end) {
    end_sys_init_cond(&waiter->awake);
    waiter->woken = false;
    waiter->next = NULL;
    if (!waiters->first) waiters->last = &waiters->first;
    *waiters->last = waiter;
    waiters->last = &waiter->next;
    while (!waiter->woken && (end == FOREVER || now() < end)) end_sys_wait(&waiter->awake, &lock, end);
    if (!waiter->woken) {
        // Nobody takes it out of the list, or counts it as running.
        Waiter **at = &waiters->first;
        while (*at != waiter) at = &(*at)->next;
        *at = waiter->next;
        if (waiters->last == &waiter->next) waiters->last = at;
        running++;
    }
    pthread_cond_destroy(&waiter->awake);
    return waiter->woken;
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

static void own_this_thread(void) { is_own_thread = true; }

static void *worker(void *unused);

// Let another thread run tasks, if there are any and not too many threads run already.
static void provide(void) {
    if (!first_task || running - reading >= limit || wake_one(&idle)) return;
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

// If all others wait for the input or some time, nothing more is printed until then. So whoever reads the output
// should have it now.
static void show_output(void) {
    if ((reading || sleeping || next_timer) && running == reading && !first_task) fflush(stdout);
}

// Give up the turn of this thread until something wakes it up.
static void block(Waiters *waiters) {
    // The first thread is one of those that wait, or the program would have ended.
    if (--running == 0 && !first_task && !sleeping && !next_timer && !kept) {
        end_panic("all threads wait for each other, so none can go on");
    }
    provide();
    show_output();
    Waiter waiter;
    wait_in(waiters, &waiter, FOREVER);
}

// The same, but only until this time. Whether something woke it up.
static bool block_until(Waiters *waiters, int64_t end) {
    running--;
    sleeping++;
    provide();
    show_output();
    Waiter waiter;
    bool woken = wait_in(waiters, &waiter, end);
    sleeping--;
    return woken;
}

void end_sleepFor(double seconds) {
    int64_t end = time_after(seconds);
    // Nobody else knows of this list.
    Waiters waiters = {0};
    pthread_mutex_lock(&lock);
    block_until(&waiters, end);
    pthread_mutex_unlock(&lock);
}

void end_tryReadLine(MaybeString *result) {
    fflush(stdout);
    pthread_mutex_lock(&lock);
    reading++;
    provide();
    pthread_mutex_unlock(&lock);
    char *typed;
    size_t length;
    String *line;
    if (end_sys_typed_line(&typed, &length)) {
        line = typed ? (String *)from_bytes(typed, length) : NULL;
        free(typed);
    } else {
        line = read_text(stdin, false);
    }
    pthread_mutex_lock(&lock);
    reading--;
    pthread_mutex_unlock(&lock);
    *result = (MaybeString){line, line ? line : &no_text};
    if (!line) return;
    if (!is_utf8(line->bytes, line->length)) end_panic("the input is not valid UTF-8");
    if (line->bytes[line->length - 1] == '\n') line->length--;
    if (line->length && line->bytes[line->length - 1] == '\r') line->length--;
    line->bytes[line->length] = 0;
}

// Something outside of the program makes this thread wait. Others can go on in the meantime.
void end_start_waiting(void) {
    pthread_mutex_lock(&lock);
    reading++;
    provide();
    pthread_mutex_unlock(&lock);
}

void end_stop_waiting(void) {
    pthread_mutex_lock(&lock);
    reading--;
    pthread_mutex_unlock(&lock);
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

static void run_timer(Task *task);

// Called without the lock. The task is not in the queue any more.
static void run(Task *task) {
    if (task->timer) {
        run_timer(task);
        return;
    }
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
    own_this_thread();
    (void)unused;
    end_sys_watch_stack();
    pthread_mutex_lock(&lock);
    while (!leaving) {
        if (first_task && running - reading <= limit) {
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
    end_sys_unwatch_stack();
    return NULL;
}

int32_t end_threadCount(void) {
    static int known;
    int count = __atomic_load_n(&known, __ATOMIC_RELAXED);
    if (!count) {
        const char *wanted = getenv("END_THREADS");
        count = wanted ? atoi(wanted) : end_sys_processors();
        if (count < 1) count = 1;
        if (count > 1024) count = 1024;
        __atomic_store_n(&known, count, __ATOMIC_RELAXED);
    }
    return count;
}

static Task *new_task(void) {
    Task *task = calloc(1, sizeof(Task));
    if (!task) end_panic("out of memory");
    return task;
}

static void queue(Task *task) {
    unfinished++;
    task->previous = last_task;
    *(last_task ? &last_task->next : &first_task) = task;
    last_task = task;
    provide();
}

// Owns the function, which gives a `Vec` with one element.
void *end_start_task(Function *work, Release *release) {
    Task *task = new_task();
    // One owner is whoever runs it.
    task->handle = (Handle){2, TASK};
    task->work = work;
    task->release = release;
    if (!end_threads) end_threads = 1;
    pthread_mutex_lock(&lock);
    limit = end_threadCount();
    queue(task);
    pthread_mutex_unlock(&lock);
    return task;
}

// Timers
//
// They are in a list, the next one first. One thread waits until that is due, and puts a task for its function into
// the queue. The timer goes back into the list when that is done, so a function never runs twice at the same time.

typedef struct Timer {
    Handle handle;
    struct Timer *next;
    Function *work;
    // Of the next call, and between two of them. Zero if there is only one.
    int64_t due, period;
    bool is_waiting, is_stopped;
} Timer;

static pthread_t clock_thread;
static pthread_cond_t clock_changed;
static bool has_clock;

static void add_timer(Timer *timer) {
    Timer **at = &next_timer;
    while (*at && (*at)->due <= timer->due) at = &(*at)->next;
    timer->next = *at;
    *at = timer;
    timer->is_waiting = true;
    if (at == &next_timer) pthread_cond_signal(&clock_changed);
}

static void *run_clock(void *unused) {
    (void)unused;
    pthread_mutex_lock(&lock);
    while (!leaving) {
        Timer *timer = next_timer;
        if (!timer) {
            end_sys_wait(&clock_changed, &lock, FOREVER);
        } else if (timer->due > now()) {
            end_sys_wait(&clock_changed, &lock, timer->due);
        } else {
            next_timer = timer->next;
            timer->is_waiting = false;
            Task *task = new_task();
            task->timer = timer;
            queue(task);
        }
    }
    pthread_mutex_unlock(&lock);
    free(unowned);
    return NULL;
}

static void drop_timer(Timer *timer) {
    if (drop_owner(&timer->handle.count)) end_release_handle(timer);
}

static void run_timer(Task *task) {
    Timer *timer = task->timer;
    pthread_mutex_lock(&lock);
    bool is_stopped = timer->is_stopped;
    pthread_mutex_unlock(&lock);
    if (!is_stopped) ((void (*)(void *))timer->work->closure.code)(timer->work);
    pthread_mutex_lock(&lock);
    bool goes_on = timer->period && !timer->is_stopped;
    if (goes_on) {
        // From when it should have been, so that small delays do not add up. Calls that were missed are left out.
        int64_t late = now() - timer->due;
        timer->due += timer->period * (late / timer->period + 1);
        add_timer(timer);
    }
    if (--unfinished == 0) wake_all(&finish);
    pthread_mutex_unlock(&lock);
    free(task);
    if (!goes_on) drop_timer(timer);
}

// Owns the function, which has no result.
void *end_startTimer(double first, double period, Function *work) {
    Timer *timer = calloc(1, sizeof(Timer));
    if (!timer) end_panic("out of memory");
    // One owner is the list, or whoever runs it.
    timer->handle = (Handle){2, TIMER};
    timer->work = work;
    timer->due = time_after(first);
    timer->period = period > 0 ? time_after(period) - now() : 0;
    if (period > 0 && timer->period < 1000) timer->period = 1000;
    if (!end_threads) end_threads = 1;
    pthread_mutex_lock(&lock);
    limit = end_threadCount();
    if (!has_clock) {
        has_clock = true;
        end_sys_init_cond(&clock_changed);
        if (pthread_create(&clock_thread, NULL, run_clock, NULL)) end_panic("cannot start another thread");
    }
    add_timer(timer);
    pthread_mutex_unlock(&lock);
    return timer;
}

// It does not start again. If it runs at the moment, that goes on.
void end_stopTimer(Timer *timer) {
    pthread_mutex_lock(&lock);
    timer->is_stopped = true;
    bool was_waiting = timer->is_waiting;
    if (was_waiting) {
        Timer **at = &next_timer;
        while (*at != timer) at = &(*at)->next;
        *at = timer->next;
        timer->is_waiting = false;
    }
    pthread_mutex_unlock(&lock);
    if (was_waiting) drop_timer(timer);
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

// What a task has captured that changes some elements of a `Vec`.
typedef struct {
    char *elements;
    int64_t count, size;
    const Function *change;
} Part;

static void change_part(const Part *part) {
    void (*code)(void *, const void *) = (void (*)(void *, const void *))part->change->closure.code;
    for (int64_t i = 0; i < part->count; i++) code(part->elements + i * part->size, part->change);
}

static Vec *run_part(void *function) {
    change_part((const Part *)((Function *)function)->closure.captures);
    return &no_elements;
}

// Calls a function for the address of each element, on several threads. The `Vec` has a single owner, who waits until this is done. So
// nobody else can get to any element.
void end_change_parts(Vec *vec, int64_t size, int32_t first, int32_t count, int32_t most, const Function *change) {
    char *elements = (char *)vec->elements + first * size;
    int64_t parts = ((int64_t)count + most - 1) / most;
    if (parts <= 1) {
        change_part(&(Part){elements, count, size, change});
        return;
    }
    Task **tasks = malloc(parts * sizeof *tasks);
    if (!tasks) end_panic("out of memory");
    for (int64_t i = 0; i < parts; i++) {
        Function *work = malloc(sizeof(Function) + sizeof(Part));
        if (!work) end_panic("out of memory");
        work->count = 1;
        work->closure.code = (void *)run_part;
        work->closure.release = NULL;
        int64_t start = i * most, left = count - start;
        *(Part *)work->closure.captures = (Part){elements + start * size, left < most ? left : most, size, change};
        tasks[i] = end_start_task(work, NULL);
    }
    for (int64_t i = 0; i < parts; i++) {
        end_taskResult(tasks[i]);
        if (drop_owner(&tasks[i]->handle.count)) end_release_handle(tasks[i]);
    }
    free(tasks);
}

// The program for tests runs one of them, whose number is its argument.
int32_t end_test_number(void) {
    int count;
    char **values = end_sys_arguments(&count);
    has_no_arguments = true;
    return count > 1 ? atoi(values[1]) : -1;
}

int32_t end_test_done(int32_t code) {
    if (code || !wanted_message) return code;
    fprintf(stderr, "this should have stopped the program with: %.*s\n", (int)wanted_message->length, wanted_message->bytes);
    return 1;
}

// After `main`: wait for all tasks, and end the threads.
void end_finish(void) {
    if (!end_threads) return;
    pthread_mutex_lock(&lock);
    while (unfinished) block(&finish);
    leaving = true;
    wake_all(&idle);
    if (has_clock) pthread_cond_signal(&clock_changed);
    pthread_mutex_unlock(&lock);
    for (size_t i = 0; i < worker_count; i++) pthread_join(workers[i], NULL);
    free(workers);
    if (has_clock) pthread_join(clock_thread, NULL);
    // Timers do not keep a program from ending.
    while (next_timer) end_stopTimer(next_timer);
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
    // How many `Weak` point here. The memory stays for them, but not what is in it.
    int64_t weak;
    Release *release;
    Waiters receiving, sending;
} Channel;

// With the lock.
static bool is_unused(const Channel *channel) { return !channel->has_sender && !channel->has_receiver && !channel->weak; }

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

// Has no elements either. Only for its address.
static Vec timed_out;

bool end_hasTimedOut(const Vec *value) { return value == &timed_out; }

static Vec *get_until(Handle *receiver, int64_t end) {
    Channel *channel = (Channel *)receiver;
    pthread_mutex_lock(&lock);
    while (!channel->first && channel->has_sender) {
        if (end == FOREVER) {
            block(&channel->receiving);
        } else if (!block_until(&channel->receiving, end) && !channel->first && channel->has_sender) {
            pthread_mutex_unlock(&lock);
            return &timed_out;
        }
    }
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

// Without an element if there is nothing left, and nobody who could send more.
Vec *end_channelGet(Handle *receiver) { return get_until(receiver, FOREVER); }

// Gives `timed_out` if nothing comes in this time.
Vec *end_channelGetWithin(Handle *receiver, double seconds) { return get_until(receiver, time_after(seconds)); }

// For what must never be mixed up in the whole program. There are enough for centuries.
int64_t end_uniqueNumber(void) {
    static int64_t last;
    return __atomic_add_fetch(&last, 1, __ATOMIC_RELAXED);
}

// Knows a `Mutex`, which is a channel, but does not own it.
typedef struct {
    Handle handle;
    Channel *channel;
} Weak;

// The fields of a `Mutex` in End, in the order of their names.
typedef struct {
    Handle *back, *value;
} Mutex;

void *end_weakOf(const Mutex *mutex) {
    Weak *weak = malloc(sizeof(Weak));
    if (!weak) end_panic("out of memory");
    *weak = (Weak){{1, WEAK}, (Channel *)mutex->value};
    pthread_mutex_lock(&lock);
    weak->channel->weak++;
    pthread_mutex_unlock(&lock);
    return weak;
}

// Another owner, but only if there is one. Without any, somebody is releasing it or has done so, and it must not come back.
static bool try_add_owner(int64_t *count) {
    int64_t now = __atomic_load_n(count, __ATOMIC_RELAXED);
    while (now) {
        if (__atomic_compare_exchange_n(count, &now, now + 1, true, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return true;
    }
    return false;
}

// A `Vec` with the `Mutex`, or an empty one. A `Mutex` has both ends of its channel, and another thread can be in the middle of releasing them.
Vec *end_strongOf(const Weak *weak) {
    Channel *channel = weak->channel;
    if (!try_add_owner(&channel->sender.count)) return &no_elements;
    if (!try_add_owner(&channel->receiver.count)) {
        if (drop_owner(&channel->sender.count)) end_release_handle(&channel->sender);
        return &no_elements;
    }
    Vec *found = end_vec_new(1, sizeof(Mutex));
    *(Mutex *)found->elements = (Mutex){&channel->sender, &channel->receiver};
    return found;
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

// Something that a C file of the program made. See `foreign.h`.
typedef struct Foreign {
    Handle handle;
    void *pointer;
    void (*release)(void *pointer);
    // What it is a part of, and which has the lock then.
    struct Foreign *whole;
    // The thread that is in a C function with it, and how often, since that can call a function of the program, which calls C again.
    const char *user;
    int uses;
    Waiters waiters;
    // The thread that made it, if it only works there.
    int64_t home;
    struct Foreign *next_unreleased;
} Foreign;

// Those that lost their last owner on another thread than their own, which releases them later.
static Foreign *unreleased;

// Its address is different for each thread.
static _Thread_local char this_thread;

static void out_of_c(const char *problem, const char *function) {
    char text[1024];
    snprintf(text, sizeof text, "%s, which is written in C, %s", function, problem);
    stop_with(text);
}

// Nobody should go on with something that is missing.
void *end_from_c(void *value, const char *function) {
    if (!value) out_of_c("gave nothing where there has to be something", function);
    return value;
}

typedef struct {
    const char *bytes;
    int64_t length;
} TextView;

// C gets a text with a zero at the end. That of a part is only there until the call is done.
const String *end_text_for_c(const String *text) { return text->bytes[text->length] ? from_bytes(text->bytes, text->length) : text; }
void end_text_after_c(const String *text, const String *used) {
    if (used != text) free((String *)used);
}

const char *end_c_text(const TextView *text) {
    if (memchr(text->bytes, 0, text->length)) stop_with("a text with `\\0` in it cannot be passed on to C, which would only see the start of it");
    return text->bytes;
}

const String *end_make_text(const char *bytes, int64_t length) {
    if (!bytes) return NULL;
    if (length < 0) length = strlen(bytes);
    size_t wrong;
    if (valid_utf8(bytes, length, &wrong) != (size_t)length) stop_with("a text that comes from C is not valid UTF-8");
    return from_bytes(bytes, length);
}

const String *end_make_text_lossy(const char *bytes, int64_t length) {
    if (!bytes) return NULL;
    if (length < 0) length = strlen(bytes);
    return lossy(bytes, length);
}

void *end_make_list(const void *items, int64_t count, int64_t size) {
    if (count < 0 || count > INT32_MAX) stop_with("a list that comes from C has too many elements");
    if (!items && count) return NULL;
    Vec *vec = end_vec_new(count, size);
    if (count) memcpy(vec->elements, items, count * size);
    return vec;
}

void *end_pointer(const void *handle) { return ((const Foreign *)handle)->pointer; }

void *end_make_handle_in(Foreign *whole, void *pointer, void (*release)(void *)) {
    if (!pointer) return NULL;
    Foreign *foreign = malloc(sizeof(Foreign));
    if (!foreign) end_panic("out of memory");
    *foreign = (Foreign){{1, FOREIGN}, pointer, release, whole};
    if (whole) add_owner(&whole->handle.count);
    return foreign;
}

void *end_make_handle(void *pointer, void (*release)(void *)) { return end_make_handle_in(NULL, pointer, release); }

_Noreturn void end_stop_with(const char *message) { stop_with(message); }

static Foreign *with_lock(Foreign *foreign) {
    while (foreign->whole) foreign = foreign->whole;
    return foreign;
}

static int64_t thread_number(void) {
    static int64_t last;
    static _Thread_local int64_t number;
    if (!number) number = __atomic_add_fetch(&last, 1, __ATOMIC_RELAXED);
    return number;
}

void *end_make_handle_here(void *pointer, void (*release)(void *)) {
    Foreign *foreign = end_make_handle(pointer, release);
    if (foreign) foreign->home = thread_number();
    return foreign;
}

static void release_foreign(Foreign *foreign);

static void release_what_waits(void) {
    for (;;) {
        if (!__atomic_load_n(&unreleased, __ATOMIC_RELAXED)) return;
        pthread_mutex_lock(&lock);
        Foreign **at = &unreleased;
        while (*at && with_lock(*at)->home != thread_number()) at = &(*at)->next_unreleased;
        Foreign *found = *at;
        if (found) __atomic_store_n(at, found->next_unreleased, __ATOMIC_RELAXED);
        pthread_mutex_unlock(&lock);
        if (!found) return;
        release_foreign(found);
    }
}

// Functions that C keeps

void end_keep(Function *function) {
    // From now on, any thread can call it.
    if (!end_threads) end_threads = 1;
    if (owners(&function->count)) add_owner(&function->count);
    pthread_mutex_lock(&lock);
    kept++;
    pthread_mutex_unlock(&lock);
}

// Around each call of a function that C can keep.
void end_enter(void) {
    if (!is_own_thread && visits++ == 0) {
        pthread_mutex_lock(&lock);
        running++;
        pthread_mutex_unlock(&lock);
    }
    release_what_waits();
}

void end_leave(void) {
    if (is_own_thread || --visits) return;
    pthread_mutex_lock(&lock);
    running--;
    provide();
    show_output();
    pthread_mutex_unlock(&lock);
    // This thread may never come back.
    free(unowned);
    unowned = NULL;
    unowned_capacity = 0;
}

// Releasing it can also call functions of the program.
void end_drop(void *function) {
    end_enter();
    release_function(function);
    pthread_mutex_lock(&lock);
    kept--;
    pthread_mutex_unlock(&lock);
    end_leave();
}

// Take the locks of these, always in the same order, so that two threads never wait for each other. Some can be NULL. This is also counted
// while there is only one thread, since a function that C calls can start others.
void end_lock_handles(Foreign **handles, int32_t count) {
    release_what_waits();
    for (int32_t i = 0; i < count; i++) {
        int64_t home = handles[i] ? with_lock(handles[i])->home : 0;
        if (home && home != thread_number()) {
            stop_with("this can only be used on the thread that made it, which most programs with windows call `main` on");
        }
    }
    bool has_threads = end_threads;
    if (has_threads) pthread_mutex_lock(&lock);
    Foreign *before = NULL;
    for (int32_t i = 0; i < count; i++) {
        Foreign *next = NULL;
        for (int32_t j = 0; j < count; j++) {
            Foreign *other = handles[j] ? with_lock(handles[j]) : NULL;
            if (other && (uintptr_t)other > (uintptr_t)before && (!next || other < next)) next = other;
        }
        if (!next) break;
        while (next->uses && next->user != &this_thread) block(&next->waiters);
        next->user = &this_thread;
        next->uses++;
        before = next;
    }
    if (has_threads) pthread_mutex_unlock(&lock);
}

void end_unlock_handles(Foreign **handles, int32_t count) {
    bool has_threads = end_threads;
    if (has_threads) pthread_mutex_lock(&lock);
    for (int32_t i = 0; i < count; i++) {
        Foreign *foreign = handles[i] ? with_lock(handles[i]) : NULL;
        bool is_first = foreign;
        for (int32_t j = 0; j < i; j++) is_first = is_first && !(handles[j] && with_lock(handles[j]) == foreign);
        if (is_first && --foreign->uses == 0) wake_one(&foreign->waiters);
    }
    if (has_threads) pthread_mutex_unlock(&lock);
}

static void release_foreign(Foreign *foreign) {
    while (foreign) {
        Foreign *whole = foreign->whole;
        int64_t home = with_lock(foreign)->home;
        if (home && home != thread_number()) {
            pthread_mutex_lock(&lock);
            foreign->next_unreleased = unreleased;
            __atomic_store_n(&unreleased, foreign, __ATOMIC_RELAXED);
            pthread_mutex_unlock(&lock);
            return;
        }
        end_lock_handles(&foreign, 1);
        if (foreign->release) foreign->release(foreign->pointer);
        end_unlock_handles(&foreign, 1);
        free(foreign);
        foreign = whole && drop_owner(&whole->handle.count) ? whole : NULL;
    }
}

// Nobody has this any more.
void end_release_handle(void *pointer) {
    Handle *handle = pointer;
    if (handle->kind == FOREIGN) {
        release_foreign(pointer);
        return;
    }
    if (handle->kind == CLEANUP) {
        Function *work = ((Cleanup *)pointer)->work;
        free(pointer);
        ((void (*)(void *))work->closure.code)(work);
        release_function(work);
        return;
    }
    if (handle->kind == TIMER) {
        release_function(((Timer *)pointer)->work);
        free(pointer);
        return;
    }
    if (handle->kind == WEAK) {
        Channel *channel = ((Weak *)pointer)->channel;
        free(pointer);
        pthread_mutex_lock(&lock);
        channel->weak--;
        bool is_last = is_unused(channel);
        pthread_mutex_unlock(&lock);
        if (is_last) free(channel);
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
    bool is_last = is_unused(channel);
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
// They are computed when first used, by one thread, and others that need the same one wait. Another one can be computed in the meantime, since
// a task that this one waits for can need it. No constant depends on itself, so they never wait for each other. This also counts while there
// is only one thread, because a constant can start the others.

enum { NOT_COMPUTED, COMPUTED, IS_COMPUTED_NOW };

static Waiters constants;

// Whether this thread has to compute it.
bool end_enter_constant(char *state) {
    pthread_mutex_lock(&lock);
    while (__atomic_load_n(state, __ATOMIC_RELAXED) == IS_COMPUTED_NOW) block(&constants);
    bool is_first = __atomic_load_n(state, __ATOMIC_RELAXED) == NOT_COMPUTED;
    if (is_first) __atomic_store_n(state, IS_COMPUTED_NOW, __ATOMIC_RELAXED);
    pthread_mutex_unlock(&lock);
    return is_first;
}

void end_leave_constant(char *state) {
    pthread_mutex_lock(&lock);
    // Programs look at it without the lock, and then have to see the value.
    __atomic_store_n(state, COMPUTED, __ATOMIC_RELEASE);
    wake_all(&constants);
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
    bool is_not_text;
    char *name;
    // Read so far.
    int64_t lines;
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
    entry->is_not_text = false;
    entry->lines = 0;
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

static void note_problem(OpenFile *entry, const char *problem) {
    if (!entry->problem) entry->problem = strdup(problem);
}

// Without its line break. `OTHER` at the end, or if it cannot be read, which is noted.
void end_fileLine(Outcome *result, int64_t id) {
    OpenFile *entry = find_file(id);
    *result = (Outcome){entry ? OTHER : CLOSED, &no_text};
    if (!entry) return;
    errno = 0;
    String *line = entry->problem ? NULL : read_text(entry->file, false);
    if (ferror(entry->file)) note_problem(entry, strerror(errno));
    if (line) entry->lines++;
    if (line && !is_utf8(line->bytes, line->length)) {
        char message[64];
        describe_bad_line(message, sizeof message, "", 0, entry->lines);
        note_problem(entry, message);
        entry->is_not_text = true;
    }
    if (line && entry->problem) {
        free(line);
    } else if (line) {
        if (line->bytes[line->length - 1] == '\n') line->length--;
        if (line->length && line->bytes[line->length - 1] == '\r') line->length--;
        line->bytes[line->length] = 0;
        *result = (Outcome){FINE, line};
    }
    pthread_mutex_unlock(&entry->lock);
}

// Up to so many bytes, and none at the end. Problems are the same as for lines.
void end_fileBytes(MaybeBytes *result, int64_t id, int32_t count) {
    OpenFile *entry = find_file(id);
    *result = (MaybeBytes){entry ? OTHER : CLOSED, &no_elements, &no_text};
    if (!entry) return;
    errno = 0;
    if (!entry->problem) {
        Vec *bytes = vec_with(count, 1);
        bytes->length = fread(bytes->elements, 1, count, entry->file);
        if (ferror(entry->file)) note_problem(entry, strerror(errno));
        *result = (MaybeBytes){FINE, bytes, &no_text};
    }
    pthread_mutex_unlock(&entry->lock);
}

static bool write_to_file(int64_t id, const void *bytes, size_t count) {
    OpenFile *entry = find_file(id);
    if (!entry) return false;
    errno = 0;
    if (fwrite(bytes, 1, count, entry->file) != count) note_problem(entry, strerror(errno ? errno : EIO));
    pthread_mutex_unlock(&entry->lock);
    return true;
}

// Not if it was closed. Other problems are noted.
bool end_fileWrite(int64_t id, const String *text) { return write_to_file(id, text->bytes, text->length); }
bool end_fileWriteBytes(int64_t id, const Vec *bytes) { return write_to_file(id, bytes->elements, bytes->length); }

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
    OpenFile *entry = find_file(id);
    if (!entry) {
        *result = (Outcome){CLOSED, &no_text};
        return;
    }
    char *problem = close_entry(entry);
    Problem kind = entry->is_not_text ? NOT_TEXT : OTHER;
    free(entry->name);
    pthread_mutex_unlock(&entry->lock);
    *result = problem ? failure(kind, problem) : (Outcome){FINE, &no_text};
    free(problem);
}

// Something went wrong with a file, and nobody asked.
static bool has_lost_problem;

// When nobody has the file any more. Nobody can ask what went wrong either, so it is printed.
void end_fileRelease(int64_t id) {
    OpenFile *entry = find_file(id);
    if (!entry) return;
    char *problem = close_entry(entry);
    if (problem) {
        fflush(stdout);
        fprintf(stderr, "%s: %s\n", entry->name, problem);
        __atomic_store_n(&has_lost_problem, true, __ATOMIC_RELAXED);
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
    bool ok = name && end_sys_remove_file(name);
    *result = ok ? (Outcome){FINE, &no_text} : system_failure(name ? errno : EINVAL);
    free(name);
}

void end_tryRemoveDirectory(Outcome *result, const String *path) {
    char *name = c_string(path);
    bool ok = name && end_sys_remove_directory(name);
    *result = ok ? (Outcome){FINE, &no_text} : system_failure(name ? errno : EINVAL);
    free(name);
}

// Directories

typedef struct {
    int32_t problem;
    const Vec *names;
    const String *reason;
} MaybeNames;

// In no particular order.
void end_tryListDirectory(MaybeNames *result, const String *path) {
    char *name = c_string(path);
    end_sys_Listing *listing = name ? end_sys_list(name) : NULL;
    int error = name ? errno : EINVAL;
    free(name);
    Vec *names = &no_elements;
    bool is_text = true;
    if (listing) {
        const char *found;
        while ((found = end_sys_next(listing))) {
            is_text &= is_utf8(found, strlen(found));
            push_string(&names, from_bytes(found, strlen(found)));
        }
        error = errno;
    }
    Outcome outcome = {FINE, &no_text};
    if (error) outcome = system_failure(error);
    else if (!is_text) outcome = failure(OTHER, "it has a file whose name is not valid UTF-8");
    *result = (MaybeNames){outcome.problem, names, outcome.text};
}

// Also makes the directories around it. It is fine if there is one already.
void end_tryMakeDirectory(Outcome *result, const String *path) {
    char *name = c_string(path);
    int error = name ? 0 : EINVAL;
    for (char *at = name ? name + end_sys_root(name) : NULL; name && !error; at++) {
        if (*at && (*at != '/' || at == name)) continue;
        char next = *at;
        *at = 0;
        if (!end_sys_make_directory(name)) {
            error = errno;
            int kind = end_sys_kind(name);
            // Some systems have other reasons for one that exists.
            if (kind) error = kind == 2 ? 0 : error == EEXIST && next ? ENOTDIR : EEXIST;
        }
        *at = next;
        if (!next) break;
    }
    free(name);
    *result = error ? system_failure(error) : (Outcome){FINE, &no_text};
}

// The exit code of a program that ended with this one. Everything was released before.
int32_t end_code(int32_t code) { return code ? code : __atomic_load_n(&has_lost_problem, __ATOMIC_RELAXED); }

// See `end_sys_kind`.
int32_t end_pathKind(const String *path) {
    char *name = c_string(path);
    int kind = name ? end_sys_kind(name) : 0;
    free(name);
    return kind;
}

bool end_isWindows(void) {
#ifdef _WIN32
    return true;
#else
    return false;
#endif
}

int64_t end_clock(void) { return now(); }

// Dates

typedef struct {
    int64_t seconds;
    int32_t nanoseconds;
} SystemTime;

void end_systemTime(SystemTime *result) {
    end_sys_time(&result->seconds, &result->nanoseconds);
}

int32_t end_localOffset(int64_t seconds) { return end_sys_offset(seconds); }

// Mathematics

double end_mathTan(double x) { return tan(x); }
double end_mathAsin(double x) { return asin(x); }
double end_mathAcos(double x) { return acos(x); }
double end_mathAtan(double x) { return atan(x); }
double end_mathAtan2(double y, double x) { return atan2(y, x); }
double end_mathHypot(double x, double y) { return hypot(x, y); }
double end_mathLog2(double x) { return log2(x); }
double end_mathLog10(double x) { return log10(x); }
double end_mathCbrt(double x) { return cbrt(x); }
double end_mathRound(double x) { return round(x); }

// Random numbers

static uint64_t rotated(uint64_t x, int by) { return x << by | x >> (64 - by); }

typedef struct {
    uint64_t value, a, b, c, d;
} RandomStep;

// xoshiro256** by David Blackman and Sebastiano Vigna, https://prng.di.unimi.it. The state is never all zero, since `mixed`
// gives four different numbers.
void end_randomStep(RandomStep *result, uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    result->value = rotated(b * 5, 7) * 9;
    uint64_t shifted = b << 17;
    c ^= a;
    d ^= b;
    b ^= c;
    a ^= d;
    c ^= shifted;
    d = rotated(d, 45);
    result->a = a, result->b = b, result->c = c, result->d = d;
}

// SplitMix64, which gives different numbers for different ones.
uint64_t end_mixed(uint64_t value) {
    value += 0x9e3779b97f4a7c15u;
    value = (value ^ value >> 30) * 0xbf58476d1ce4e5b9u;
    value = (value ^ value >> 27) * 0x94d049bb133111ebu;
    return value ^ value >> 31;
}

uint64_t end_systemRandom(void) {
    uint64_t value;
    end_sys_random(&value, sizeof value);
    return value;
}

const String *end_randomText(int32_t count) {
    unsigned char *bytes = malloc(count);
    char *digits = malloc(2 * (size_t)count + 1);
    if (!bytes || !digits) end_panic("out of memory");
    end_sys_random(bytes, count);
    for (int32_t i = 0; i < count; i++) sprintf(digits + 2 * i, "%02x", bytes[i]);
    const String *text = from_bytes(digits, 2 * (size_t)count);
    free(bytes);
    free(digits);
    return text;
}

// Other programs

typedef struct {
    // 0 if it ran, 1 if it could not be started, and 2 if it took too long.
    int32_t problem;
    int32_t code;
    const Vec *output;
    const Vec *errors;
    const String *reason;
} Ended;

// The strings of the program, and NULL at the end. NULL if one has a zero in it.
static char **c_strings(const Vec *strings) {
    char **copies = calloc(strings->length + 1, sizeof *copies);
    if (!copies) end_panic("out of memory");
    for (int64_t i = 0; i < strings->length; i++) {
        copies[i] = c_string(((const String **)strings->elements)[i]);
        if (copies[i]) continue;
        while (i--) free(copies[i]);
        free(copies);
        return NULL;
    }
    return copies;
}

static void free_strings(char **strings) {
    for (char **string = strings; string && *string; string++) free(*string);
    free(strings);
}

static const Vec *collected(char *bytes, size_t length) {
    if (length > INT32_MAX) end_panic("a program wrote more than 2147483647 bytes");
    Vec *vec = end_vec_new(length, 1);
    if (length) memcpy(vec->elements, bytes, length);
    free(bytes);
    return vec;
}

void end_runProcess(Ended *result, const Vec *words, const String *directory, const Vec *variables, bool has_input,
                    const String *input, bool keeps_output, double limit) {
    *result = (Ended){1, 0, &no_elements, &no_elements, &no_text};
    char **arguments = c_strings(words), **changes = c_strings(variables), *place = c_string(directory);
    if (arguments && changes && place) {
        // What was printed before comes first.
        fflush(stdout);
        int64_t end = limit < 0 ? FOREVER : time_after(limit);
        end_sys_Ended ended = {0};
        int error = end_sys_run(arguments, changes, place, has_input ? input->bytes : NULL, input->length, keeps_output, end, &ended);
        if (error == ENOENT && *place && !end_sys_kind(place)) ended.reason = "its directory does not exist";
        if (error) {
            result->reason = ended.reason ? failure(OTHER, ended.reason).text : system_failure(error).text;
        } else {
            result->problem = ended.is_done ? 0 : 2;
            result->code = ended.code;
            result->output = collected(ended.bytes[0], ended.lengths[0]);
            result->errors = collected(ended.bytes[1], ended.lengths[1]);
        }
    } else {
        result->reason = failure(OTHER, "an argument has a zero byte in it").text;
    }
    free_strings(arguments);
    free_strings(changes);
    free(place);
}

void end_findVariable(MaybeString *result, const String *name) {
    char *copy = c_string(name);
    char *value = copy ? end_sys_variable(copy) : NULL;
    free(copy);
    *result = (MaybeString){false, &no_text};
    if (!value) return;
    if (!is_utf8(value, strlen(value))) end_panic("a variable of the environment is not valid UTF-8");
    *result = (MaybeString){true, from_bytes(value, strlen(value))};
    free(value);
}

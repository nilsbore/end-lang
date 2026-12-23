// What compiled programs need besides their own code.

#include <errno.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Everything on the heap starts with the number of its owners. Constants are not on the heap, and
// have a count of zero that never changes.

// Values of type `String` point to one of these. Strings are never changed.
typedef struct {
    int64_t count;
    int64_t length;
    char bytes[];
} String;

_Noreturn void end_panic(const char *message) {
    fflush(stdout);
    fprintf(stderr, "%s\n", message);
    exit(101);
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

static Unowned *unowned;
static size_t unowned_length, unowned_capacity;

void end_free_box(Box *box, void (*release)(void *contents)) {
    static int busy;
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
    fwrite(line->bytes, 1, line->length, stdout);
    putchar('\n');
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
    exit(101);
}

_Noreturn void end_bad_index(const char *position, int64_t index, int64_t length) {
    fflush(stdout);
    // What `Map.positionOf` gives.
    if (index == INT32_MIN) {
        fprintf(stderr, "%s: there is no such key in this Map with %lld entries\n", position, (long long)length);
        exit(101);
    }
    fprintf(stderr, "%s: index %lld is outside of a Vec with %lld elements\n", position,
            (long long)index, (long long)length);
    exit(101);
}

_Noreturn void end_exit(int32_t code) { exit(code); }

// Vec

typedef struct {
    int64_t count;
    int64_t length;
    int64_t capacity;
    char elements[];
} Vec;

// Adds an owner to everything in an element. NULL if there is nothing to do.
typedef void Retain(void *element);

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
static Vec *move_vec(Vec **variable, size_t size, Retain *retain, int64_t capacity) {
    Vec *old = *variable;
    if (old->count == 1) {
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
    // The others keep it, so it is not the last one.
    if (old->count) old->count--;
    return *variable = vec;
}

void end_vec_own(Vec **variable, int64_t size, Retain *retain) {
    if ((*variable)->count != 1) move_vec(variable, size, retain, (*variable)->length);
}

// Where to put the new element.
void *end_vec_push(Vec **variable, int64_t size, Retain *retain) {
    Vec *vec = *variable;
    if (vec->length == INT32_MAX) end_panic("a Vec cannot have more than 2147483647 elements");
    if (vec->count != 1 || vec->length == vec->capacity) {
        int64_t capacity = vec->length < vec->capacity ? vec->capacity : vec->length * 2;
        vec = move_vec(variable, size, retain, capacity < 4 ? 4 : capacity);
    }
    return vec->elements + vec->length++ * size;
}

// The element, which the caller moves out. There must be one.
void *end_vec_take_last(Vec **variable, int64_t size, Retain *retain) {
    end_vec_own(variable, size, retain);
    Vec *vec = *variable;
    if (vec->length == 0) end_panic("there is no last element in an empty Vec");
    return vec->elements + --vec->length * size;
}

void end_vec_swap(Vec **variable, int64_t size, Retain *retain, int32_t i, int32_t j) {
    int64_t length = (*variable)->length;
    if (i < 0 || i >= length) end_bad_index("swap", i, length);
    if (j < 0 || j >= length) end_bad_index("swap", j, length);
    if (i == j) return;
    end_vec_own(variable, size, retain);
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
    *(const String **)end_vec_push(vec, sizeof string, NULL) = string;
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
static String *read_text(FILE *file, bool whole) {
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

void end_tryReadLine(MaybeString *result) {
    fflush(stdout);
    String *line = read_text(stdin, false);
    *result = (MaybeString){line, line ? line : &no_text};
    if (!line) return;
    if (!is_utf8((unsigned char *)line->bytes, line->length)) end_panic("the input is not valid UTF-8");
    if (line->bytes[line->length - 1] == '\n') line->length--;
    if (line->length && line->bytes[line->length - 1] == '\r') line->length--;
}

static MaybeString failure(const char *reason) {
    return (MaybeString){false, from_bytes(reason, strlen(reason))};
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

void end_tryReadFile(MaybeString *result, const String *path) {
    FILE *file = open_file(path, "rb");
    if (!file) {
        *result = failure(strerror(errno));
        return;
    }
    String *text = read_text(file, true);
    if (ferror(file)) {
        *result = failure(strerror(errno));
        free(text);
    } else if (!is_utf8((unsigned char *)text->bytes, text->length)) {
        *result = failure("the file is not valid UTF-8");
        free(text);
    } else {
        *result = (MaybeString){true, text};
    }
    fclose(file);
}

// The text is the reason if it failed, and empty otherwise.
void end_tryWriteFile(MaybeString *result, const String *path, const String *text) {
    FILE *file = open_file(path, "wb");
    if (!file) {
        *result = failure(strerror(errno));
        return;
    }
    bool ok = fwrite(text->bytes, 1, text->length, file) == (size_t)text->length;
    int error = errno;
    if (fclose(file)) ok = false, error = errno;
    *result = ok ? (MaybeString){true, &no_text} : failure(strerror(error));
}

void end_printErrorLine(const String *line) {
    fflush(stdout);
    fwrite(line->bytes, 1, line->length, stderr);
    fputc('\n', stderr);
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

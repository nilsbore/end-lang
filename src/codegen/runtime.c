// What compiled programs need besides their own code.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// Values of type `String` point to one of these. Strings are never changed. Constants have a
// count of zero. Counting is not implemented yet, so strings are never freed.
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

void end_print_line(const String *line) {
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

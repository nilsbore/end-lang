#include "main.end.h"
#include <ctype.h>
#include <stdlib.h>
#include <string.h>

int64_t main_add(int32_t a, int64_t b) { return a + b; }

int32_t main_small(int8_t a, uint8_t b, int16_t c_, uint16_t d, bool up, uint32_t letter) {
    return a + b + c_ + d + up + (int32_t)letter;
}

double main_half(double x, float y) { return x / 2 + y; }
bool main_isEven(int32_t n) { return n % 2 == 0; }
int8_t main_negative(int8_t n) { return -n; }

end_new_text *main_shout(const end_text *text) {
    char *copy = malloc(text->length + 2);
    for (int64_t i = 0; i < text->length; i++) copy[i] = text->bytes[i] < 0 ? text->bytes[i] : toupper(text->bytes[i]);
    copy[text->length] = '!';
    copy[text->length + 1] = 0;
    end_new_text *result = end_make_text(copy, -1);
    free(copy);
    return result;
}

int64_t main_count(const end_text *text, uint8_t byte) {
    int64_t found = 0;
    for (int64_t i = 0; i < text->length; i++) found += (uint8_t)text->bytes[i] == byte;
    return found;
}

int64_t main_sum(const end_i32s *numbers) {
    int64_t sum = 0;
    for (int64_t i = 0; i < numbers->count; i++) sum += numbers->items[i];
    return sum;
}

end_new_f64s *main_doubled(const end_f64s *numbers) {
    double *items = malloc((numbers->count + 1) * sizeof(double));
    for (int64_t i = 0; i < numbers->count; i++) items[i] = numbers->items[i] * 2;
    end_new_f64s *result = end_make_f64s(items, numbers->count);
    free(items);
    return result;
}

void main_divide(int32_t a, int32_t b, main_divide_result *result) {
    result->quotient = a / b;
    result->rest = a % b;
    result->exact = a % b == 0;
    result->long_ = end_make_text("in C, this is a word", -1);
}

void main_nothing(void) {}

int64_t main_untilZero(const end_text *text) { return strlen(end_c_text(text)); }

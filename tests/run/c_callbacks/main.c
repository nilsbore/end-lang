#include "main.end.h"
#include <stdlib.h>
#include <string.h>

main_Box *main_make(int32_t n) {
    int32_t *box = malloc(sizeof *box);
    *box = n;
    return end_make_handle(box, free);
}

int32_t main_value(main_Box *box) { return *(int32_t *)end_pointer(box); }

void main_add(main_Box *box, int32_t n) { *(int32_t *)end_pointer(box) += n; }

// How often it was called, until it says that this is enough
int32_t main_each(int32_t count, struct main_each_f *f) {
    int32_t i = 0;
    while (i < count && main_each_f(f, i)) i++;
    return i;
}

void main_words(const end_text *text, struct main_words_f *f) {
    const char *start = end_c_text(text), *at = start;
    while (*at) {
        size_t length = strcspn(at, " ");
        main_words_f(f, end_make_text(at, length), at - start);
        at += length + strspn(at + length, " ");
    }
}

int32_t main_every(int8_t a, bool b, struct main_every_f *f) { return main_every_f(f, a - 1, !b, 0x1f600, 0.5, 65535) + 1; }

void main_bytes(struct main_bytes_f *f) {
    main_bytes_f(f, end_make_u8s((const uint8_t *)"\0\xff", 2));
    main_bytes_f(f, end_make_u8s(NULL, 0));
}

// `qsort` has no place for the function, so this remembers it for the thread.
static _Thread_local struct main_sorted_before *order;

static int compare(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return main_sorted_before(order, x, y) ? -1 : main_sorted_before(order, y, x);
}

end_new_i32s *main_sorted(const end_i32s *numbers, struct main_sorted_before *before) {
    int32_t *copy = malloc(numbers->count * sizeof *copy);
    memcpy(copy, numbers->items, numbers->count * sizeof *copy);
    struct main_sorted_before *outer = order;
    order = before;
    qsort(copy, numbers->count, sizeof *copy, compare);
    order = outer;
    end_new_i32s *result = end_make_i32s(copy, numbers->count);
    free(copy);
    return result;
}

int32_t main_with(main_Box *box, struct main_with_f *f) { return main_with_f(f, box, NULL) + main_with_f(f, box, box); }

void main_two(struct main_two_f *f, struct main_two_g *g) { main_two_g(g, main_two_f(f)); }

void main_unused(struct main_unused_f *f) { main_unused_f(f); }

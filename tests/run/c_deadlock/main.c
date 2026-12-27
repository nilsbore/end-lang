#include "main.end.h"
static void nothing(void *p) {}
main_Box *main_make(void) { return end_make_handle((void *)1, nothing); }
int32_t main_with(main_Box *box, struct main_with_f *f) { return main_with_f(f); }
int32_t main_value(main_Box *box) { return 5; }

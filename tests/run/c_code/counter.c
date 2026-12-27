#include "counter.end.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int32_t count;
    int32_t parts;
    char name[16];
} Counter;

typedef struct {
    Counter *counter;
    int32_t number;
} Part;

static void release(void *pointer) {
    Counter *counter = pointer;
    printf("release %s with %d parts\n", counter->name, counter->parts);
    fflush(stdout);
    free(counter);
}

static void release_part(void *pointer) {
    Part *part = pointer;
    part->counter->parts--;
    free(part);
}

counter_Handle *counter_make(const end_text *name) {
    Counter *counter = calloc(1, sizeof *counter);
    snprintf(counter->name, sizeof counter->name, "%s", end_c_text(name));
    return end_make_handle(counter, release);
}

counter_Handle *counter_find(const end_text *name) {
    return strcmp(end_c_text(name), "somewhere") ? end_make_handle(NULL, release) : counter_make(name);
}

// Not made for several threads
int32_t counter_next(counter_Handle *handle) {
    Counter *counter = end_pointer(handle);
    int32_t before = counter->count;
    for (volatile int i = 0; i < 20; i++) {}
    counter->count = before + 1;
    return counter->count;
}

counter_PartHandle *counter_makePart(counter_Handle *handle, int32_t number) {
    Part *part = malloc(sizeof *part);
    part->counter = end_pointer(handle);
    part->number = number;
    part->counter->parts++;
    return end_make_handle_in(handle, part, release_part);
}

int32_t counter_number(counter_PartHandle *handle, counter_Handle *other) {
    Part *part = end_pointer(handle);
    return part->number + part->counter->parts + (other ? 100 : 0);
}

#include "main.end.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    pthread_t threads[4];
    int count;
    struct main_onTick_f *f;
    int32_t times;
    int32_t calls;
} Clock;

static void join(Clock *clock) {
    for (int i = 0; i < clock->count; i++) pthread_join(clock->threads[i], NULL);
    clock->count = 0;
}

static void release(void *clock) {
    join(clock);
    free(clock);
}

static void *run(void *argument) {
    Clock *clock = argument;
    for (int32_t i = 0; i < clock->times; i++) {
        __atomic_add_fetch(&clock->calls, 1, __ATOMIC_RELAXED);
        if (!main_onTick_f(clock->f, i, end_make_text("abc", -1))) break;
    }
    end_drop(clock->f);
    return NULL;
}

main_Clock *main_makeClock(void) { return end_make_handle(calloc(1, sizeof(Clock)), release); }

void main_onTick(main_Clock *handle, int32_t threads, int32_t times, struct main_onTick_f *f) {
    Clock *clock = end_pointer(handle);
    clock->f = f;
    clock->times = times;
    clock->calls = 0;
    // One owner for each thread
    for (int i = 0; i < threads; i++) end_keep(&f->kept);
    for (int i = 0; i < threads; i++) pthread_create(&clock->threads[i], NULL, run, clock);
    clock->count = threads;
}

int32_t main_finish(main_Clock *handle) {
    Clock *clock = end_pointer(handle);
    join(clock);
    return clock->calls;
}

int32_t main_once(struct main_once_f *f) { return main_once_f(f); }

static struct main_setHandler_g *handler;

void main_clearHandler(void) {
    if (handler) end_drop(handler);
    handler = NULL;
}

void main_setHandler(main_Clock *f, struct main_setHandler_g *g) {
    main_clearHandler();
    end_keep(&g->kept);
    handler = g;
}

void main_callHandler(int32_t n) {
    if (handler) main_setHandler_g(handler, n);
}

static void close_window(void *name) {
    printf("close %s\n", (char *)name);
    fflush(stdout);
    free(name);
}

main_Window *main_makeWindow(const end_text *name) { return end_make_handle_here(strdup(end_c_text(name)), close_window); }
end_new_text *main_nameOf(main_Window *window) { return end_make_text(end_pointer(window), -1); }

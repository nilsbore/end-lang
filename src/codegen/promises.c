// Checks what the proof takes for granted about the functions of the runtime (`Promise` in `proof/Mir/Program.lean`): that they count owners
// right, and leave alone what others own. This is only part of a program with `--sanitize=promises`.
//
// Before a call, everything on the heap that the arguments lead to is written down. The owners of an object that are neither among
// the arguments nor in another object of these belong to somebody else. So afterwards, it still has to be there with all that it leads
// to, unchanged, and with exactly those owners, the ones in what is left, and the ones in the result.

#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern char end_threads;

enum { TEXT, BOX, VEC, OPAQUE };
// The header of a `Vec` has its length and capacity after the count.
enum { VEC_HEADER = 24 };
// That of a text has its length and the address of its bytes.
enum { TEXT_HEADER = 24 };
// A program that works with a lot of data at once would take too long otherwise.
enum { MOST_OBJECTS = 1000, ALWAYS = 40, SOMETIMES = 997 };
// Of all objects together.
enum { MOST_BYTES = 1 << 20 };

typedef void Visit(void *value);

typedef struct {
    char *object;
    int kind;
    size_t size;
    Visit *contents;
    int64_t count;
    // What was there. The count is not part of it.
    char *copy;
    // Its owners among the arguments, and in other objects.
    int64_t given, inside;
    int64_t outside;
    bool lives;
    size_t first_edge, edges;
} Object;

typedef struct {
    Object *objects;
    size_t length, capacity;
    // Which objects are in which.
    size_t *edges;
    size_t edge_count, edge_capacity;
    // Positions of objects plus one, by address.
    size_t *slots;
    size_t slot_count;
    size_t bytes;
    bool is_too_much;
} Graph;

typedef struct Check {
    const char *name;
    // It keeps something of its own, such as what is in a channel.
    bool keeps;
    // A function or handle without other owners is given away. What it has can go with it, and nobody knows what that is.
    bool is_unknown;
    Graph before, after;
} Check;

static _Thread_local Graph *visiting;
// The object whose contents are visited, or -1 for the arguments.
static _Thread_local size_t parent;
static _Thread_local bool counts_as_owner;

static _Noreturn void broken(const char *name, const char *what) {
    fflush(stdout);
    fprintf(stderr, "`%s` does not keep its promise: %s\n", name, what);
    abort();
}

static void *grown(void *memory, size_t size) {
    memory = realloc(memory, size);
    if (!memory) abort();
    return memory;
}

static size_t slot_of(const Graph *graph, const void *object) {
    size_t slot = ((uintptr_t)object >> 4) * 11400714819323198485u % graph->slot_count;
    while (graph->slots[slot] && graph->objects[graph->slots[slot] - 1].object != object) slot = (slot + 1) % graph->slot_count;
    return slot;
}

static Object *find(const Graph *graph, const void *object) {
    if (!graph->slot_count) return NULL;
    size_t found = graph->slots[slot_of(graph, object)];
    return found ? &graph->objects[found - 1] : NULL;
}

// Programs call this for each owner in a value.
void end_visit(void *object, int32_t kind, int64_t size, Visit *contents);
static bool is_part(const char *text) { return ((char **)text)[2] != text + TEXT_HEADER; }
static void visit_whole(void *contents) { end_visit(*(void **)((char *)contents - sizeof(int64_t) + TEXT_HEADER), TEXT, 0, NULL); }

void end_visit(void *object, int32_t kind, int64_t size, Visit *contents) {
    Graph *graph = visiting;
    if (!graph || graph->is_too_much) return;
    if (!graph->slot_count) {
        graph->slot_count = 2 * MOST_OBJECTS + 1;
        graph->slots = calloc(graph->slot_count, sizeof *graph->slots);
        if (!graph->slots) abort();
    }
    size_t slot = slot_of(graph, object);
    if (!graph->slots[slot]) {
        if (graph->length == MOST_OBJECTS) {
            graph->is_too_much = true;
            return;
        }
        if (graph->length == graph->capacity) {
            graph->capacity = graph->capacity ? 2 * graph->capacity : 16;
            graph->objects = grown(graph->objects, graph->capacity * sizeof *graph->objects);
        }
        Object new = {.object = object, .kind = kind, .contents = contents, .count = *(int64_t *)object};
        int64_t length = kind == TEXT || kind == VEC ? ((int64_t *)object)[1] : 0;
        switch (kind) {
            case TEXT:
                // A part of another text has an owner of that one, and no bytes of its own.
                if (is_part(object)) {
                    new.size = TEXT_HEADER + sizeof(char *);
                    new.contents = visit_whole;
                } else {
                    new.size = TEXT_HEADER + (size_t)length + 1;
                }
                break;
            case BOX: new.size = sizeof(int64_t) + (size_t)size; break;
            case VEC: new.size = VEC_HEADER + (size_t)(length * size); break;
            // Nobody but the runtime knows what is in there.
            default: new.size = sizeof(int64_t); break;
        }
        graph->bytes += new.size;
        if (graph->bytes > MOST_BYTES) {
            graph->is_too_much = true;
            return;
        }
        graph->objects[graph->length++] = new;
        graph->slots[slot] = graph->length;
    }
    size_t index = graph->slots[slot] - 1;
    if (parent == (size_t)-1) {
        if (counts_as_owner) graph->objects[index].given++;
        return;
    }
    graph->objects[index].inside++;
    if (graph->edge_count == graph->edge_capacity) {
        graph->edge_capacity = graph->edge_capacity ? 2 * graph->edge_capacity : 16;
        graph->edges = grown(graph->edges, graph->edge_capacity * sizeof *graph->edges);
    }
    graph->edges[graph->edge_count++] = index;
}

static void visit_value(Graph *graph, void *value, Visit *visit, bool is_owner) {
    visiting = graph;
    parent = (size_t)-1;
    counts_as_owner = is_owner;
    visit(value);
    visiting = NULL;
}

// Everything that the objects lead to. More are added while this runs.
static void visit_objects(Graph *graph) {
    visiting = graph;
    for (size_t i = 0; i < graph->length && !graph->is_too_much; i++) {
        parent = i;
        graph->objects[i].first_edge = graph->edge_count;
        if (graph->objects[i].contents) graph->objects[i].contents(graph->objects[i].object + sizeof(int64_t));
        graph->objects[i].edges = graph->edge_count - graph->objects[i].first_edge;
    }
    visiting = NULL;
}

static void clear(Graph *graph) {
    for (size_t i = 0; i < graph->length; i++) free(graph->objects[i].copy);
    free(graph->objects);
    free(graph->edges);
    free(graph->slots);
}

static void write_down(const char *name) {
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    const char *path = getenv("END_PROMISES");
    if (!path) return;
    pthread_mutex_lock(&lock);
    FILE *file = fopen(path, "a");
    if (file) {
        fprintf(file, "%s\n", name);
        fclose(file);
    }
    pthread_mutex_unlock(&lock);
}

// `calls` counts how often this was called here. NULL if this one is not checked.
Check *end_check_start(const char *name, int64_t *calls, bool keeps) {
    // Other threads can become or stop being owners at any time.
    if (__atomic_load_n(&end_threads, __ATOMIC_RELAXED)) return NULL;
    int64_t call = (*calls)++;
    if (call >= ALWAYS && call % SOMETIMES) return NULL;
    Check *check = calloc(1, sizeof *check);
    if (!check) abort();
    check->name = name;
    check->keeps = keeps;
    return check;
}

void end_check_before(Check *check, void *value, Visit *visit, bool is_owner) {
    if (check) visit_value(&check->before, value, visit, is_owner);
}

void end_check_ready(Check *check) {
    if (!check) return;
    Graph *graph = &check->before;
    visit_objects(graph);
    if (graph->is_too_much) return;
    size_t *open = malloc((graph->length + 1) * sizeof *open), count = 0;
    if (!open) abort();
    for (size_t i = 0; i < graph->length; i++) {
        Object *object = &graph->objects[i];
        object->copy = malloc(object->size);
        if (!object->copy) abort();
        memcpy(object->copy, object->object + sizeof(int64_t), object->size - sizeof(int64_t));
        object->outside = object->count ? object->count - object->given - object->inside : 1;
        if (object->outside < 0) broken(check->name, "there were already fewer owners than there should be");
        if (object->outside > 0) {
            object->lives = true;
            open[count++] = i;
        }
    }
    // Everything that somebody else has leads to what stays as well.
    while (count) {
        Object *object = &graph->objects[open[--count]];
        for (size_t i = 0; i < object->edges; i++) {
            size_t next = graph->edges[object->first_edge + i];
            if (graph->objects[next].lives) continue;
            graph->objects[next].lives = true;
            open[count++] = next;
        }
    }
    for (size_t i = 0; i < graph->length; i++) check->is_unknown |= graph->objects[i].kind == OPAQUE && !graph->objects[i].lives;
    free(open);
}

void end_check_after(Check *check, void *value, Visit *visit) {
    if (check) visit_value(&check->after, value, visit, true);
}

static bool is_utf8(const unsigned char *at, size_t length) {
    const unsigned char *end = at + length;
    while (at < end) {
        size_t more = *at < 0x80 ? 0 : *at >= 0xc2 && *at < 0xe0 ? 1 : *at >= 0xe0 && *at < 0xf0 ? 2 : *at >= 0xf0 && *at < 0xf5 ? 3 : 9;
        if (more >= (size_t)(end - at)) return false;
        if (more > 1) {
            unsigned low = *at == 0xe0 ? 0xa0 : *at == 0xf0 ? 0x90 : 0x80, high = *at == 0xed ? 0x9f : *at == 0xf4 ? 0x8f : 0xbf;
            if (at[1] < low || at[1] > high) return false;
        }
        for (size_t i = 1; i <= more; i++) {
            if ((at[i] & 0xc0) != 0x80) return false;
        }
        at += more + 1;
    }
    return true;
}

static void compare(const Check *check) {
    const Graph *before = &check->before, *after = &check->after;
    // How many owners there should be.
    int64_t *expected = calloc(before->length + 1, sizeof *expected);
    if (!expected) abort();
    for (size_t i = 0; i < before->length; i++) {
        const Object *old = &before->objects[i], *new = find(after, old->object);
        expected[i] += old->outside + (new ? new->given : 0);
        // Its owners in objects that are still there, whoever has those.
        for (size_t k = 0; old->lives && k < old->edges; k++) expected[before->edges[old->first_edge + k]]++;
    }
    for (size_t i = 0; i < after->length; i++) {
        const Object *new = &after->objects[i], *same = find(before, new->object);
        // The others were counted already.
        if (same && same->lives) continue;
        for (size_t k = 0; k < new->edges; k++) {
            const Object *owned = find(before, after->objects[after->edges[new->first_edge + k]].object);
            if (owned) expected[owned - before->objects]++;
        }
    }
    for (size_t i = 0; i < before->length; i++) {
        const Object *old = &before->objects[i];
        if (!old->lives) continue;
        int64_t count = *(int64_t *)old->object;
        if ((count == 0) != (old->count == 0)) broken(check->name, "somebody else still has something that it has released");
        if (memcmp(old->copy, old->object + sizeof(int64_t), old->size - sizeof(int64_t))) broken(check->name, "it has changed what others have too");
        if (check->keeps || !count) continue;
        if (count < expected[i]) broken(check->name, "something has fewer owners than there should be, so it could be released too early");
        // Something of the runtime can have owners in there, such as a part of a handle, which keeps the whole.
        if (old->kind != OPAQUE && count > expected[i]) broken(check->name, "something has more owners than there should be, so it would never be released");
    }
    free(expected);
    for (size_t i = 0; i < after->length; i++) {
        const Object *new = &after->objects[i];
        const Object *old = find(before, new->object);
        if (new->kind == TEXT) {
            size_t length = ((int64_t *)new->object)[1];
            const char *bytes = ((char **)new->object)[2];
            if (!is_part(new->object) && bytes[length]) broken(check->name, "there is no zero after a text");
            if (!is_utf8((const unsigned char *)bytes, length)) broken(check->name, "a text is not valid UTF-8");
        }
        if (new->kind == VEC && ((int64_t *)new->object)[1] < 0) broken(check->name, "a `Vec` has a negative length");
        // What is new, or was only among the arguments, has no other owners.
        if ((old && old->lives) || check->keeps || !new->count) continue;
        if (new->count < new->given + new->inside) broken(check->name, "something new has fewer owners than there are");
        if (new->kind != OPAQUE && new->count > new->given + new->inside) broken(check->name, "something new has more owners than there are, so it would never be released");
    }
}

void end_check_end(Check *check) {
    if (!check) return;
    visit_objects(&check->after);
    if (!check->before.is_too_much && !check->after.is_too_much && !check->is_unknown && !end_threads) {
        compare(check);
        write_down(check->name);
    }
    clear(&check->before);
    clear(&check->after);
    free(check);
}

#include "regex.end.h"
#include <stdlib.h>
#include <string.h>

// All ways through the pattern go on at the same time, one character after the other, and no step is taken twice at one position. So this takes
// at most as many steps as the pattern has, for each character. The ways are in the order in which somebody would try them.

// Of the runtime, with the tables of Unicode
bool end_isAlphabetic(uint32_t c);
bool end_isNumeric(uint32_t c);
bool end_isWhitespace(uint32_t c);
uint32_t end_upperCase(uint32_t c);
uint32_t end_lowerCase(uint32_t c);

// The kinds of steps, see `Maker.step`.
enum { SAVE, JUMP, SPLIT, CHECK, FOUND, LETTER, EITHER, NO_LINE_BREAK, ANY, CLASS };

#define NONE UINT32_MAX

static bool is_digit(uint32_t c) { return c >= '0' && c <= '9'; }

static bool is_word(uint32_t c) {
    if (c < 128) return is_digit(c) || (c | 32) - 'a' < 26 || c == '_';
    return c != NONE && (end_isAlphabetic(c) || end_isNumeric(c));
}

static bool is_kind(uint32_t c, int32_t kind) {
    switch (kind) {
        case 'd': return is_digit(c);
        case 'D': return !is_digit(c);
        case 'w': return is_word(c);
        case 'W': return !is_word(c);
        case 's': return end_isWhitespace(c);
        default: return !end_isWhitespace(c);
    }
}

// A class is: whether it means all others, whether it ignores large and small letters, the number of ranges, the number of kinds, the first and
// last characters of the ranges, and the kinds.
static bool has_exactly(const int32_t *class, uint32_t c) {
    const int32_t *at = class + 4;
    for (int32_t i = 0; i < class[2]; i++, at += 2) {
        if (c >= (uint32_t)at[0] && c <= (uint32_t)at[1]) return true;
    }
    for (int32_t i = 0; i < class[3]; i++) {
        if (is_kind(c, at[i])) return true;
    }
    return false;
}

static bool has(const int32_t *class, uint32_t c) {
    bool found = has_exactly(class, c) || (class[1] && (has_exactly(class, end_lowerCase(c)) || has_exactly(class, end_upperCase(c))));
    return found != class[0];
}

static bool fits(const int32_t *code, const int32_t *classes, uint32_t c) {
    switch (code[0]) {
        case LETTER: return c == (uint32_t)code[1];
        case EITHER: return c == (uint32_t)code[1] || c == (uint32_t)code[2];
        case NO_LINE_BREAK: return c != '\n';
        case ANY: return true;
        default: return has(classes + code[1], c);
    }
}

static void *allocate(size_t count, size_t size) {
    void *memory = calloc(count ? count : 1, size);
    if (!memory) end_stop_with("out of memory");
    return memory;
}

// The bytes that a match can start with. All of them if it can be empty.
end_new_u8s *regex_firstBytes(const end_i32s *code, const end_i32s *classes) {
    uint8_t first[256] = {0};
    int64_t count = code->count / 3;
    bool *seen = allocate(count, sizeof *seen);
    int32_t *left = allocate(2 * count + 1, sizeof *left);
    int64_t height = 1;
    while (height) {
        int32_t step = left[--height];
        if (seen[step]) continue;
        seen[step] = true;
        const int32_t *at = code->items + 3 * step;
        if (at[0] == JUMP) {
            left[height++] = at[1];
        } else if (at[0] == SPLIT) {
            left[height++] = at[1];
            left[height++] = at[2];
        } else if (at[0] == SAVE || at[0] == CHECK) {
            left[height++] = step + 1;
        } else if (at[0] == FOUND) {
            memset(first, 1, sizeof first);
        } else {
            for (uint32_t c = 0; c < 128; c++) first[c] |= fits(at, classes->items, c);
            // Those of the others would need a look at all characters.
            bool is_ascii = (at[0] == LETTER && at[1] < 128) || (at[0] == EITHER && at[1] < 128 && at[2] < 128);
            if (!is_ascii) memset(first + 128, 1, 128);
        }
    }
    free(seen);
    free(left);
    return end_make_u8s(first, 256);
}

typedef struct {
    int32_t count;
    int32_t *steps;
    int32_t *slots;
} Ways;

typedef struct {
    // To go on at a step, or to give a slot its old value, if `slot` is not negative
    int32_t step, slot, old;
} Later;

typedef struct {
    const int32_t *code;
    int32_t slot_count;
    // The turn in which each step was taken last
    int64_t *seen;
    int64_t turn;
    int32_t *slots;
    Later *later;
} Search;

static bool is_right(int32_t check, uint32_t before, uint32_t after) {
    switch (check) {
        case 0: return before == NONE;
        case 1: return after == NONE;
        case 2: return before == NONE || before == '\n';
        case 3: return after == NONE || after == '\n';
        default: return (is_word(before) != is_word(after)) == (check == 4);
    }
}

// Follows a way until a character is needed. `before` and `after` are the characters around this position.
static void follow(Search *search, Ways *ways, int32_t start, int32_t at, uint32_t before, uint32_t after) {
    // Each step is taken once, and adds two at most.
    Later *later = search->later;
    int64_t height = 0;
    later[height++] = (Later){start, -1, 0};
    while (height) {
        Later next = later[--height];
        if (next.slot >= 0) {
            search->slots[next.slot] = next.old;
            continue;
        }
        int32_t step = next.step;
        while (search->seen[step] != search->turn) {
            search->seen[step] = search->turn;
            const int32_t *code = search->code + 3 * step;
            if (code[0] > CHECK) {
                memcpy(ways->slots + (size_t)ways->count * search->slot_count, search->slots, search->slot_count * sizeof(int32_t));
                ways->steps[ways->count++] = step;
                break;
            }
            if (code[0] == SAVE) {
                later[height++] = (Later){0, code[1], search->slots[code[1]]};
                search->slots[code[1]] = at;
                step++;
            } else if (code[0] == JUMP) {
                step = code[1];
            } else if (code[0] == SPLIT) {
                later[height++] = (Later){code[2], -1, 0};
                step = code[1];
            } else {
                if (!is_right(code[1], before, after)) break;
                step++;
            }
        }
    }
}

// Only for valid UTF-8, which every text is.
static uint32_t decode(const uint8_t *text, int64_t at, int64_t end, int32_t *length) {
    if (at >= end) {
        *length = 0;
        return NONE;
    }
    uint32_t c = text[at];
    if (c < 0x80) return *length = 1, c;
    if (c < 0xe0) return *length = 2, (c & 0x1f) << 6 | (text[at + 1] & 0x3f);
    if (c < 0xf0) return *length = 3, (c & 0x0f) << 12 | (uint32_t)(text[at + 1] & 0x3f) << 6 | (text[at + 2] & 0x3f);
    return *length = 4, (c & 0x07) << 18 | (uint32_t)(text[at + 1] & 0x3f) << 12 | (uint32_t)(text[at + 2] & 0x3f) << 6 | (text[at + 3] & 0x3f);
}

// The slots of the first match that starts at `start` or later, or nothing.
end_new_i32s *regex_run(const end_i32s *code, const end_i32s *classes, const end_u8s *first, const end_text *whole, int32_t start, bool is_whole,
                        int32_t slot_count) {
    const uint8_t *text = (const uint8_t *)whole->bytes;
    int64_t end = whole->length, at = start, count = code->count / 3;
    // Most texts have no match, and most of their characters cannot start one.
    if (!is_whole) {
        while (at < end && !first->items[text[at]]) at++;
        if (at == end && !first->items[0]) return end_make_i32s(NULL, 0);
    }
    Search search = {code->items, slot_count, allocate(count, sizeof(int64_t)), 0, allocate(slot_count, sizeof(int32_t)), allocate(2 * count + 2, sizeof(Later))};
    Ways now = {0, allocate(count, sizeof(int32_t)), allocate(count * slot_count, sizeof(int32_t))};
    Ways next = {0, allocate(count, sizeof(int32_t)), allocate(count * slot_count, sizeof(int32_t))};
    int32_t *best = allocate(slot_count, sizeof(int32_t));
    bool is_found = false;
    // The character before, whose first byte has other bits than the rest of it
    int64_t back = at;
    int32_t length, following;
    while (back > 0 && (text[--back] & 0xc0) == 0x80) {}
    uint32_t before = at ? decode(text, back, end, &length) : NONE;
    uint32_t after = decode(text, at, end, &length);
    search.turn = 1;
    for (;;) {
        // A match that starts here comes after those that started before.
        if (!is_found && (at == start || !is_whole)) {
            for (int32_t i = 0; i < slot_count; i++) search.slots[i] = -1;
            follow(&search, &now, 0, (int32_t)at, before, after);
        }
        if (!now.count && (is_whole || is_found)) break;
        search.turn++;
        uint32_t second = decode(text, at + length, end, &following);
        for (int32_t way = 0; way < now.count; way++) {
            const int32_t *step = code->items + 3 * now.steps[way];
            const int32_t *slots = now.slots + (size_t)way * slot_count;
            if (step[0] == FOUND) {
                if (is_whole && after != NONE) continue;
                memcpy(best, slots, slot_count * sizeof *best);
                is_found = true;
                // All others would only be tried if this one was not there.
                break;
            }
            if (after == NONE || !fits(step, classes->items, after)) continue;
            memcpy(search.slots, slots, slot_count * sizeof *slots);
            follow(&search, &next, now.steps[way] + 1, (int32_t)at + length, after, second);
        }
        if (after == NONE) break;
        Ways old = now;
        now = next;
        next = old;
        next.count = 0;
        before = after;
        at += length;
        after = second;
        length = following;
        if (!now.count && !is_found && !is_whole && at < end && !first->items[text[at]]) {
            do {
                back = at++;
            } while (at < end && !first->items[text[at]]);
            while ((text[back] & 0xc0) == 0x80) back--;
            before = decode(text, back, end, &length);
            after = decode(text, at, end, &length);
        }
    }
    end_new_i32s *result = end_make_i32s(best, is_found ? slot_count : 0);
    void *all[] = {search.seen, search.slots, search.later, now.steps, now.slots, next.steps, next.slots, best};
    for (size_t i = 0; i < sizeof all / sizeof *all; i++) free(all[i]);
    return result;
}

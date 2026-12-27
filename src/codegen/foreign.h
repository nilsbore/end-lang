// Made by the compiler. This is what a C file can use that belongs to an End module.
//
// Arguments are only borrowed: they are gone after the function, so copy what has to stay. Everything that a function gives belongs to
// the program afterwards.
//
// A function of the program, such as the argument `f` of `each`, is a `struct each_f *f`, and `each_f(f, ...)` calls it. That works until
// `each` returns, and only on the thread that `each` is called on. What it gets belongs to the program too, so make new texts and lists for it.

#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// The name of a function in the compiled program, so that packages can have modules with the same name.
#define END_SYMBOL(name) __asm__(END_START(__USER_LABEL_PREFIX__) name)
#define END_START(start) END_START_OF(start)
#define END_START_OF(start) #start

// A text from the program, in UTF-8. There can be zeros in it.
typedef struct {
    const char *bytes;
    int64_t length;
} end_text;

// The same with a zero at the end, for functions that expect one. Stops the program if there is another zero in the text, since such
// functions would only see what is before it.
const char *end_c_text(const end_text *text);

// Texts for the program. A length of -1 means up to the first zero, and `bytes` can be NULL if there is no text to give.
// The first one stops the program if the text is not valid UTF-8, and the other one writes U+FFFD for what is wrong. If it matters, give
// a `Vec[u8]`, and use `fromUtf8`.
typedef struct end_new_text end_new_text;
end_new_text *end_make_text(const char *bytes, int64_t length);
end_new_text *end_make_text_lossy(const char *bytes, int64_t length);

// Lists of numbers, such as `end_u8s` for a `Vec[u8]`, and `end_make_u8s(items, count)` to give one.
void *end_make_list(const void *items, int64_t count, int64_t size);
#define END_LIST(name, type)                                                                  \
    typedef struct {                                                                          \
        const type *items;                                                                    \
        int64_t count;                                                                        \
    } end_##name##s;                                                                          \
    typedef struct end_new_##name##s end_new_##name##s;                                       \
    static inline end_new_##name##s *end_make_##name##s(const type *items, int64_t count) {   \
        return (end_new_##name##s *)end_make_list(items, count, sizeof(type));                \
    }
END_LIST(i8, int8_t)
END_LIST(i16, int16_t)
END_LIST(i32, int32_t)
END_LIST(i64, int64_t)
END_LIST(u8, uint8_t)
END_LIST(u16, uint16_t)
END_LIST(u32, uint32_t)
END_LIST(u64, uint64_t)
END_LIST(f32, float)
END_LIST(f64, double)

// A handle for something, and the function that releases it as soon as nobody has the handle any more. Gives NULL for NULL.
// While a function runs that got a handle, no other thread is in one with the same handle, or releases it.
void *end_make_handle(void *pointer, void (*release)(void *pointer));
// A handle for a part of something else, such as a query of a database. The other one is not released before this one, and both
// count as the same for threads.
void *end_make_handle_in(void *whole, void *pointer, void (*release)(void *pointer));
// What a handle is for.
void *end_pointer(const void *handle);

// The same for something that only works on the thread that made it, as in most libraries for windows. Using it on another one stops the
// program. If the last owner is on another thread, it is released the next time that its own one calls C, or is called.
void *end_make_handle_here(void *pointer, void (*release)(void *pointer));

// Functions that C can keep are those whose parameter is `given`, such as `f: given (i32) -> ()`. `end_keep(&f->kept)` keeps it, and
// `end_drop(f)` is for when it is not needed any more. That can be passed on as the cleanup function that many libraries ask for. Any
// thread can call such a function, also several at the same time.
typedef struct {
    int64_t private_;
} end_kept;
void end_keep(end_kept *function);
void end_drop(void *function);

// Around something that waits for the outside, such as the network. Other tasks can use the processor in the meantime. A handle that the
// function got stays locked, so something that is read and written at the same time needs two.
void end_start_waiting(void);
void end_stop_waiting(void);

// Stops the program with a message, for mistakes of whoever calls this.
_Noreturn void end_stop_with(const char *message);

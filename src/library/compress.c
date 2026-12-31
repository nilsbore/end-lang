#include "system.h"
#include "compress.end.h"
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

// For `windowBits`: with the header of gzip, or without any
#define GZIP (15 + 16)
#define PLAIN (-15)

static unsigned at_most(int64_t count) { return count > INT_MAX ? INT_MAX : (unsigned)count; }

static void *resized(void *old, size_t size) {
    void *memory = realloc(old, size ? size : 1);
    if (!memory) end_stop_with("out of memory");
    return memory;
}

end_new_u8s *compress_deflated(const end_u8s *bytes, bool is_gzip) {
    z_stream stream = {0};
    if (deflateInit2(&stream, Z_DEFAULT_COMPRESSION, Z_DEFLATED, is_gzip ? GZIP : PLAIN, 8, Z_DEFAULT_STRATEGY) != Z_OK) end_stop_with("out of memory");
    size_t capacity = deflateBound(&stream, bytes->count) + 64, used = 0;
    uint8_t *found = resized(NULL, capacity);
    int64_t left = bytes->count;
    stream.next_in = (Bytef *)bytes->items;
    int state;
    do {
        // A list has fewer elements than an `int` can count, but both at once can be more.
        if (used == capacity) found = resized(found, capacity *= 2);
        stream.avail_in = at_most(left);
        stream.avail_out = at_most(capacity - used);
        stream.next_out = found + used;
        unsigned in = stream.avail_in, out = stream.avail_out;
        state = deflate(&stream, left > in ? Z_NO_FLUSH : Z_FINISH);
        left -= in - stream.avail_in;
        used += out - stream.avail_out;
    } while (state != Z_STREAM_END);
    deflateEnd(&stream);
    end_new_u8s *result = end_make_u8s(found, used);
    free(found);
    return result;
}

static const char *const damaged = "this is damaged, or was never compressed";
static const char *const unfinished = "the end is missing";

void compress_inflated(const end_u8s *bytes, bool is_gzip, int64_t most, compress_inflated_result *result) {
    z_stream stream = {0};
    if (inflateInit2(&stream, is_gzip ? GZIP : PLAIN) != Z_OK) end_stop_with("out of memory");
    size_t capacity = 0, used = 0;
    uint8_t *found = NULL;
    const char *reason = "";
    char message[100];
    // A list cannot have more elements.
    if (most > INT32_MAX) most = INT32_MAX;
    stream.next_in = (Bytef *)bytes->items;
    stream.avail_in = (unsigned)bytes->count;
    for (;;) {
        // One more than allowed, to see if there is more
        if (used == capacity) {
            capacity = capacity ? capacity * 2 : 4096;
            if (capacity > (size_t)most + 1) capacity = (size_t)most + 1;
            found = resized(found, capacity);
        }
        stream.next_out = found + used;
        stream.avail_out = (unsigned)(capacity - used);
        int state = inflate(&stream, Z_NO_FLUSH);
        used = capacity - stream.avail_out;
        if (used > (size_t)most) {
            snprintf(message, sizeof message, "this has more than %lld bytes", (long long)most);
            reason = message;
            break;
        }
        if (state == Z_STREAM_END) {
            if (!stream.avail_in) break;
            // Several can follow each other in one file of gzip, and count as one.
            if (!is_gzip || inflateReset(&stream) != Z_OK) {
                reason = damaged;
                break;
            }
        } else if (state != Z_OK) {
            reason = state == Z_BUF_ERROR ? unfinished : damaged;
            break;
        } else if (!stream.avail_in && stream.avail_out) {
            reason = unfinished;
            break;
        }
    }
    inflateEnd(&stream);
    result->reason = end_make_text(reason, -1);
    result->bytes = end_make_u8s(found, *reason ? 0 : used);
    free(found);
}

uint32_t compress_checksum(const end_u8s *bytes) { return (uint32_t)crc32_z(0, bytes->items, bytes->count); }

typedef struct {
    int32_t problem;
    const char *reason;
    bool is_target;
} Outcome;

static Outcome failure(int error, bool is_target) {
    int32_t problem = error == ENOENT || error == ENOTDIR ? 1 : error == EACCES || error == EPERM ? 2 : 4;
    return (Outcome){problem, strerror(error), is_target};
}

enum { SIZE = 1 << 16, TOO_LARGE = 5 };

// Writes at most `most` bytes.
static Outcome stream_file(FILE *from, FILE *to, z_stream *stream, bool expands, int64_t most) {
    int64_t written = 0;
    uint8_t *in = resized(NULL, 2 * SIZE), *out = in + SIZE;
    Outcome outcome = {0, "", false};
    bool is_end = false;
    // Whether something was started and is not complete
    bool is_open = true;
    while (!outcome.problem && !is_end) {
        size_t count = fread(in, 1, SIZE, from);
        if (ferror(from)) {
            outcome = failure(errno, false);
            break;
        }
        is_end = !count;
        stream->next_in = in;
        stream->avail_in = (unsigned)count;
        do {
            stream->next_out = out;
            stream->avail_out = SIZE;
            if (expands && !stream->avail_in) break;
            if (expands && !is_open) {
                if (inflateReset(stream) != Z_OK) outcome = (Outcome){3, damaged, false};
                is_open = true;
            }
            int state = expands ? inflate(stream, Z_NO_FLUSH) : deflate(stream, is_end ? Z_FINISH : Z_NO_FLUSH);
            if (state == Z_STREAM_END) is_open = false;
            else if (state != Z_OK && state != Z_BUF_ERROR) outcome = (Outcome){3, damaged, false};
            size_t made = SIZE - stream->avail_out;
            if (!outcome.problem && (int64_t)made > most - written) outcome = (Outcome){TOO_LARGE, "", false};
            written += (int64_t)made;
            if (!outcome.problem && fwrite(out, 1, made, to) != made) outcome = failure(errno, true);
        } while (!outcome.problem && (!stream->avail_out || stream->avail_in));
    }
    if (!outcome.problem && expands && is_open) outcome = (Outcome){3, unfinished, false};
    free(in);
    return outcome;
}

static Outcome convert(const char *source, const char *target, bool expands, int64_t most) {
    FILE *from = end_sys_open(source, "rb");
    if (!from) return failure(errno, false);
    if (end_sys_is_directory(from)) {
        fclose(from);
        return failure(EISDIR, false);
    }
    // Until it is complete, it has another name.
    char *part;
    FILE *to = end_sys_new_beside(target, &part);
    Outcome outcome = {0, "", false};
    if (!to) {
        outcome = failure(errno, true);
    } else {
        z_stream stream = {0};
        int state = expands ? inflateInit2(&stream, GZIP) : deflateInit2(&stream, Z_DEFAULT_COMPRESSION, Z_DEFLATED, GZIP, 8, Z_DEFAULT_STRATEGY);
        if (state != Z_OK) end_stop_with("out of memory");
        outcome = stream_file(from, to, &stream, expands, most);
        if (expands) inflateEnd(&stream);
        else deflateEnd(&stream);
        if (!outcome.problem && !end_sys_copy_mode(from, to)) outcome = failure(errno, true);
        if (fclose(to) && !outcome.problem) outcome = failure(errno, true);
        if (!outcome.problem && !end_sys_replace(part, target)) outcome = failure(errno, true);
        if (outcome.problem) end_sys_remove_file(part);
    }
    fclose(from);
    free(part);
    return outcome;
}

#define GIVE(outcome)                                          \
    result->problem = outcome.problem;                         \
    result->reason = end_make_text_lossy(outcome.reason, -1);  \
    result->is_target = outcome.is_target

void compress_compressFile(const end_text *source, const end_text *target, compress_compressFile_result *result) {
    Outcome outcome = convert(end_c_text(source), end_c_text(target), false, INT64_MAX);
    GIVE(outcome);
}

void compress_expandFile(const end_text *source, const end_text *target, int64_t most, compress_expandFile_result *result) {
    Outcome outcome = convert(end_c_text(source), end_c_text(target), true, most);
    GIVE(outcome);
}

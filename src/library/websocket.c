#include "websocket.end.h"
#include <stdlib.h>
#include <string.h>

// Whoever knows the key can undo it, so this hides nothing. It only keeps programs in between from taking the data for something else.
end_new_u8s *websocket_masked(const end_u8s *bytes, uint32_t key) {
    uint8_t *masked = malloc(bytes->count ? bytes->count : 1);
    if (!masked) end_stop_with("out of memory");
    const uint8_t keys[4] = {(uint8_t)(key >> 24), (uint8_t)(key >> 16), (uint8_t)(key >> 8), (uint8_t)key};
    for (int64_t i = 0; i < bytes->count; i++) masked[i] = bytes->items[i] ^ keys[i & 3];
    end_new_u8s *result = end_make_u8s(masked, bytes->count);
    free(masked);
    return result;
}

static uint32_t rotated(uint32_t x, int by) { return x << by | x >> (32 - by); }

// SHA-1, which is not safe any more for anything else. Here it only proves that the other side knows the protocol.
end_new_u8s *websocket_sha1(const end_text *text) {
    uint32_t state[5] = {0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0};
    int64_t blocks = (text->length + 8) / 64 + 1;
    for (int64_t block = 0; block < blocks; block++) {
        uint32_t words[80] = {0};
        for (int i = 0; i < 64; i++) {
            int64_t at = block * 64 + i;
            uint32_t byte = at < text->length ? (uint8_t)text->bytes[at] : at == text->length ? 0x80 : 0;
            words[i / 4] |= byte << (24 - 8 * (i % 4));
        }
        if (block == blocks - 1) {
            words[14] = (uint32_t)((uint64_t)text->length >> 29);
            words[15] = (uint32_t)((uint64_t)text->length << 3);
        }
        for (int i = 16; i < 80; i++) words[i] = rotated(words[i - 3] ^ words[i - 8] ^ words[i - 14] ^ words[i - 16], 1);
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3], e = state[4];
        for (int i = 0; i < 80; i++) {
            uint32_t f = i < 20 ? (b & c) | (~b & d) : i < 40 ? b ^ c ^ d : i < 60 ? (b & c) | (b & d) | (c & d) : b ^ c ^ d;
            static const uint32_t constants[4] = {0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6};
            uint32_t next = rotated(a, 5) + f + e + constants[i / 20] + words[i];
            e = d, d = c, c = rotated(b, 30), b = a, a = next;
        }
        state[0] += a, state[1] += b, state[2] += c, state[3] += d, state[4] += e;
    }
    uint8_t digest[20];
    for (int i = 0; i < 20; i++) digest[i] = (uint8_t)(state[i / 4] >> (24 - 8 * (i % 4)));
    return end_make_u8s(digest, 20);
}

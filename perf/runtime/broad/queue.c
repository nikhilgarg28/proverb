#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint32_t tokens = 256, sent = 0;
    for (unsigned i = 0; i < 8192; ++i) {
        seed = seed * 1664525 + 1013904223;
        uint32_t size = seed >> 24;
        if (tokens >= size) {
            tokens -= size;
            sent += size;
        }
        tokens = tokens > 415 ? 512 : tokens + 97;
    }
    return sent;
}

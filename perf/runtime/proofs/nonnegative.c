#include <stdint.h>

static uint32_t pack(uint32_t x) {
    return (uint32_t)((int32_t)x / 3);
}

uint32_t bench(uint32_t seed) {
    uint32_t cursor = 0, total = 0;
    for (uint32_t i = 0; i < 60000; i++) {
        total += pack(cursor);
        seed = seed * 1664525u + 1013904223u;
        if (seed < 2147483648u) cursor++;
    }
    return total;
}

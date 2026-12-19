// Categorize a stream of readings against three thresholds.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[12288], sum = 0;
    uint32_t seed = n;
    for (uint32_t i = 0; i < 12288; ++i) {
        seed = seed * 1664525 + 1013904223;
        data[i] = seed >> 24;
    }
    for (unsigned i = 0; i < 12288; ++i) {
        uint32_t v = data[i];
        sum += v < 64 ? 1 : v < 128 ? 3 : v < 192 ? 9 : 27;
    }
    return sum;
}

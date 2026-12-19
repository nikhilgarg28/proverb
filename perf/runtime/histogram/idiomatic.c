#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint32_t bins[256] = {0};
    for (unsigned i = 0; i < 4096; ++i) {
        seed = seed * 1664525u + 1013904223u;
        uint32_t word = seed;
        for (unsigned j = 0; j < 4; ++j) {
            ++bins[(uint8_t)word];
            word >>= 8;
        }
    }
    uint32_t sum = 0;
    for (unsigned i = 0; i < 256; ++i)
        sum = sum * 31 + bins[i];
    return sum;
}

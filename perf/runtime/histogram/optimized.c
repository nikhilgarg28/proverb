#include <stdint.h>

static void bump(uint32_t bins[256], uint32_t word) {
    ++bins[(uint8_t)word];
}

uint32_t bench(uint32_t seed) {
    uint32_t a[256] = {0}, b[256] = {0}, c[256] = {0}, d[256] = {0};
    for (unsigned i = 0; i < 4096; ++i) {
        seed = seed * 1664525u + 1013904223u;
        bump(a, seed);
        bump(b, seed >> 8);
        bump(c, seed >> 16);
        bump(d, seed >> 24);
    }
    uint32_t sum = 0;
    for (unsigned i = 0; i < 256; ++i)
        sum = sum * 31 + ((a[i] + b[i]) + (c[i] + d[i]));
    return sum;
}

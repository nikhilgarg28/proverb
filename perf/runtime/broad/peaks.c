// Count local peaks, choosing the first point of a plateau.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[16384], sum = 0;
    uint32_t seed = n;
    for (uint32_t i = 0; i < 16384; ++i) {
        seed = seed * 1664525 + 1013904223;
        data[i] = seed >> 24;
    }
    for (uint32_t i = 0; i < 16382; ++i) {
        if (data[i+1] > data[i] && data[i+1] >= data[i+2]) ++sum;
    }
    return sum;
}

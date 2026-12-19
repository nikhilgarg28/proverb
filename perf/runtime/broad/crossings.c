// Count threshold crossings in both directions.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[4096], sum = 0;
    uint32_t seed = n;
    for (uint32_t i = 0; i < 4096; ++i) {
        seed = seed * 1664525 + 1013904223;
        data[i] = seed >> 24;
    }
    for (uint32_t i = 0; i < 4095; ++i) {
        sum += (data[i] < 128) != (data[i+1] < 128);
    }
    return sum;
}

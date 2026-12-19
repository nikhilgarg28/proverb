#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint8_t data[8192];
    for (unsigned i = 0; i < 8192; ++i) {
        seed = seed * 1664525 + 1013904223;
        data[i] = (seed >> 28) + 44;
    }
    uint32_t sum = 0, value = 0;
    for (unsigned i = 0; i < 8192; ++i) {
        uint32_t c = data[i];
        if (c >= '0' && c <= '9') {
            value = value * 10 + (c - '0');
        } else {
            sum += value;
            value = 0;
        }
    }
    return sum + value;
}

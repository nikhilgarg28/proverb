#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint32_t sum = 0;
    for (unsigned i = 0; i < 1024; ++i) {
        uint32_t a = seed >> 16;
        seed = seed * 1664525 + 1013904223;
        uint32_t b = seed >> 16;
        while (b) {
            uint32_t r = a % b;
            a = b;
            b = r;
        }
        sum += a;
    }
    return sum;
}

#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint32_t data[8192], sum = 0;
    for (unsigned i = 0; i < 8192; ++i) {
        seed = seed * 1664525 + 1013904223;
        data[i] = seed >> 24;
    }
    for (unsigned i = 2; i < 8190; ++i)
        sum += (data[i - 2] + data[i + 2] + 4 * (data[i - 1] + data[i + 1])
                + 6 * data[i]) >> 4;
    return sum;
}

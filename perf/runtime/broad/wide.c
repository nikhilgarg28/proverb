// Seven-tap symmetric image filter.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[6144], sum = 0;
    for (uint32_t i = 0; i < 6144; ++i) {
        uint32_t x = i * n;
        data[i] = (x ^ (x >> 13)) >> 24;
    }
    for (uint32_t i = 0; i < 6138; ++i) {
        sum += (data[i] + data[i+6] + 2 * (data[i+1] + data[i+5])
                + 3 * (data[i+2] + data[i+4]) + 4 * data[i+3]) >> 4;
    }
    return sum;
}

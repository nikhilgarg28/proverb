// Total variation between adjacent samples.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[8192], sum = 0;
    for (uint32_t i = 0; i < 8192; ++i) {
        uint32_t x = i * n;
        data[i] = (x ^ (x >> 13)) >> 24;
    }
    for (uint32_t i = 0; i < 8191; ++i) {
        uint32_t a = data[i], b = data[i+1];
        sum += a >= b ? a - b : b - a;
    }
    return sum;
}

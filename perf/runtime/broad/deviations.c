// Sum absolute deviations from the stream mean.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[3072], sum = 0;
    uint32_t seed = n;
    for (uint32_t i = 0; i < 3072; ++i) {
        seed = seed * 214013 + 2531011;
        data[i] = seed >> 17;
    }
    for (unsigned i = 0; i < 3072; ++i) sum += data[i];
    uint32_t mean = sum / 3072;
    sum = 0;
    for (unsigned i = 0; i < 3072; ++i)
        sum += data[i] >= mean ? data[i] - mean : mean - data[i];
    return sum;
}

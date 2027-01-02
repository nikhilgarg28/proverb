#include <stdint.h>
#include <stdlib.h>

uint32_t bench(uint32_t n) {
    if (n > 4096) abort();
    uint32_t a[4096];
    uint32_t x = n;
    for (uint32_t i = 0; i < n; ++i) {
        a[i] = x;
        x = x * 33 + 1;
    }
    uint32_t sum = 0;
    for (uint32_t i = 0; i < n; ++i)
        sum = sum * 31 + a[i];
    return sum;
}

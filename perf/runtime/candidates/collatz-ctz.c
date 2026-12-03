#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 100000) abort();
    uint32_t total = 0;
    for (uint32_t start = 1; start <= n; ++start) {
        uint32_t x = start;
        while (x > 1) {
            unsigned zeros = __builtin_ctz(x);
            x >>= zeros;
            total += zeros;
            if (x == 1) break;
            x = x + x / 2 + 1;
            total += 2;
        }
    }
    return total;
}

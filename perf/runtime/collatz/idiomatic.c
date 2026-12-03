#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 100000) abort();
    uint32_t total = 0;
    for (uint32_t start = 1; start <= n; ++start) {
        uint32_t x = start;
        while (x > 1) {
            x = x % 2 == 0 ? x / 2 : 3 * x + 1;
            ++total;
        }
    }
    return total;
}

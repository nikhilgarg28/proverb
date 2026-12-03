#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 46) abort();
    uint32_t a = 0, b = 1;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t next = a + b;
        a = b; b = next;
    }
    return a;
}

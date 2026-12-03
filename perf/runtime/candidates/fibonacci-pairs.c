#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 46) abort();
    uint32_t a = 0, b = 1;
    for (uint32_t i = n / 2; i != 0; --i) { a += b; b += a; }
    return n & 1 ? b : a;
}

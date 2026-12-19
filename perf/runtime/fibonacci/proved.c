#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n > 46) return UINT32_MAX;
    uint32_t a = 0, b = 1;
    for (uint32_t remaining = n >> 1; remaining > 0; --remaining) {
        if (a > UINT32_MAX / 3 || b > UINT32_MAX / 3) return UINT32_MAX;
        a += b;
        b += a;
    }
    return (n & 1) == 0 ? a : b;
}

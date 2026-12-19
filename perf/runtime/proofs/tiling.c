#include <stdint.h>

// T(n) = T(n-1) + T(n-3), with T(40) = 2670964, fits in u32.
static uint32_t ways(uint32_t n) {
    return n < 3 ? 1 : ways(n - 1) + ways(n - 3);
}

uint32_t bench(uint32_t n) {
    return n > 40 ? UINT32_MAX : ways(n);
}

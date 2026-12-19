#include <stdint.h>

static uint32_t charges(uint32_t n, uint32_t fee) {
    if (n < 3) return fee;
    return charges(n - 1, fee) + charges(n - 3, fee);
}

uint32_t bench(uint32_t n) {
    return n > 40 ? UINT32_MAX : charges(n, n + 7);
}

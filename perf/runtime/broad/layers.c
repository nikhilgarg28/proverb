#include <stdint.h>

static uint32_t apply(uint32_t n, uint32_t level) {
    if (level == 0) return n + 2;
    if (n == 0) return 1;
    return apply(apply(n - 1, level), level - 1);
}

uint32_t bench(uint32_t n) {
    return n > 16 ? UINT32_MAX : apply(n, 2);
}

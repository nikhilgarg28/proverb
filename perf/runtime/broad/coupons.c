#include <stdint.h>

static uint32_t credit(uint32_t value, uint32_t days) {
    if (days < 4) return value * days;
    return credit(value, days - 1) + credit(value, days - 4);
}

uint32_t bench(uint32_t n) {
    return n > 48 ? UINT32_MAX : credit(n + 1, n);
}

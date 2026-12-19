#include <stddef.h>
#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n > 32768) return UINT32_MAX;
    size_t len = (n + 1) / 2;
    if (len > 16384) return UINT32_MAX;
    uint8_t composite[16384] = {0};
    uint32_t count = n >= 2;
    size_t i = 1;
    // Index i represents 2*i+1. No prime above 181 can mark a square.
    while (i < len) {
        if (i > 90) break;
        if (composite[i] == 0) {
            ++count;
            size_t p = 2 * i + 1;
            for (size_t j = p * p / 2; j < len; j += p) {
                composite[j] = 1;
            }
        }
        ++i;
    }
    while (i < len) {
        count += 1u - composite[i];
        ++i;
    }
    return count;
}

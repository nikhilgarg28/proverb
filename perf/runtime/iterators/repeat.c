// Separate translation unit so the compiler cannot fold repeated calls.
#include <stdint.h>

extern uint32_t bench(uint32_t);
uint64_t repeat(uint32_t seed, unsigned calls) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < calls; ++i) {
        sum += bench(seed);
    }
    return sum;
}

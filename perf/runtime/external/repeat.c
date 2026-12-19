// Separate translation unit. No LTO, so the calls cannot be hoisted.
#include <stdint.h>
#ifdef adjacent
extern uint32_t bench(const void *);
#else
extern uint32_t bench(const void *, const void *);
#endif
uint64_t repeat(const void *x, const void *y, unsigned calls) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < calls; ++i) {
#ifdef adjacent
        (void)y;
        sum += bench(x);
#else
        sum += bench(x, y);
#endif
    }
    return sum;
}

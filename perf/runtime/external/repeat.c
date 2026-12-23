// Separate translation unit. No LTO, so the calls cannot be hoisted.
#include <stdint.h>
#if defined(SINGLE) || defined(adjacent) || defined(changes) || defined(classify) || defined(crest) || defined(taps)
extern uint32_t bench(const void *);
#else
extern uint32_t bench(const void *, const void *);
#endif
uint64_t repeat(const void *x, const void *y, unsigned calls) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < calls; ++i) {
#if defined(SINGLE) || defined(adjacent) || defined(changes) || defined(classify) || defined(crest) || defined(taps)
        (void)y;
        sum += bench(x);
#else
        sum += bench(x, y);
#endif
    }
    return sum;
}

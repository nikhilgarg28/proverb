// Longest consecutive run of readings above a varying cutoff.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t cutoff = n >> 24, run = 0, best = 0;
    for (unsigned i = 0; i < 32768; ++i) {
        n = n * 22695477 + 1;
        if ((n >> 24) > cutoff) {
            ++run;
            if (best < run) best = run;
        } else {
            run = 0;
        }
    }
    return best;
}

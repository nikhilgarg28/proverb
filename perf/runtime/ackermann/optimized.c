#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 12) abort();
    return (UINT32_C(8) << n) - 3;
}

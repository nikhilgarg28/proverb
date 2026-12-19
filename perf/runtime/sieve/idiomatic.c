#include <stddef.h>
#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n <= 32768) {
        uint32_t composite[32769] = {0};
        uint32_t count = 0u;

        uint32_t i = 2u;
        while (i <= n) {
            if (composite[i] == 0) {
                count = (count + 1);
                uint32_t j = i * i;
                while (j <= n) {
                    composite[j] = 1;
                    j = (j + i);
                }
            }
            i = i + 1;
        }
        return count;
    } else {
        return UINT32_MAX;
    }
}

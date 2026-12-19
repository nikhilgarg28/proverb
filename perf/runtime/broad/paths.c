#include <stdint.h>

static uint32_t paths(uint32_t rows, uint32_t columns) {
    if (rows == 0 || columns == 0) return 1;
    return paths(rows - 1, columns) + paths(rows, columns - 1);
}

uint32_t bench(uint32_t n) {
    return n > 200 ? UINT32_MAX : paths(3, n);
}

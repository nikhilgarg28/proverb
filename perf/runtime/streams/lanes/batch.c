// Amortize the Python boundary, especially on short matches.
#include <stdint.h>
typedef uint32_t (*kernel)(const uint8_t *, uint8_t *, uint32_t, uint32_t, uint32_t);
struct input { const uint8_t *x; uint8_t *y; uint32_t n, capacity; };
uint32_t batch(kernel f, struct input *cases, unsigned count, unsigned repeats) {
    uint32_t sum = 0;
    for (unsigned i = 0; i < repeats; ++i) {
        for (unsigned j = 0; j < count; ++j) {
            struct input *p = cases + j;
            sum += f(p->x, p->y, p->n, p->capacity, 0);
        }
    }
    return sum;
}

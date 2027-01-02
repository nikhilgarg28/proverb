#include <stdint.h>
struct Nums;
uint32_t nums_sort(struct Nums *v);
void nums_grow(struct Nums *v, uint32_t n);
void nums_empty(struct Nums *v);
uint32_t nums_take(struct Nums *v);

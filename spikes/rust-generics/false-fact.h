#include <stdint.h>
struct RCell { uint32_t b; };
static inline void rc_set(const struct RCell *c, uint32_t n) { ((struct RCell *)c)->b = n; }

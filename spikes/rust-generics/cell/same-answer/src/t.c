#include "t.h"
void rc_set(const struct RCell *c, uint32_t n) { ((struct RCell *)c)->b = n; }
uint32_t rc_get(const struct RCell *c) { return c->b; }

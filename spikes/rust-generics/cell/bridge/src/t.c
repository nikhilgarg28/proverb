#include "t.h"
static uint32_t drops;
void rc_set(const struct RCell *c, uint32_t n) { ((struct RCell *)c)->b = n; }
uint32_t rc_get(const struct RCell *c) { return c->b; }
void rc_add(const struct RCell *c, uint32_t n) { ((struct RCell *)c)->b += n; }
void rc_drop(const struct RCell *c) { drops += c->b; }
uint32_t rc_drops(void) { return drops; }

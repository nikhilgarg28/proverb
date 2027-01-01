#include <stdint.h>
struct RCell { uint32_t b; };
void rc_set(const struct RCell *c, uint32_t n);
uint32_t rc_get(const struct RCell *c);
void rc_add(const struct RCell *c, uint32_t n);
void rc_drop(const struct RCell *c);
uint32_t rc_drops(void);

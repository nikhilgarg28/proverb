#include <stdint.h>
// stands for Rust's Cell<u32>: `set` changes it through a shared reference
struct RCell { uint32_t b; };
void rc_set(const struct RCell *c, uint32_t n) ;
uint32_t rc_get(const struct RCell *c);

#include <stdint.h>
#include <stdbool.h>
void r_seen(void); uint32_t r_threads(void); void r_dropped(void); uint32_t r_drops(void);
uint32_t r_sum(uint32_t n, const void *c, uint32_t (*run)(const void *, uint32_t));
void r_keep(void *c, uint32_t (*run)(const void *, uint32_t), void (*end)(void *));
uint32_t r_run_kept(uint32_t n);
uint32_t r_sorted(uint32_t n, const void *c, void *(*make)(const void *, uint32_t), bool (*less)(const void *, const void *), void (*end)(void *), uint32_t (*key)(const void *));
uint32_t r_calls(void);

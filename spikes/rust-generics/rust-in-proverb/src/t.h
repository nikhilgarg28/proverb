#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
void t_setup(uint32_t (*cmp)(const void *, const void *), void (*hash)(const void *, void *), void (*end)(void *));
void t_write(void *h, uint32_t n);
void t_swap(void *a, void *b);
void t_sort(void *a, size_t n);
struct Name { uint64_t text; uint32_t twin; };
struct Name *t_larger(struct Name *a, struct Name *b);
uint32_t t_distinct(void *a, void *b, void *c);
uint32_t t_count(void *a, void *b);
void t_keep(void *a);
void t_take(void *out);
void t_dropped(uint64_t n);
uint32_t t_drops(void);
struct Map { uint64_t w[6]; };
void m_new(struct Map *out); void m_insert(struct Map *m, void *k, uint32_t v); uint32_t *m_get_mut(struct Map *m, void *k); uint32_t m_len(const struct Map *m); void m_drop(struct Map *m);

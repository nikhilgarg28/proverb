#include <stdint.h>
#include <stdbool.h>
struct Ser { uint64_t p; uint64_t t; };
struct Inner { uint32_t n; };
struct List { uint32_t xs[3]; };
struct Outer { uint32_t id; struct Inner inner; struct List list; };
void s_u32(struct Ser *s, uint32_t n); void s_open(struct Ser *s, uint32_t name, uint32_t n);
bool s_field_u32(struct Ser *s, uint32_t k, const uint32_t *v); bool s_field_inner(struct Ser *s, uint32_t k, const struct Inner *v); bool s_field_list(struct Ser *s, uint32_t k, const struct List *v);
void s_close(struct Ser *s); void s_seq(struct Ser *s, uint32_t n); bool s_item_u32(struct Ser *s, const uint32_t *v); void s_seq_end(struct Ser *s);
uint32_t t_all(const struct Outer *o);
void t_setup(void (*a)(const struct Outer *, struct Ser *, struct Ser *), void (*b)(const struct Inner *, struct Ser *, struct Ser *), void (*c)(const struct List *, struct Ser *, struct Ser *));

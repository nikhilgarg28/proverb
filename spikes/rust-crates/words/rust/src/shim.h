// Printed by rust-bridge. Do not edit.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
typedef struct Str { const char *ptr; size_t len; } Str;
typedef struct Slice_u8 { const uint8_t *ptr; size_t len; } Slice_u8;
Str str_view(uint8_t *p, size_t n);
Slice_u8 bytes_view(uint8_t *p, size_t n);
uint8_t *str_ptr(const char *s, size_t n);
uint8_t *bytes_ptr(const uint8_t *s, size_t n);
uint8_t *no_bytes(void);
void *no_value(void);
bool rs1_same(const char *a, size_t a_len, const char *b, size_t b_len);
struct R2 { bool a0; uint32_t a1; uint32_t a2; };
struct R2 rs2_overlap(uint32_t a_0, uint32_t a_1, uint32_t b_0, uint32_t b_1);
void * rs3_shout(const char *text, size_t text_len);
void free_Book(void *x);
void * rs4_new(void);
struct R5 { bool a0; void * a1; uint32_t a2; size_t a3; uint64_t a4; };
struct R5 rs5_load(const char *text, size_t text_len);
uint32_t rs6_add(void * me_0, const char *word, size_t word_len);
void rs7_add_all(void * me_0, const char *text, size_t text_len, const void *filter, bool (*filter_keep)(const void *, const char *, size_t));
size_t rs8_len(void * me_0);
struct R9 { bool a0; uint32_t a1; };
struct R9 rs9_count(void * me_0, const char *word, size_t word_len);
struct R10 { bool a0; uint8_t * a1; size_t a2; };
struct R10 rs10_longest(void * me_0);
void * rs11_iter(void * me_0);
void rs12_each(void * me_0, void *f, void (*f_call)(void *, const char *, size_t, uint32_t));
void rs13_merge(void * me_0, void * other_0);
void rs14_note(void * me_0, void * word_0);
void * rs15_clone(void * me_0);
void free_String(void *x);
void * rs16_new(void);
struct R17 { uint8_t * a0; size_t a1; };
struct R17 rs17_as_str(void * me_0);
size_t rs18_len(void * me_0);
void * rs19_clone(void * me_0);
void free_Iter(void *x);
struct R20 { bool a0; uint8_t * a1; size_t a2; uint32_t a3; };
struct R20 rs20_next(void * me_0);
struct R21 { uint32_t a0; uint32_t a1; };
struct R21 rs21_clone(uint32_t me_0, uint32_t me_1);

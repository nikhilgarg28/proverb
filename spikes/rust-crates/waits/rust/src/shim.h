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
struct R1 { void * a0; void * a1; };
struct R1 rs1_channel(size_t room_0);
bool rs2_same(const char *a, size_t a_len, const char *b, size_t b_len);
void free_Numbers(void *x);
struct R3 { bool a0; uint32_t a1; };
struct R3 rs3_recv(void * me_0);
size_t rs4_len(void * me_0);
void free_Client(void *x);
void * rs5_new(uint16_t port_0, uint64_t patience_0);
struct R6 { bool a0; void * a1; uint32_t a2; uint64_t a3; };
struct R6 rs6_fetch(void * me_0, const char *line, size_t line_len);
struct R7 { uint8_t * a0; size_t a1; };
struct R7 rs7_remember(void * me_0, const char *line, size_t line_len);
size_t rs8_length(void * me_0, const char *line, size_t line_len);
bool rs9_boxed(void * me_0, const char *line, size_t line_len);
void * rs10_later(void * me_0, uint32_t n_0);
void free_Server(void *x);
struct R11 { bool a0; void * a1; void * a2; };
struct R11 rs11_start(void);
uint16_t rs12_port(void * me_0);
void free_Sender_u32(void *x);
struct R13 { bool a0; uint32_t a1; };
struct R13 rs13_send(void * me_0, uint32_t value_0);
void free_String(void *x);
void * rs14_new(void);
struct R15 { uint8_t * a0; size_t a1; };
struct R15 rs15_as_str(void * me_0);
size_t rs16_len(void * me_0);
void free_JoinHandle_u32(void *x);
struct R17 { bool a0; uint32_t a1; void * a2; };
struct R17 rs17_wait(void * me_0);
void free_Error(void *x);
void free_JoinError(void *x);

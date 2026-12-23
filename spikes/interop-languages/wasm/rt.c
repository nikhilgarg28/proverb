#include <stddef.h>
_Noreturn void abort(void) { __builtin_trap(); }
extern unsigned char __heap_base;
/* A stack of buffers for the glue: `mark`, `take`, `release`. */
static unsigned char *top = &__heap_base;
__attribute__((export_name("mark"))) void *mark(void) { return top; }
__attribute__((export_name("take"))) void *take(size_t n) {
  unsigned char *p = top; size_t end = (size_t)p + ((n + 15) & ~(size_t)15);
  size_t have = __builtin_wasm_memory_size(0) << 16;
  if (end > have && __builtin_wasm_memory_grow(0, (end - have + 65535) >> 16) == (size_t)-1) return 0;
  top = (unsigned char *)end; return p; }
__attribute__((export_name("release"))) void release(void *p) { top = p; }

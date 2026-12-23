// A freestanding entry, as Proverb's startup object: no __libc_start_main.
typedef unsigned long size_t;
unsigned pv_regex_count(const char*, size_t);
unsigned pv_zstd_roundtrip(size_t);
void pv_panic(void);
static long sys(long n, long a, long b, long c) { long r; __asm__ volatile("syscall":"=a"(r):"a"(n),"D"(a),"S"(b),"d"(c):"rcx","r11","memory"); return r; }
void _start_c(long argc) {
  const char s[] = "a1 b22 c333";
  unsigned r = pv_regex_count(s, sizeof s - 1) * 10 + pv_zstd_roundtrip(100000);
  char out[] = "result: 00\n"; out[8] = '0' + r / 10; out[9] = '0' + r % 10;
  sys(1, 1, (long)out, sizeof out - 1);
  if (argc > 1) pv_panic();
  sys(231, 0, 0, 0);
}
__asm__(".globl _start\n_start:\n mov (%rsp), %rdi\n and $-16, %rsp\n call _start_c\n");

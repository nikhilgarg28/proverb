#pragma once
typedef struct FILE FILE;
#define stderr ((FILE *)0)
static inline int fputs(const char *s, FILE *f) { return 0; }
static inline int fputc(int c, FILE *f) { return c; }

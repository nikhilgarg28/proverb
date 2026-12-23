/* Lean compiles this without the system headers; these stand for what is used. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define PV_EXPORT static
#define abort() __builtin_trap()
#define stderr 0
#define fputs(s, f) ((void)(s))
#define fputc(c, f) ((void)(c))

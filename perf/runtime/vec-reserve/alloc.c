// Linux linker adapter for the Rust benchmark only. Match the allocation
// emitted by the Proverb LLVM backend for the million-element u32 vector.
#include <stddef.h>
#include <stdlib.h>

void *__real_malloc(size_t);
static unsigned vectors;

void *__wrap_malloc(size_t size) {
    if (size != 4000000)
        return __real_malloc(size);
    ++vectors;
    return aligned_alloc(8, size);
}

__attribute__((destructor)) static void check_allocations(void) {
    if (vectors != 32)
        abort();
}

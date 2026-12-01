//~ question: Can a separate C caller name an unpublished standalone extern type?
//~ spec: trust.abi.type.export
// Companion: publication.accept.prvb, compiled as library.o and library.h.
#include "library.h"
int main(void) { Private x = { .value = 0 }; return (int)x.value; } // rejected at compile time

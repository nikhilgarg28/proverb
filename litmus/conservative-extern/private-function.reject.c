//~ question: Can a separate C caller link a private extern by its source name?
//~ spec: trust.abi.export
// Companion: publication.accept.prvb, compiled as library.o and library.h.
#include "library.h"
extern uint32_t private_function(uint32_t);
int main(void) { return (int)private_function(0); } // rejected at link time

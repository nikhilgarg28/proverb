/* Reads the number of a line and a state, runs it, and writes the state. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
extern uint64_t pv_state[WORDS - 4], pv_memory[4];
void pv_run(uint64_t line);
static uint64_t out[4096][WORDS];
static volatile size_t n;
/* what was done before a fault says which line faulted */
static void fault(int s) {
    fflush(stdout);
    fwrite(out, 8 * WORDS, n, stdout);
    fflush(stdout);
    _exit(128 + s);
}
int main(void) {
    static char stack[65536];
    stack_t other = { .ss_sp = stack, .ss_size = sizeof stack };
    struct sigaction on = { .sa_handler = fault, .sa_flags = SA_ONSTACK };
    int faults[] = { SIGFPE, SIGILL, SIGSEGV, SIGBUS, SIGTRAP };
    uint64_t in[WORDS + 1];
    sigaltstack(&other, 0);
    for (int i = 0; i < 5; i++) sigaction(faults[i], &on, 0);
    while (fread(in, 8, WORDS + 1, stdin) == WORDS + 1) {
        memcpy(pv_state, in + 1, (WORDS - 4) * 8);
        memcpy(pv_memory, in + WORDS - 3, 4 * 8);
        pv_run(in[0]);
        memcpy(out[n], pv_state, (WORDS - 4) * 8);
        memcpy(out[n] + WORDS - 4, pv_memory, 4 * 8);
        n = n + 1;
        if (n == 4096) { fwrite(out, 8 * WORDS, n, stdout); n = 0; }
    }
    fwrite(out, 8 * WORDS, n, stdout);
    return 0;
}

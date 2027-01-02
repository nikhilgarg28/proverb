// debug! that never waits: a line goes to the system at once where that can't block (Linux),
// or into a queue of fixed size that a helper thread writes out. Only the end of the
// program waits, for at most a second: exit, abort, and a crash that the system reports.
// q2 MODE COUNT END   MODE 0 = queue, nothing at the end; 1 = queue, and wait at the end; 2 = as 1, but first try a direct write that can't block (Linux)
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <fcntl.h>
#define CAP 8192
static char q[CAP][64]; static int len[CAP];
static volatile unsigned long head, tail, done, dropped; static int started, mode;
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t some = PTHREAD_COND_INITIALIZER;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static void *helper(void *a) { (void)a; sigset_t s; sigfillset(&s); pthread_sigmask(SIG_BLOCK, &s, 0);
  for (;;) { char b[64]; int n; pthread_mutex_lock(&m); while (head == tail) pthread_cond_wait(&some, &m);
    n = len[head % CAP]; memcpy(b, q[head % CAP], n); head++; pthread_mutex_unlock(&m);
    if (write(2, b, n) < 0) {}
    __atomic_store_n(&done, done + 1, __ATOMIC_SEQ_CST); } }
static void say(const char *s, int n) {
#ifdef __linux__
  if (mode == 2 && __atomic_load_n(&done, __ATOMIC_SEQ_CST) == tail) { struct iovec v = {(void *)s, n}; if (pwritev2(2, &v, 1, -1, RWF_NOWAIT) == n) return; }
#endif
  pthread_mutex_lock(&m);
  if (!started) { pthread_t t; started = !pthread_create(&t, 0, helper, 0); }
  if (!started || tail - head == CAP) dropped++;
  else { memcpy(q[tail % CAP], s, n); len[tail % CAP] = n; __atomic_store_n(&tail, tail + 1, __ATOMIC_SEQ_CST); pthread_cond_signal(&some); }
  pthread_mutex_unlock(&m); }
static void drain(void) { double a = now(); struct timespec t = {0, 200000}; while (__atomic_load_n(&done, __ATOMIC_SEQ_CST) < tail && now() - a < 1) nanosleep(&t, 0); }
static void crashed(int sig) { drain(); signal(sig, SIG_DFL); raise(sig); }
static int child(int n, const char *end) {
  if (mode) { static char alt[65536]; stack_t st = {0}; st.ss_sp = alt; st.ss_size = sizeof alt; sigaltstack(&st, 0);
    struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = crashed; sa.sa_flags = SA_ONSTACK; int k[] = {SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGABRT}; for (int i = 0; i < 5; i++) sigaction(k[i], &sa, 0); }
  double first = 0, worst = 0, a = now();
  for (int i = 0; i < n; i++) { char b[64]; int k = snprintf(b, 64, "line %d of the program\n", i); double x = now(); say(b, k); double y = now() - x; if (!i) first = y; if (y > worst) worst = y; }
  double per = (now() - a) / n; const char *r = getenv("REPORT"); if (r) { int f = open(r, O_WRONLY | O_APPEND | O_CREAT, 0600); char b[200]; int k = snprintf(b, 200, "first call %.1f us, slowest %.1f us, %.2f us a line, %lu dropped", first * 1e6, worst * 1e6, per * 1e6, dropped); if (write(f, b, k) < 0) {} close(f); }
  if (!strcmp(end, "crash")) *(volatile int *)8 = 1; if (!strcmp(end, "abort")) abort();
  if (!strcmp(end, "overflow")) { volatile char big[4096]; big[0] = 1; extern int deep(int); return deep(big[0]); }
  if (mode) drain(); _exit(0); }
int deep(int x) { volatile char b[4096]; b[x & 4095] = x; return deep(x + 1) + b[(x * 7) & 4095]; }
// how many of n lines arrive when the program ends in this way, over R runs; reader: 1 reads, 0 never reads
int main(int c, char **v) {
  signal(SIGPIPE, SIG_IGN); const char *ends[] = {"exit", "abort", "crash", "overflow"}; int modes = 2; (void)c; (void)v;
#ifdef __linux__
  modes = 3;
#endif
  for (int md = 0; md < modes; md++) for (int e = 0; e < 4; e++) for (int n = 1; n <= 20; n += 19) {
    int R = 100, lost = 0; double worst = 0; for (int r = 0; r < R; r++) { int p[2]; if (pipe(p)) return 1; pid_t k = fork();
      if (!k) { close(p[0]); dup2(p[1], 2); close(p[1]); mode = md; child(n, ends[e]); }
      close(p[1]); int got = 0; char b[4096]; ssize_t w; double a = now(); while ((w = read(p[0], b, sizeof b)) > 0) for (ssize_t i = 0; i < w; i++) got += b[i] == '\n'; int s; waitpid(k, &s, 0); if (now() - a > worst) worst = now() - a; close(p[0]); lost += n - got; }
    printf("mode %d  %-9s %2d lines: %4d of %4d lost, slowest run %.2f s\n", md, ends[e], n, lost, n * R, worst); fflush(stdout); }
  for (int md = 1; md < modes; md++) for (int e = 0; e < 3; e++) { int p[2]; if (pipe(p)) return 1; fcntl(p[1], F_SETFL, O_NONBLOCK); char z[512] = {0}; while (write(p[1], z, 512) > 0) {} while (write(p[1], z, 1) > 0) {} fcntl(p[1], F_SETFL, 0);
    char rep[] = "/tmp/q2repXXXXXX"; close(mkstemp(rep)); setenv("REPORT", rep, 1); double a = now(); pid_t k = fork(); if (!k) { close(p[0]); dup2(p[1], 2); close(p[1]); mode = md; child(20000, ends[e]); }
    close(p[1]); int s; waitpid(k, &s, 0); double b = now() - a; char t[300] = {0}; int f = open(rep, O_RDONLY); if (read(f, t, 299) < 0) {} close(f); unlink(rep); unsetenv("REPORT");
    printf("mode %d  full pipe nobody reads, %-6s 20000 lines: %s; ends after %.2f s\n", md, ends[e], t, b); fflush(stdout); close(p[0]); }
  return 0; }

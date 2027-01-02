// Lines handed to a helper thread through a queue: how many survive a crash,
// and what one line costs the caller.
// q MODE COUNT END: MODE 0 = queue only, 1 = queue and wait for one's own line (<= 1 s), 2 = write directly
#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>
#define CAP 8192
static char q[CAP][64]; static int len[CAP];
static unsigned long head, tail, done; static unsigned long dropped;
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t some = PTHREAD_COND_INITIALIZER, wrote = PTHREAD_COND_INITIALIZER;
static void *helper(void *a) { (void)a;
  for (;;) { char b[64]; int n;
    pthread_mutex_lock(&m); while (head == tail) pthread_cond_wait(&some, &m);
    n = len[head % CAP]; memcpy(b, q[head % CAP], n); head++; pthread_mutex_unlock(&m);
    if (write(2, b, n) < 0) {}
    pthread_mutex_lock(&m); done++; pthread_cond_broadcast(&wrote); pthread_mutex_unlock(&m); } }
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static int stuck;
static void put(const char *s, int n, int wait) {
  pthread_mutex_lock(&m);
  if (tail - head == CAP) { dropped++; pthread_mutex_unlock(&m); return; }
  memcpy(q[tail % CAP], s, n); len[tail % CAP] = n; unsigned long mine = ++tail; pthread_cond_signal(&some);
  if (wait && !stuck) { struct timespec t; clock_gettime(CLOCK_REALTIME, &t); t.tv_sec += 1;
    while (done < mine) if (pthread_cond_timedwait(&wrote, &m, &t) == ETIMEDOUT) { stuck = 1; break; } }
  pthread_mutex_unlock(&m); }
int main(int c, char **v) { (void)c; int mode = atoi(v[1]), n = atoi(v[2]); const char *end = v[3];
  pthread_t t; if (mode < 2) pthread_create(&t, 0, helper, 0);
  usleep(2000); double a = now(), worst = 0;
  for (int i = 0; i < n; i++) { char b[64]; int k = snprintf(b, 64, "line %d of the program\n", i); double x = now();
    if (mode == 2) { if (write(2, b, k) < 0) {} } else put(b, k, mode); double y = now() - x; if (y > worst) worst = y; }
  double per = (now() - a) / n;
  if (!strcmp(end, "crash")) *(volatile int *)8 = 1;
  printf("%.2f us a line, longest %.3f s, dropped %lu\n", per * 1e6, worst, dropped); fflush(stdout); _exit(0); }

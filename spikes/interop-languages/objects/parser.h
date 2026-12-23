// Stands for a Proverb package that exports `Parser` as an object, and counts
// the calls that begin while another one runs (promise 5 of foreign.caller).
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <pthread.h>
typedef struct Parser { uint64_t sum; pthread_t made; } Parser;
static atomic_int busy; static atomic_long calls, overlaps, ended_elsewhere;
static void enter(void) { if (atomic_fetch_add(&busy, 1)) atomic_fetch_add(&overlaps, 1); atomic_fetch_add(&calls, 1); }
static void leave(void) { atomic_fetch_sub(&busy, 1); }
static Parser *parser_new(void) { enter(); Parser *p = calloc(1, sizeof *p); p->made = pthread_self(); leave(); return p; }
static void parser_feed(Parser *p, const uint8_t *d, size_t n) { enter(); for (size_t i = 0; i < n; i++) p->sum = p->sum * 31 + d[i]; leave(); }
static void parser_free(Parser *p) { enter(); if (!pthread_equal(p->made, pthread_self())) atomic_fetch_add(&ended_elsewhere, 1); free(p); leave(); }

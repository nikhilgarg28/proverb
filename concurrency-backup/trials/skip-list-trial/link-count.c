// link-layouts.c, layout 0, with the number of links in each node; CHECK=1 compares it at every link.
// Lookup and insert in a skip list (LevelDB's: height 12, 1 in 4), one thread.
// LAYOUT 0: links in the node. 1: node has a pointer to its links, which lie
// right behind it in the arena. 2: a pointer per link to a malloc of 8 bytes.
#include <stdio.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>
typedef struct N N;
#if LAYOUT==0
struct N{uint64_t key;uint64_t val;uint64_t cells;_Atomic(N*) next[];};
static inline _Atomic(N*)*link_at(N*n,uint64_t i){if(CHECK&&i>=n->cells)abort();return &n->next[i];}
#define LINK(n,i) link_at(n,i)
#elif LAYOUT==1
struct N{uint64_t key;uint64_t val;_Atomic(N*)*next;};
#define LINK(n,i) (&(n)->next[i])
#else
struct N{uint64_t key;uint64_t val;_Atomic(N*)*next[];};
#define LINK(n,i) ((n)->next[i])
#endif
static char*ar;static size_t left;
static void*al(size_t n){n=(n+7)&~7ul;if(n>left){left=1<<20;ar=malloc(left);}void*p=ar;ar+=n;left-=n;return p;}
static uint64_t r=88172645463325252ull;static uint64_t rnd(){r^=r<<13;r^=r>>7;r^=r<<17;return r;}
static N*mk(uint64_t k,int h){N*n;
#if LAYOUT==0
n=al(sizeof(N)+8*h);
#elif LAYOUT==1
n=al(sizeof(N)+8*h);n->next=(void*)(n+1);
#else
n=al(sizeof(N)+8*h);for(int i=0;i<h;i++)n->next[i]=malloc(8);
#endif
n->cells=h;n->key=k;n->val=k;for(int i=0;i<h;i++)atomic_init(LINK(n,i),0);return n;}
static N*head;static int maxh=1;
static N*ge(uint64_t k,N**prev){N*x=head;int l=maxh-1;for(;;){N*n=atomic_load_explicit(LINK(x,l),memory_order_acquire);if(n&&n->key<k)x=n;else{if(prev)prev[l]=x;if(!l)return n;l--;}}}
static void ins(uint64_t k){N*p[12];ge(k,p);int h=1;while(h<12&&!(rnd()&3))h++;if(h>maxh){for(int i=maxh;i<h;i++)p[i]=head;maxh=h;}N*n=mk(k,h);for(int i=0;i<h;i++){atomic_store_explicit(LINK(n,i),atomic_load_explicit(LINK(p[i],i),memory_order_relaxed),memory_order_relaxed);atomic_store_explicit(LINK(p[i],i),n,memory_order_release);}}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
int main(int c,char**v){size_t n=atol(v[1]);head=mk(0,12);uint64_t*ks=malloc(8*n);for(size_t i=0;i<n;i++)ks[i]=rnd()|1;double a=now();for(size_t i=0;i<n;i++)ins(ks[i]);double b=now();uint64_t s=0;size_t m=300000;for(size_t i=0;i<m;i++)s+=ge(ks[(i*7919)%n],0)->val;double d=now();size_t w=0;for(N*x=atomic_load(LINK(head,0));x;x=atomic_load_explicit(LINK(x,0),memory_order_acquire))w+=x->val;double e=now();
printf("layout %d n %zu insert %.0f ns lookup %.0f ns scan %.1f ns (%lu)\n",LAYOUT,n,(b-a)/n,(d-b)/m,(e-d)/n,(s+w)&1);}

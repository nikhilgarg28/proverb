// Links of a skip-list node: MODE 0 in the node, 1 behind one pointer that is
// replaced whole (copy, change one link, publish). Old arrays are kept.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>
typedef struct N N;
#if MODE==0
struct N{uint64_t key,val;int h;_Atomic(N*) next[];};
#define GET(x,l,o) atomic_load_explicit(&(x)->next[l],o)
#else
struct N{uint64_t key,val;int h;_Atomic(N**) next;};
#define GET(x,l,o) (atomic_load_explicit(&(x)->next,o)[l])
#endif
static char*ar;static size_t left,used,old;
static void*al(size_t n){n=(n+7)&~7ul;used+=n;if(n>left){left=1<<20;ar=malloc(left);}void*p=ar;ar+=n;left-=n;return p;}
static uint64_t r=88172645463325252ull;static uint64_t rnd(){r^=r<<13;r^=r>>7;r^=r<<17;return r;}
static N*mk(uint64_t k,int h){
#if MODE==0
N*n=al(sizeof(N)+8*h);for(int i=0;i<h;i++)atomic_init(&n->next[i],0);
#else
N*n=al(sizeof(N));N**a=al(8*h);memset(a,0,8*h);atomic_init(&n->next,a);
#endif
n->key=k;n->val=k;n->h=h;return n;}
static N*head;static int maxh=1;
static N*ge(uint64_t k,N**prev){N*x=head;int l=maxh-1;for(;;){N*n=GET(x,l,memory_order_acquire);if(n&&n->key<k)x=n;else{if(prev)prev[l]=x;if(!l)return n;l--;}}}
static void ins(uint64_t k){N*p[12];ge(k,p);int h=1;while(h<12&&!(rnd()&3))h++;if(h>maxh){for(int i=maxh;i<h;i++)p[i]=head;maxh=h;}N*n=mk(k,h);
#if MODE==0
for(int i=0;i<h;i++){atomic_store_explicit(&n->next[i],GET(p[i],i,memory_order_relaxed),memory_order_relaxed);atomic_store_explicit(&p[i]->next[i],n,memory_order_release);}
#else
N**mine=n->next;for(int i=0;i<h;i++)mine[i]=GET(p[i],i,memory_order_relaxed);
for(int i=0;i<h;){N*q=p[i];N**a=al(8*q->h);memcpy(a,atomic_load_explicit(&q->next,memory_order_relaxed),8*q->h);old+=8*q->h;for(;i<h&&p[i]==q;i++)a[i]=n;atomic_store_explicit(&q->next,a,memory_order_release);}
#endif
}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
int main(int c,char**v){size_t n=atol(v[1]);head=mk(0,12);uint64_t*ks=malloc(8*n);for(size_t i=0;i<n;i++)ks[i]=rnd()|1;double a=now();for(size_t i=0;i<n;i++)ins(ks[i]);double b=now();uint64_t s=0;size_t m=300000;for(size_t i=0;i<m;i++)s+=ge(ks[(i*7919)%n],0)->val;double d=now();size_t w=0;uint64_t last=0;for(N*x=GET(head,0,memory_order_acquire);x;x=GET(x,0,memory_order_acquire)){w++;if(x->key<last)return 9;last=x->key;}double e=now();
printf("mode %d n %zu insert %.0f lookup %.0f scan %.1f ns, %zu B per entry, %zu B of it old arrays (%zu %lu)\n",MODE,n,(b-a)/n,(d-b)/m,(e-d)/n,used/n,old/n,w,s&1);}

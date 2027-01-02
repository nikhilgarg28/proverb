#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t u64; static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
typedef struct Fib{void*k;char*sp,*end;struct Fib*next;u64 rounds,sum;char block[];}Fib; typedef struct{Fib*cur,*head,*tail;u64 waits;long live;int ready;}Th;
extern void cl_go(Th*,char*,char*,u64,void*),cl_c0(void),cl_cut_done(void);
static void run(long n,u64 rounds,int ready){Th T={0};T.ready=ready;T.live=n;Fib**all=malloc(n*8);for(long i=0;i<n;i++){Fib*f=malloc(sizeof(Fib)+192);all[i]=f;f->k=cl_c0;f->sp=f->block;f->end=f->block+192;f->rounds=rounds;f->sum=0;*(void**)f->block=cl_cut_done;f->next=0;if(i)T.tail->next=f;else T.head=f;T.tail=f;}
 double s=now();Fib*f=T.head;T.head=f->next;T.cur=f;cl_go(&T,f->sp,f->end,1,f->k);double e=now()-s;u64 q=0;for(long i=0;i<n;i++)q+=all[i]->sum;printf("cranelift %s %6ld %.2f ns sum %lx\n",ready?"no wait  ":"wait+wake",n,e/(n*(double)rounds),(long)q);}
int main(){for(int i=0;i<2;i++){run(1,20000000,0);run(1000,20000,0);run(100000,100,0);run(1,50000000,1);}}

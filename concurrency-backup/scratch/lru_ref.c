#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
typedef struct N{uint64_t key,value;struct N*prev,*next;}N;
static uint64_t nx(uint64_t r){r^=r<<13;r^=r>>7;return r^(r<<17);}
__attribute__((noinline)) static uint64_t run(size_t n,uint64_t t){
 N*a=malloc(n*sizeof(N));N**tab=malloc(n*8);
 for(size_t i=0;i<n;i++){a[i]=(N){i,i,&a[i?i-1:n-1],&a[i+1==n?0:i+1]};tab[i]=&a[i];}
 N*s=tab[0];uint64_t r=88172645463325252ull,sum=0;clock_t c=clock();
 for(uint64_t j=0;j<t;j++){r=nx(r);size_t i=r&(n-1);if(i){N*x=tab[i];N*p=x->prev,*q=x->next;p->next=q;q->prev=p;N*f=s->next;s->next=x;x->prev=s;x->next=f;f->prev=x;sum+=x->value;}}
 printf("l%.2f ns\n",(clock()-c)*1000.0/t);
 return sum*31+s->prev->key;}
int main(){uint64_t a=run(1024,50000000),b=run(1048576,10000000);printf("%lu %lu\n",a&65535,b&65535);}

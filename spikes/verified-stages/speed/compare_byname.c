/* Times the proven resolver with a table by name (C from `proverb build --emit c`)
   next to `linked` and `by_name` in resolvers.rs. Both make their tables on each run.
     rustc -O -C panic=abort --crate-type staticlib resolvers.rs
     clang -O3 -w compare_byname.c libresolvers.a -lpthread -ldl -lm */
#include "byname.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
void rust_by_name(const uint32_t*,const uint32_t*,uint64_t*,uint64_t,uint64_t);
void rust_linked(const uint32_t*,const uint32_t*,uint64_t*,uint64_t*,uint64_t*,uint64_t,uint64_t);
static double now(){struct timespec a;clock_gettime(CLOCK_MONOTONIC,&a);return a.tv_sec*1e9+a.tv_nsec;}
__attribute__((noinline)) static void pv(uint32_t*k,uint32_t*m,uint64_t*o,int n,int names){uint64_t*x=calloc(names,8),*l=malloc(8*n);pv_t82 ks={.data=k,.len=n},ns={.data=m,.len=n};pv_t83 os={.data=o,.len=n},ls={.data=l,.len=n},xs={.data=x,.len=names};pv_f928(&ks,&ns,&os,&ls,&xs);free(x);free(l);}
__attribute__((noinline)) static void rl(uint32_t*k,uint32_t*m,uint64_t*o,int n,int names){uint64_t*x=calloc(names,8),*l=malloc(8*n);rust_linked(k,m,o,l,x,n,names);free(x);free(l);}
int main(){for(int names=16;names<=65536;names*=64)for(int n=1000;n<=1000000;n*=10){uint32_t*k=malloc(4*n),*m=malloc(4*n);uint64_t*o=malloc(8*n),*p=malloc(8*n);srand(1);int d=0;
 for(int i=0;i<n;i++){int r=rand()%20;k[i]=r<2&&d<50?(d++,1):r<4&&d>0?(d--,2):r<8?3:4;m[i]=rand()%names;}
 int reps=4000000/n; double bp=1e18,bn=1e18,br=1e18;
 for(int t=0;t<7;t++){double a=now();for(int q=0;q<reps;q++)pv(k,m,o,n,names);double c=now();for(int q=0;q<reps;q++)rust_by_name(k,m,p,n,names);double e=now();for(int q=0;q<reps;q++)rl(k,m,p,n,names);double f=now();if(f-e<br)br=f-e;if(e-c<bn)bn=e-c;if(c-a<bp)bp=c-a;}
 int ok=1;for(int i=0;i<n;i++)if(k[i]==4&&o[i]!=p[i])ok=0;
 printf("%d names, %d tokens: proverb %.1f the same in rust %.1f, rust with an undo list %.1f ns/token  same=%d\n",names,n,bp/reps/n,br/reps/n,bn/reps/n,ok);}}

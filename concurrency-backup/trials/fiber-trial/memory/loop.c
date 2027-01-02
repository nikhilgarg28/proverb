// What a fiber's memory costs, three ways, for the same small program.
//   CUT:   a function that may wait is cut after each such call; the return
//          address and all that outlives the call lie in the fiber's block.
//   LINKS: ordinary calls on one shared stack; what outlives a call lies in the
//          block, and a wait copies each frame's (saved rbp, return address).
//   STACK: a stack for each fiber.
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
typedef uint64_t u64;
#define NI __attribute__((noinline))
#define PN 
#define TAIL __attribute__((musttail)) return
#define unlikely(x) __builtin_expect(!!(x),0)
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static long rss(){long a,b;FILE*f=fopen("/proc/self/statm","r");if(fscanf(f,"%ld %ld",&a,&b)!=2)b=0;fclose(f);return b*4096;}

// ---------- CUT
typedef struct Th Th; typedef struct Fib Fib;
typedef struct S S; typedef S (*K)(Th*,char*,char*,u64); struct S{K k;char*sp;};           // thread, block pointer, block end, result
struct Fib{ K k; char*sp; char*end; Fib*next; u64 rounds, sum; char block[]; };
struct Th{ char*end; u64 val; Fib*cur; Fib*head,*tail; u64 waits; long live; int ready; void*back[5]; u64 grown; };
#define FR(n) typedef struct
static S cut_done(Th*t,char*sp,char*end,u64 r){ (void)sp;(void)end;(void)r; t->live--; 
  Fib*f=t->head; if(!f) return (S){0,0};   // every step was a tail call, so this returns to cut_run
  t->head=f->next; t->cur=f; { char*sp_=f->sp; t->end=f->end; t->val=1; return (S){f->k,sp_}; }}
typedef struct{K ret; u64 a,b,c;} F3; typedef struct{K ret; u64 a,b,c;} F2; typedef struct{K ret; u64 a,b; char buf[64];} F1; typedef struct{K ret; u64 i;} F0;
typedef struct{K ret; char*end; char*mem;} Grow;
// room for a frame at sp, or a further block whose first frame gives it back
#define ROOM(T,self,arg) if(unlikely((size_t)(end-sp)<sizeof(T)+8)){ size_t z=1024; char*m=malloc(z); t->grown++; \
   Grow*g=(Grow*)m; g->mem=m; g->end=end; *(char**)(g+1)=sp; char*n=m+sizeof(Grow)+8; *(K*)n=shrink2; { char*sp_=n; t->end=m+z; t->val=arg; return (S){self,sp_}; }}
static S shrink2(Th*t,char*sp,char*end,u64 r){ char*m=sp-sizeof(Grow)-8; Grow*g=(Grow*)m; char*old=*(char**)(g+1); end=g->end; free(m); { char*sp_=old; t->end=end; t->val=r; return (S){(*(K*)old),sp_}; }}
static NI S cut_wait(Th*t,char*sp,char*end,u64 v){          // a wait: gives v back when woken
  if(t->ready) { char*sp_=sp; t->end=end; t->val=v; return (S){(*(K*)sp),sp_}; }
  Fib*f=t->cur; f->sp=sp; f->k=*(K*)sp; f->end=end; f->sum+=v; f->next=0; if(t->head) t->tail->next=f; else t->head=f; t->tail=f; t->waits++;
  Fib*n=t->head; t->head=n->next; t->cur=n; { char*sp_=n->sp; t->end=n->end; t->val=1; return (S){n->k,sp_}; }}
static NI S c3b(Th*t,char*sp,char*end,u64 r){ F3*f=(F3*)(sp-sizeof(F3)); (void)r; u64 x=f->a+f->b+f->c; { char*sp_=(char*)f; t->end=end; t->val=x; return (S){f->ret,sp_}; }}
static NI S c3(Th*t,char*sp,char*end,u64 v){ ROOM(F3,c3,v) F3*f=(F3*)sp; f->a=v; f->b=v^5; f->c=v+7; sp+=sizeof(F3); *(K*)sp=c3b; { char*sp_=sp; t->end=end; t->val=v; return (S){cut_wait,sp_}; }}
static NI S c2b(Th*t,char*sp,char*end,u64 r){ F2*f=(F2*)(sp-sizeof(F2)); u64 x=f->a+f->b*r+f->c; { char*sp_=(char*)f; t->end=end; t->val=x; return (S){f->ret,sp_}; }}
static NI S c2(Th*t,char*sp,char*end,u64 v){ ROOM(F2,c2,v) F2*f=(F2*)sp; f->a=v; f->b=v^3; f->c=v+1; sp+=sizeof(F2); *(K*)sp=c2b; { char*sp_=sp; t->end=end; t->val=v*3; return (S){c3,sp_}; }}
static NI S c1b(Th*t,char*sp,char*end,u64 r){ F1*f=(F1*)(sp-sizeof(F1)); u64 x=f->a+f->b*r+f->buf[r&63]; { char*sp_=(char*)f; t->end=end; t->val=x; return (S){f->ret,sp_}; }}
static NI S c1(Th*t,char*sp,char*end,u64 v){ ROOM(F1,c1,v) F1*f=(F1*)sp; f->a=v; f->b=v^9; memset(f->buf,(int)v,64); __asm__ volatile("":: "r"(f->buf):"memory"); sp+=sizeof(F1); *(K*)sp=c1b; { char*sp_=sp; t->end=end; t->val=v+2; return (S){c2,sp_}; }}
static NI S c0b(Th*t,char*sp,char*end,u64 r){ F0*f=(F0*)(sp-sizeof(F0)); if(--f->i==0){ t->cur->sum+=r; { char*sp_=(char*)f; t->end=end; t->val=r; return (S){f->ret,sp_}; }} *(K*)sp=c0b; { char*sp_=sp; t->end=end; t->val=r; return (S){c1,sp_}; }}
static NI S c0(Th*t,char*sp,char*end,u64 v){ F0*f=(F0*)sp; f->i=t->cur->rounds; sp+=sizeof(F0); *(K*)sp=c0b; { char*sp_=sp; t->end=end; t->val=v; return (S){c1,sp_}; }}
static u64 cut_run(long n,u64 rounds,int ready,size_t block,double*ns,double*mem,u64*grown){
  static Th T; Th*volatile t=&T; memset(&T,0,sizeof T); T.ready=ready; T.live=n; long r0=rss(); Fib**all=malloc(n*sizeof*all); long r1=rss();
  for(long i=0;i<n;i++){Fib*f=malloc(sizeof(Fib)+block); all[i]=f; f->k=c0; f->sp=f->block; f->end=f->block+block; f->rounds=rounds; f->sum=0; *(K*)f->block=cut_done; f->next=0; if(i)T.tail->next=f; else T.head=f; T.tail=f;}
  (void)r0; volatile double s=now(); { Fib*f=T.head; T.head=f->next; T.cur=f; T.end=f->end; T.val=1; S n={f->k,f->sp}; while(n.k) n=n.k(t,n.sp,T.end,T.val);} 
  *ns=(now()-s)/(double)(n*rounds); *mem=(double)(rss()-r1)/n; u64 q=0; for(long i=0;i<n;i++){q+=all[i]->sum; free(all[i]);} free(all); *grown=T.grown; return q;}

int main(int c,char**v){ setvbuf(stdout,0,_IONBF,0); long ns[]={1,1000,100000}; double t,m; u64 g=0,q; (void)c;(void)v;
  for(int rep=0;rep<2;rep++) for(int i=0;i<3;i++){ long n=ns[i]; u64 r=20000000/n/(i==2?2:1); 
    q=cut_run(n,r,0,192,&t,&m,&g); printf("wait+wake %6ld  loop  %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);
#if 0
    q=links_run(n,r,0,272,&t,&m); printf("wait+wake %6ld  links %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);
    if(n<100000||1){ q=stack_run(n,r,0,8192,&t,&m); printf("wait+wake %6ld  stack %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);}
#endif
  }
  for(int rep=0;rep<3;rep++){ u64 r=50000000; q=cut_run(1,r,1,192,&t,&m,&g); printf("no wait: cut %.2f ns sum %lx, ",t,(long)q); q=cut_run(1,r,1,96,&t,&m,&g); printf("cut, block grows each time (%lu) %.2f ns sum %lx, ",(unsigned long)g,t,(long)q);
#if 0
    q=links_run(1,r,1,256,&t,&m); printf("links %.2f ns sum %lx, ",t,(long)q); q=stack_run(1,r,1,8192,&t,&m); printf("ordinary calls %.2f ns sum %lx",t,(long)q);
#endif
    printf("\n"); }
}

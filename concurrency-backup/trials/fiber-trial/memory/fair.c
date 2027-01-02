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
#define PN __attribute__((preserve_none))
#define TAIL __attribute__((musttail)) return
#define unlikely(x) __builtin_expect(!!(x),0)
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static long rss(){long a,b;FILE*f=fopen("/proc/self/statm","r");if(fscanf(f,"%ld %ld",&a,&b)!=2)b=0;fclose(f);return b*4096;}

// ---------- CUT
typedef struct Th Th; typedef struct Fib Fib;
typedef PN void (*K)(Th*,char*,char*,u64);           // thread, block pointer, block end, result
struct Fib{ K k; char*sp; char*end; Fib*next; u64 rounds, sum; char block[]; };
struct Th{ Fib*cur; Fib*head,*tail; u64 waits; long live; int ready; void*back[5]; u64 grown; };
#define FR(n) typedef struct
static PN void cut_done(Th*t,char*sp,char*end,u64 r){ (void)sp;(void)end;(void)r; t->live--; 
  Fib*f=t->head; if(!f) return;   // every step was a tail call, so this returns to cut_run
  t->head=f->next; t->cur=f; TAIL f->k(t,f->sp,f->end,1);}
typedef struct{K ret; u64 a,b,c;} F3; typedef struct{K ret; u64 a,b,c;} F2; typedef struct{K ret; u64 a,b; char buf[64];} F1; typedef struct{K ret; u64 i;} F0;
typedef struct{K ret; char*end; char*mem;} Grow;
// room for a frame at sp, or a further block whose first frame gives it back
#define ROOM(T,self,arg) if(unlikely((size_t)(end-sp)<sizeof(T)+8)){ size_t z=1024; char*m=malloc(z); t->grown++; \
   Grow*g=(Grow*)m; g->mem=m; g->end=end; *(char**)(g+1)=sp; char*n=m+sizeof(Grow)+8; *(K*)n=shrink2; TAIL self(t,n,m+z,arg);}
static PN void shrink2(Th*t,char*sp,char*end,u64 r){ char*m=sp-sizeof(Grow)-8; Grow*g=(Grow*)m; char*old=*(char**)(g+1); end=g->end; free(m); TAIL (*(K*)old)(t,old,end,r);}
static PN NI void cut_wait(Th*t,char*sp,char*end,u64 v){          // a wait: gives v back when woken
  if(t->ready) TAIL (*(K*)sp)(t,sp,end,v);
  Fib*f=t->cur; f->sp=sp; f->k=*(K*)sp; f->end=end; f->sum+=v; f->next=0; if(t->head) t->tail->next=f; else t->head=f; t->tail=f; t->waits++;
  Fib*n=t->head; t->head=n->next; t->cur=n; TAIL n->k(t,n->sp,n->end,1);}
static PN NI void c3b(Th*t,char*sp,char*end,u64 r){ F3*f=(F3*)(sp-sizeof(F3)); (void)r; u64 x=f->a+f->b+f->c; TAIL f->ret(t,(char*)f,end,x);}
static PN NI void c3(Th*t,char*sp,char*end,u64 v){ ROOM(F3,c3,v) F3*f=(F3*)sp; f->a=v; f->b=v^5; f->c=v+7; sp+=sizeof(F3); *(K*)sp=c3b; TAIL cut_wait(t,sp,end,v);}
static PN NI void c2b(Th*t,char*sp,char*end,u64 r){ F2*f=(F2*)(sp-sizeof(F2)); u64 x=f->a+f->b*r+f->c; TAIL f->ret(t,(char*)f,end,x);}
static PN NI void c2(Th*t,char*sp,char*end,u64 v){ ROOM(F2,c2,v) F2*f=(F2*)sp; f->a=v; f->b=v^3; f->c=v+1; sp+=sizeof(F2); *(K*)sp=c2b; TAIL c3(t,sp,end,v*3);}
static PN NI void c1b(Th*t,char*sp,char*end,u64 r){ F1*f=(F1*)(sp-sizeof(F1)); u64 x=f->a+f->b*r+f->buf[r&63]; TAIL f->ret(t,(char*)f,end,x);}
static PN NI void c1(Th*t,char*sp,char*end,u64 v){ ROOM(F1,c1,v) F1*f=(F1*)sp; f->a=v; f->b=v^9; memset(f->buf,(int)v,64); __asm__ volatile("":: "r"(f->buf):"memory"); sp+=sizeof(F1); *(K*)sp=c1b; TAIL c2(t,sp,end,v+2);}
static PN NI void c0b(Th*t,char*sp,char*end,u64 r){ F0*f=(F0*)(sp-sizeof(F0)); if(--f->i==0){ t->cur->sum+=r; TAIL f->ret(t,(char*)f,end,r);} *(K*)sp=c0b; TAIL c1(t,sp,end,r);}
static PN NI void c0(Th*t,char*sp,char*end,u64 v){ F0*f=(F0*)sp; f->i=t->cur->rounds; sp+=sizeof(F0); *(K*)sp=c0b; TAIL c1(t,sp,end,v);}
static u64 cut_run(long n,u64 rounds,int ready,size_t block,double*ns,double*mem,u64*grown){
  static Th T; Th*volatile t=&T; memset(&T,0,sizeof T); T.ready=ready; T.live=n; long r0=rss(); Fib**all=malloc(n*sizeof*all); long r1=rss();
  for(long i=0;i<n;i++){Fib*f=malloc(sizeof(Fib)+block); all[i]=f; f->k=c0; f->sp=f->block; f->end=f->block+block; f->rounds=rounds; f->sum=0; *(K*)f->block=cut_done; f->next=0; if(i)T.tail->next=f; else T.head=f; T.tail=f;}
  (void)r0; volatile double s=now(); { Fib*f=T.head; T.head=f->next; T.cur=f; f->k(t,f->sp,f->end,1);} 
  *ns=(now()-s)/(double)(n*rounds); *mem=(double)(rss()-r1)/n; u64 q=0; for(long i=0;i<n;i++){q+=all[i]->sum; free(all[i]);} free(all); *grown=T.grown; return q;}

// ---------- LINKS (x86-64)
#ifdef __x86_64__
typedef struct{u64 a,b,c;} G3; typedef struct{u64 a,b,c;} G2; typedef struct{u64 a,b; char buf[64];} G1; typedef struct{u64 i;} G0; static u64 maxused;
typedef struct LF LF; struct LF{ char*rec; void*rsp; u64 nlinks; LF*next; u64 rounds,sum; char block[]; };
static struct{ LF*cur,*head,*tail; char*rec; int ready; void*back; u64 waits; long live; char*top;} L;
#define FORGET __asm__ volatile("":::"memory","rax","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15")
// links go below: block end side; copied from the shared stack
__attribute__((used)) static void*l_park(u64*rbp,void*rsp){ LF*f=L.cur; f->rec=L.rec; f->rsp=rsp; u64*out=(u64*)L.rec; u64 n=0; u64*p=rbp;
  while((char*)p<L.top){ out[2*n]=p[0]; out[2*n+1]=p[1]; n++; p=(u64*)p[0]; } f->nlinks=n; { u64 u=(char*)(out+2*n)-f->block; if(u>maxused) maxused=u; } f->next=0; if(L.head) L.tail->next=f; else L.head=f; L.tail=f; L.waits++;
  LF*g=L.head; L.head=g->next; L.cur=g; L.rec=g->rec; return g;}
__attribute__((used)) static void*l_unpark(LF*g){ u64*p=(u64*)g->rsp; u64*in=(u64*)g->rec; void*r=p; for(u64 i=0;i<g->nlinks;i++){p[0]=in[2*i]; p[1]=in[2*i+1]; p=(u64*)p[0];} return r;}
extern PN void l_switch(void); extern void l_start(void*);
__asm__(".text\nl_switch:\n push %rbp\n mov %rsp,%rbp\n mov %rbp,%rdi\n mov %rsp,%rsi\n lea -1024(%rsp),%rsp\n and $-16,%rsp\n call l_park\n"
 "l_go:\n mov %rax,%rdi\n mov lstk(%rip),%rsp\n cmpq $0,16(%rdi)\n je 1f\n call l_unpark\n mov %rax,%rsp\n pop %rbp\n ret\n"
 "1: mov ltop(%rip),%rsp\n mov %rsp,%rbp\n call l_entry\n"
 "l_first:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp,lhome(%rip)\n mov %rdi,%rax\n jmp l_go\n"
 "l_end:\n mov lhome(%rip),%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
char*lstk,*ltop,*lhome; extern void l_first(void*); extern void l_end(void); extern void l_go(void);
static PN NI void l_wait(u64 v){ if(L.ready) return; L.cur->sum+=v; l_switch(); FORGET;}
static PN NI u64 l3(u64 v){ G3*f=(G3*)L.rec; f->a=v; f->b=v^5; f->c=v+7; L.rec=(char*)(f+1); l_wait(v); FORGET; f=(G3*)L.rec-1; L.rec=(char*)f; return f->a+f->b+f->c;}
static PN NI u64 l2(u64 v){ G2*f=(G2*)L.rec; f->a=v; f->b=v^3; f->c=v+1; L.rec=(char*)(f+1); u64 r=l3(v*3); __asm__ volatile("":"+a"(r)::"memory","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"); f=(G2*)L.rec-1; L.rec=(char*)f; return f->a+f->b*r+f->c;}
static PN NI u64 l1(u64 v){ G1*f=(G1*)L.rec; f->a=v; f->b=v^9; memset(f->buf,(int)v,64); __asm__ volatile("":: "r"(f->buf):"memory"); L.rec=(char*)(f+1); u64 r=l2(v+2); __asm__ volatile("":"+a"(r)::"memory","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"); f=(G1*)L.rec-1; L.rec=(char*)f; return f->a+f->b*r+f->buf[r&63];}
__attribute__((used)) NI void l_entry(void){ G0*f=(G0*)L.rec; f->i=L.cur->rounds; L.rec=(char*)(f+1); u64 r=1; for(;;){ r=l1(r); __asm__ volatile("":"+a"(r)::"memory","rbx","rcx","rdx","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"); f=(G0*)L.rec-1; if(--f->i==0)break;} L.cur->sum+=r;
  LF*g=L.head; if(!g){ l_end_c: __asm__ volatile("jmp l_end"); __builtin_unreachable();} L.head=g->next; L.cur=g; L.rec=g->rec; __asm__ volatile("jmp l_go"::"a"(g)); __builtin_unreachable();}
static u64 links_run(long n,u64 rounds,int ready,size_t block,double*ns,double*mem){ memset(&L,0,sizeof L); L.ready=ready; char*s=mmap(0,1<<16,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); L.top=ltop=s+(1<<15); lstk=s+(1<<16); ltop=(char*)((u64)ltop&~15ul); L.top=ltop;
  LF**all=malloc(n*sizeof*all); long r1=rss(); for(long i=0;i<n;i++){LF*f=malloc(sizeof(LF)+block); all[i]=f; f->rec=f->block; f->rsp=0; f->nlinks=0; f->rounds=rounds; f->sum=0; f->next=0; if(i)L.tail->next=f; else L.head=f; L.tail=f;}
  LF*f=L.head; L.head=f->next; L.cur=f; L.rec=f->rec; double t=now(); l_first(f); *ns=(now()-t)/(double)(n*rounds); *mem=(double)(rss()-r1)/n; u64 q=0; for(long i=0;i<n;i++){q+=all[i]->sum; free(all[i]);} free(all); return q;}

// ---------- STACK
typedef struct SF SF; struct SF{ void*sp; SF*next; u64 rounds,sum; char*mem;}; static struct{SF*cur,*head,*tail;int ready;void*home;} S;
extern void s_swap(void**from,void*to);
__asm__(".text\ns_swap:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp,(%rdi)\n mov %rsi,%rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");
static NI void s_wait(u64 v){ if(S.ready) return; SF*f=S.cur; f->sum+=v; f->next=0; if(S.head) S.tail->next=f; else S.head=f; S.tail=f; SF*g=S.head; S.head=g->next; S.cur=g; if(g!=f) s_swap(&f->sp,g->sp);}
static NI u64 s3(u64 v){ u64 a=v,b=v^5,c=v+7; s_wait(v); return a+b+c;}
static NI u64 s2(u64 v){ u64 a=v,b=v^3,c=v+1; u64 r=s3(v*3); return a+b*r+c;}
static NI u64 s1(u64 v){ u64 a=v,b=v^9; char buf[64]; memset(buf,(int)v,64); __asm__ volatile("":: "r"(buf):"memory"); u64 r=s2(v+2); return a+b*r+buf[r&63];}
static void s_entry(void){ u64 r=1; for(u64 i=S.cur->rounds;i;i--) r=s1(r); S.cur->sum+=r; void*d; SF*g=S.head; if(!g) s_swap(&d,S.home); S.head=g->next; S.cur=g; s_swap(&d,g->sp);}
static u64 stack_run(long n,u64 rounds,int ready,size_t z,double*ns,double*mem){ memset(&S,0,sizeof S); S.ready=ready; SF**all=malloc(n*sizeof*all); long r1=rss(); char*m=mmap(0,n*z,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
  for(long i=0;i<n;i++){SF*f=malloc(sizeof(SF)); all[i]=f; u64*p=(u64*)(m+(i+1)*z); p-=1; *--p=(u64)s_entry; p-=6; f->sp=p; f->rounds=rounds; f->sum=0; f->next=0; if(i)S.tail->next=f; else S.head=f; S.tail=f;}
  SF*f=S.head; S.head=f->next; S.cur=f; double t=now(); s_swap(&S.home,f->sp); *ns=(now()-t)/(double)(n*rounds); *mem=(double)(rss()-r1)/n; u64 q=0; for(long i=0;i<n;i++){q+=all[i]->sum; free(all[i]);} munmap(m,n*z); free(all); return q;}
#endif
static void rep(void){printf("links used %lu\n",(unsigned long)maxused);}
int main(int c,char**v){ atexit(rep); setvbuf(stdout,0,_IONBF,0); long ns[]={1,1000,100000}; double t,m; u64 g=0,q; (void)c;(void)v;
  for(int rep=0;rep<2;rep++) for(int i=0;i<3;i++){ long n=ns[i]; u64 r=20000000/n/(i==2?2:1); 
    q=cut_run(n,r,0,176,&t,&m,&g); printf("wait+wake %6ld  cut   %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);
#ifdef __x86_64__
    q=links_run(n,r,0,BL,&t,&m); printf("wait+wake %6ld  links %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);
    if(n<100000||1){ q=stack_run(n,r,0,8192,&t,&m); printf("wait+wake %6ld  stack %6.1f ns %6.0f B  sum %lx\n",n,t,m,(long)q);}
#endif
  }
  for(int rep=0;rep<3;rep++){ u64 r=50000000; q=cut_run(1,r,1,192,&t,&m,&g); printf("no wait: cut %.2f ns sum %lx, ",t,(long)q); q=cut_run(1,r,1,96,&t,&m,&g); printf("cut, block grows each time (%lu) %.2f ns sum %lx, ",(unsigned long)g,t,(long)q);
#ifdef __x86_64__
    q=links_run(1,r,1,256,&t,&m); printf("links %.2f ns sum %lx, ",t,(long)q); q=stack_run(1,r,1,8192,&t,&m); printf("ordinary calls %.2f ns sum %lx",t,(long)q);
#endif
    printf("\n"); }
}

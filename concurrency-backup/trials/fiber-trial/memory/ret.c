// How well a CPU predicts returns that are indirect jumps: recursion of an
// irregular shape, and one small function called from 64 places in random order.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t u64;
#define NI __attribute__((noinline))
#define PN __attribute__((preserve_none))
#define TAIL __attribute__((musttail)) return
#define unlikely(x) __builtin_expect(!!(x),0)
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
typedef struct Th{int ready;u64 out;}Th; typedef PN void (*K)(Th*,char*,char*,u64);
static PN void done(Th*t,char*sp,char*end,u64 r){(void)sp;(void)end;t->out=r;}
static PN NI void w(Th*t,char*sp,char*end,u64 v){ if(unlikely(!t->ready))abort(); TAIL (*(K*)sp)(t,sp,end,v);}
static NI u64 ow(u64 v,Th*t){ if(unlikely(!t->ready))abort(); return v;}
typedef struct N{struct N*l,*r;u64 v;}N;
typedef struct{K ret;N*n;u64 a;}FT;
static PN NI void walk(Th*t,char*sp,char*end,u64 n);
static PN NI void walk3(Th*t,char*sp,char*end,u64 r){FT*f=(FT*)(sp-sizeof(FT)); u64 x=f->a*3+r+f->n->v; TAIL f->ret(t,(char*)f,end,x);}
static PN NI void walk2(Th*t,char*sp,char*end,u64 r){FT*f=(FT*)(sp-sizeof(FT)); f->a=r; *(K*)sp=walk3; TAIL walk(t,sp,end,(u64)f->n->r);}
static PN NI void walk(Th*t,char*sp,char*end,u64 p){N*n=(N*)p; if(!n) TAIL w(t,sp,end,1); if(unlikely((size_t)(end-sp)<sizeof(FT)+8))abort(); FT*f=(FT*)sp; f->n=n; sp+=sizeof(FT); *(K*)sp=walk2; TAIL walk(t,sp,end,(u64)n->l);}
static NI u64 owalk(N*n,Th*t){ if(!n) return ow(1,t); u64 a=owalk(n->l,t); return a*3+owalk(n->r,t)+n->v;}
static u64 seed=88172645463325252ull; static u64 rnd(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static N*build(long n){ if(n==0)return 0; N*x=malloc(sizeof*x); long l=rnd()%n; x->v=rnd()&15; x->l=build(l); x->r=build(n-1-l); return x;}
// 64 call sites
typedef struct{K ret;u64 i,s;const unsigned char*o;}FS;
static PN NI void small(Th*t,char*sp,char*end,u64 v){ if(unlikely((size_t)(end-sp)<64))abort(); TAIL w(t,sp,end,v*5+1);}
static NI u64 osmall(u64 v,Th*t){ if(unlikely(!t))abort(); return ow(v*5+1,t)+0;}
#define X8(m,b) m(b) m(b+1) m(b+2) m(b+3) m(b+4) m(b+5) m(b+6) m(b+7)
#define X64(m) X8(m,0) X8(m,8) X8(m,16) X8(m,24) X8(m,32) X8(m,40) X8(m,48) X8(m,56)
static PN NI void next(Th*t,char*sp,char*end,u64 r);
static PN NI void r0(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+0; TAIL next(t,sp,end,0);}
static PN NI void r1(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+1; TAIL next(t,sp,end,0);}
static PN NI void r2(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+2; TAIL next(t,sp,end,0);}
static PN NI void r3(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+3; TAIL next(t,sp,end,0);}
static PN NI void r4(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+4; TAIL next(t,sp,end,0);}
static PN NI void r5(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+5; TAIL next(t,sp,end,0);}
static PN NI void r6(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+6; TAIL next(t,sp,end,0);}
static PN NI void r7(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+7; TAIL next(t,sp,end,0);}
static PN NI void r8(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+8; TAIL next(t,sp,end,0);}
static PN NI void r9(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+9; TAIL next(t,sp,end,0);}
static PN NI void r10(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+10; TAIL next(t,sp,end,0);}
static PN NI void r11(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+11; TAIL next(t,sp,end,0);}
static PN NI void r12(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+12; TAIL next(t,sp,end,0);}
static PN NI void r13(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+13; TAIL next(t,sp,end,0);}
static PN NI void r14(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+14; TAIL next(t,sp,end,0);}
static PN NI void r15(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+15; TAIL next(t,sp,end,0);}
static PN NI void r16(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+16; TAIL next(t,sp,end,0);}
static PN NI void r17(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+17; TAIL next(t,sp,end,0);}
static PN NI void r18(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+18; TAIL next(t,sp,end,0);}
static PN NI void r19(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+19; TAIL next(t,sp,end,0);}
static PN NI void r20(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+20; TAIL next(t,sp,end,0);}
static PN NI void r21(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+21; TAIL next(t,sp,end,0);}
static PN NI void r22(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+22; TAIL next(t,sp,end,0);}
static PN NI void r23(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+23; TAIL next(t,sp,end,0);}
static PN NI void r24(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+24; TAIL next(t,sp,end,0);}
static PN NI void r25(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+25; TAIL next(t,sp,end,0);}
static PN NI void r26(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+26; TAIL next(t,sp,end,0);}
static PN NI void r27(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+27; TAIL next(t,sp,end,0);}
static PN NI void r28(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+28; TAIL next(t,sp,end,0);}
static PN NI void r29(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+29; TAIL next(t,sp,end,0);}
static PN NI void r30(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+30; TAIL next(t,sp,end,0);}
static PN NI void r31(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+31; TAIL next(t,sp,end,0);}
static PN NI void r32(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+32; TAIL next(t,sp,end,0);}
static PN NI void r33(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+33; TAIL next(t,sp,end,0);}
static PN NI void r34(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+34; TAIL next(t,sp,end,0);}
static PN NI void r35(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+35; TAIL next(t,sp,end,0);}
static PN NI void r36(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+36; TAIL next(t,sp,end,0);}
static PN NI void r37(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+37; TAIL next(t,sp,end,0);}
static PN NI void r38(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+38; TAIL next(t,sp,end,0);}
static PN NI void r39(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+39; TAIL next(t,sp,end,0);}
static PN NI void r40(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+40; TAIL next(t,sp,end,0);}
static PN NI void r41(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+41; TAIL next(t,sp,end,0);}
static PN NI void r42(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+42; TAIL next(t,sp,end,0);}
static PN NI void r43(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+43; TAIL next(t,sp,end,0);}
static PN NI void r44(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+44; TAIL next(t,sp,end,0);}
static PN NI void r45(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+45; TAIL next(t,sp,end,0);}
static PN NI void r46(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+46; TAIL next(t,sp,end,0);}
static PN NI void r47(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+47; TAIL next(t,sp,end,0);}
static PN NI void r48(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+48; TAIL next(t,sp,end,0);}
static PN NI void r49(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+49; TAIL next(t,sp,end,0);}
static PN NI void r50(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+50; TAIL next(t,sp,end,0);}
static PN NI void r51(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+51; TAIL next(t,sp,end,0);}
static PN NI void r52(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+52; TAIL next(t,sp,end,0);}
static PN NI void r53(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+53; TAIL next(t,sp,end,0);}
static PN NI void r54(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+54; TAIL next(t,sp,end,0);}
static PN NI void r55(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+55; TAIL next(t,sp,end,0);}
static PN NI void r56(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+56; TAIL next(t,sp,end,0);}
static PN NI void r57(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+57; TAIL next(t,sp,end,0);}
static PN NI void r58(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+58; TAIL next(t,sp,end,0);}
static PN NI void r59(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+59; TAIL next(t,sp,end,0);}
static PN NI void r60(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+60; TAIL next(t,sp,end,0);}
static PN NI void r61(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+61; TAIL next(t,sp,end,0);}
static PN NI void r62(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+62; TAIL next(t,sp,end,0);}
static PN NI void r63(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); f->s=f->s*3+r+63; TAIL next(t,sp,end,0);}
static const K rs[64]={r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63};
static PN NI void next(Th*t,char*sp,char*end,u64 r){FS*f=(FS*)(sp-sizeof(FS)); (void)r; if(f->i==0){u64 x=f->s; TAIL f->ret(t,(char*)f,end,x);} f->i--; switch(f->o[f->i]){
case 0: *(K*)sp=r0; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+0);
case 1: *(K*)sp=r1; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+1);
case 2: *(K*)sp=r2; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+2);
case 3: *(K*)sp=r3; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+3);
case 4: *(K*)sp=r4; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+4);
case 5: *(K*)sp=r5; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+5);
case 6: *(K*)sp=r6; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+6);
case 7: *(K*)sp=r7; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+7);
case 8: *(K*)sp=r8; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+8);
case 9: *(K*)sp=r9; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+9);
case 10: *(K*)sp=r10; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+10);
case 11: *(K*)sp=r11; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+11);
case 12: *(K*)sp=r12; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+12);
case 13: *(K*)sp=r13; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+13);
case 14: *(K*)sp=r14; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+14);
case 15: *(K*)sp=r15; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+15);
case 16: *(K*)sp=r16; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+16);
case 17: *(K*)sp=r17; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+17);
case 18: *(K*)sp=r18; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+18);
case 19: *(K*)sp=r19; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+19);
case 20: *(K*)sp=r20; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+20);
case 21: *(K*)sp=r21; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+21);
case 22: *(K*)sp=r22; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+22);
case 23: *(K*)sp=r23; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+23);
case 24: *(K*)sp=r24; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+24);
case 25: *(K*)sp=r25; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+25);
case 26: *(K*)sp=r26; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+26);
case 27: *(K*)sp=r27; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+27);
case 28: *(K*)sp=r28; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+28);
case 29: *(K*)sp=r29; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+29);
case 30: *(K*)sp=r30; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+30);
case 31: *(K*)sp=r31; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+31);
case 32: *(K*)sp=r32; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+32);
case 33: *(K*)sp=r33; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+33);
case 34: *(K*)sp=r34; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+34);
case 35: *(K*)sp=r35; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+35);
case 36: *(K*)sp=r36; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+36);
case 37: *(K*)sp=r37; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+37);
case 38: *(K*)sp=r38; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+38);
case 39: *(K*)sp=r39; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+39);
case 40: *(K*)sp=r40; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+40);
case 41: *(K*)sp=r41; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+41);
case 42: *(K*)sp=r42; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+42);
case 43: *(K*)sp=r43; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+43);
case 44: *(K*)sp=r44; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+44);
case 45: *(K*)sp=r45; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+45);
case 46: *(K*)sp=r46; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+46);
case 47: *(K*)sp=r47; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+47);
case 48: *(K*)sp=r48; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+48);
case 49: *(K*)sp=r49; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+49);
case 50: *(K*)sp=r50; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+50);
case 51: *(K*)sp=r51; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+51);
case 52: *(K*)sp=r52; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+52);
case 53: *(K*)sp=r53; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+53);
case 54: *(K*)sp=r54; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+54);
case 55: *(K*)sp=r55; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+55);
case 56: *(K*)sp=r56; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+56);
case 57: *(K*)sp=r57; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+57);
case 58: *(K*)sp=r58; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+58);
case 59: *(K*)sp=r59; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+59);
case 60: *(K*)sp=r60; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+60);
case 61: *(K*)sp=r61; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+61);
case 62: *(K*)sp=r62; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+62);
case 63: *(K*)sp=r63; __asm__ volatile("":::); TAIL small(t,sp,end,f->s+63);
} __builtin_unreachable();}
static NI u64 osites(const unsigned char*o,u64 i,Th*t){u64 s=0; while(i){i--; switch(o[i]){
case 0: s=s*3+osmall(s+0,t)+0; __asm__ volatile("#0":"+r"(s)); break;
case 1: s=s*3+osmall(s+1,t)+1; __asm__ volatile("#1":"+r"(s)); break;
case 2: s=s*3+osmall(s+2,t)+2; __asm__ volatile("#2":"+r"(s)); break;
case 3: s=s*3+osmall(s+3,t)+3; __asm__ volatile("#3":"+r"(s)); break;
case 4: s=s*3+osmall(s+4,t)+4; __asm__ volatile("#4":"+r"(s)); break;
case 5: s=s*3+osmall(s+5,t)+5; __asm__ volatile("#5":"+r"(s)); break;
case 6: s=s*3+osmall(s+6,t)+6; __asm__ volatile("#6":"+r"(s)); break;
case 7: s=s*3+osmall(s+7,t)+7; __asm__ volatile("#7":"+r"(s)); break;
case 8: s=s*3+osmall(s+8,t)+8; __asm__ volatile("#8":"+r"(s)); break;
case 9: s=s*3+osmall(s+9,t)+9; __asm__ volatile("#9":"+r"(s)); break;
case 10: s=s*3+osmall(s+10,t)+10; __asm__ volatile("#10":"+r"(s)); break;
case 11: s=s*3+osmall(s+11,t)+11; __asm__ volatile("#11":"+r"(s)); break;
case 12: s=s*3+osmall(s+12,t)+12; __asm__ volatile("#12":"+r"(s)); break;
case 13: s=s*3+osmall(s+13,t)+13; __asm__ volatile("#13":"+r"(s)); break;
case 14: s=s*3+osmall(s+14,t)+14; __asm__ volatile("#14":"+r"(s)); break;
case 15: s=s*3+osmall(s+15,t)+15; __asm__ volatile("#15":"+r"(s)); break;
case 16: s=s*3+osmall(s+16,t)+16; __asm__ volatile("#16":"+r"(s)); break;
case 17: s=s*3+osmall(s+17,t)+17; __asm__ volatile("#17":"+r"(s)); break;
case 18: s=s*3+osmall(s+18,t)+18; __asm__ volatile("#18":"+r"(s)); break;
case 19: s=s*3+osmall(s+19,t)+19; __asm__ volatile("#19":"+r"(s)); break;
case 20: s=s*3+osmall(s+20,t)+20; __asm__ volatile("#20":"+r"(s)); break;
case 21: s=s*3+osmall(s+21,t)+21; __asm__ volatile("#21":"+r"(s)); break;
case 22: s=s*3+osmall(s+22,t)+22; __asm__ volatile("#22":"+r"(s)); break;
case 23: s=s*3+osmall(s+23,t)+23; __asm__ volatile("#23":"+r"(s)); break;
case 24: s=s*3+osmall(s+24,t)+24; __asm__ volatile("#24":"+r"(s)); break;
case 25: s=s*3+osmall(s+25,t)+25; __asm__ volatile("#25":"+r"(s)); break;
case 26: s=s*3+osmall(s+26,t)+26; __asm__ volatile("#26":"+r"(s)); break;
case 27: s=s*3+osmall(s+27,t)+27; __asm__ volatile("#27":"+r"(s)); break;
case 28: s=s*3+osmall(s+28,t)+28; __asm__ volatile("#28":"+r"(s)); break;
case 29: s=s*3+osmall(s+29,t)+29; __asm__ volatile("#29":"+r"(s)); break;
case 30: s=s*3+osmall(s+30,t)+30; __asm__ volatile("#30":"+r"(s)); break;
case 31: s=s*3+osmall(s+31,t)+31; __asm__ volatile("#31":"+r"(s)); break;
case 32: s=s*3+osmall(s+32,t)+32; __asm__ volatile("#32":"+r"(s)); break;
case 33: s=s*3+osmall(s+33,t)+33; __asm__ volatile("#33":"+r"(s)); break;
case 34: s=s*3+osmall(s+34,t)+34; __asm__ volatile("#34":"+r"(s)); break;
case 35: s=s*3+osmall(s+35,t)+35; __asm__ volatile("#35":"+r"(s)); break;
case 36: s=s*3+osmall(s+36,t)+36; __asm__ volatile("#36":"+r"(s)); break;
case 37: s=s*3+osmall(s+37,t)+37; __asm__ volatile("#37":"+r"(s)); break;
case 38: s=s*3+osmall(s+38,t)+38; __asm__ volatile("#38":"+r"(s)); break;
case 39: s=s*3+osmall(s+39,t)+39; __asm__ volatile("#39":"+r"(s)); break;
case 40: s=s*3+osmall(s+40,t)+40; __asm__ volatile("#40":"+r"(s)); break;
case 41: s=s*3+osmall(s+41,t)+41; __asm__ volatile("#41":"+r"(s)); break;
case 42: s=s*3+osmall(s+42,t)+42; __asm__ volatile("#42":"+r"(s)); break;
case 43: s=s*3+osmall(s+43,t)+43; __asm__ volatile("#43":"+r"(s)); break;
case 44: s=s*3+osmall(s+44,t)+44; __asm__ volatile("#44":"+r"(s)); break;
case 45: s=s*3+osmall(s+45,t)+45; __asm__ volatile("#45":"+r"(s)); break;
case 46: s=s*3+osmall(s+46,t)+46; __asm__ volatile("#46":"+r"(s)); break;
case 47: s=s*3+osmall(s+47,t)+47; __asm__ volatile("#47":"+r"(s)); break;
case 48: s=s*3+osmall(s+48,t)+48; __asm__ volatile("#48":"+r"(s)); break;
case 49: s=s*3+osmall(s+49,t)+49; __asm__ volatile("#49":"+r"(s)); break;
case 50: s=s*3+osmall(s+50,t)+50; __asm__ volatile("#50":"+r"(s)); break;
case 51: s=s*3+osmall(s+51,t)+51; __asm__ volatile("#51":"+r"(s)); break;
case 52: s=s*3+osmall(s+52,t)+52; __asm__ volatile("#52":"+r"(s)); break;
case 53: s=s*3+osmall(s+53,t)+53; __asm__ volatile("#53":"+r"(s)); break;
case 54: s=s*3+osmall(s+54,t)+54; __asm__ volatile("#54":"+r"(s)); break;
case 55: s=s*3+osmall(s+55,t)+55; __asm__ volatile("#55":"+r"(s)); break;
case 56: s=s*3+osmall(s+56,t)+56; __asm__ volatile("#56":"+r"(s)); break;
case 57: s=s*3+osmall(s+57,t)+57; __asm__ volatile("#57":"+r"(s)); break;
case 58: s=s*3+osmall(s+58,t)+58; __asm__ volatile("#58":"+r"(s)); break;
case 59: s=s*3+osmall(s+59,t)+59; __asm__ volatile("#59":"+r"(s)); break;
case 60: s=s*3+osmall(s+60,t)+60; __asm__ volatile("#60":"+r"(s)); break;
case 61: s=s*3+osmall(s+61,t)+61; __asm__ volatile("#61":"+r"(s)); break;
case 62: s=s*3+osmall(s+62,t)+62; __asm__ volatile("#62":"+r"(s)); break;
case 63: s=s*3+osmall(s+63,t)+63; __asm__ volatile("#63":"+r"(s)); break;
}} return s;}
int main(){ Th T={1,0}; static char st[1<<20];
 long sizes[]={100,10000,1000000};
 for(int k=0;k<3;k++){ N*n=build(sizes[k]); long rep=20000000/sizes[k]; for(int q=0;q<2;q++){ double a=now(); for(long i=0;i<rep;i++){*(K*)st=done; walk(&T,st,st+sizeof st,(u64)n);} double b=now(); u64 o=0; for(long i=0;i<rep;i++)o=owalk(n,&T); double c=now(); printf("walk of a random tree of %ld: cut %.2f, ordinary %.2f ns a call %s\n",sizes[k],(b-a)/rep/(3*sizes[k]+2),(c-b)/rep/(3*sizes[k]+2),o==T.out?"":"WRONG");}}
 long L[]={64,4096,10000000};
 for(int k=0;k<3;k++){ unsigned char*o=malloc(L[k]); for(long i=0;i<L[k];i++)o[i]=rnd()>>40&63; long rep=20000000/L[k]; for(int q=0;q<2;q++){ double a=now(); for(long i=0;i<rep;i++){ *(K*)st=done; FS*f=(FS*)st; f->i=L[k]; f->s=0; f->o=o; next(&T,st+sizeof(FS),st+sizeof st,0);} double b=now(); u64 x=0; for(long i=0;i<rep;i++)x=osites(o,L[k],&T); double c=now(); printf("64 call sites, pattern of %ld: cut %.2f, ordinary %.2f ns a round of 2 calls %s\n",L[k],(b-a)/rep/L[k],(c-b)/rep/L[k],x==T.out?"":"WRONG");}}
}

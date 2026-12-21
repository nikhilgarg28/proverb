#include "common.inc"
// Form shifted samples from the last and current 16 words. k7 suppresses
// incomplete windows only in the very first group.
#if TAPS == 7
vpbroadcastd zmm4, edi
vpmulld zmm0, zmm4, [rip+.Lindices]
vpslld zmm4, zmm4, 4
vpaddd zmm1, zmm0, zmm4
vpaddd zmm2, zmm1, zmm4
vpaddd zmm3, zmm2, zmm4
vpslld zmm4, zmm4, 2
#else
seed_lanes
#endif
#ifdef PACKED
#include "packed.inc"
#else
#if TAPS == 5
mov eax, 6
vpbroadcastd zmm18, eax
#endif
vpxord zmm7, zmm7, zmm7
accumulators
mov ecx, SAMPLES/64
mov eax, (-1 << (TAPS-1))
kmovw k7, eax
.macro filter i, prev, cur, sum
    vpsrld zmm\cur, zmm\i, 24
#if TAPS == 7
    vpaddd zmm\i, zmm\i, zmm4
#else
    jump \i
#endif
    valignd zmm12, zmm\cur, zmm\prev, (17-TAPS)
    vpaddd zmm12, zmm12, zmm\cur
    valignd zmm13, zmm\cur, zmm\prev, 15
#if TAPS == 3
    vpslld zmm13, zmm13, 1
    vpaddd zmm12, zmm12, zmm13
    vpsrld zmm12, zmm12, 2
#elif TAPS == 5
    valignd zmm14, zmm\cur, zmm\prev, 13
    valignd zmm15, zmm\cur, zmm\prev, 14
    vpaddd zmm13, zmm13, zmm14
    vpmulld zmm15, zmm15, zmm18
    vpslld zmm13, zmm13, 2
    vpaddd zmm12, zmm12, zmm13
    vpaddd zmm12, zmm12, zmm15
    vpsrld zmm12, zmm12, 4
#else
    valignd zmm14, zmm\cur, zmm\prev, 11
    valignd zmm15, zmm\cur, zmm\prev, 14
    valignd zmm18, zmm\cur, zmm\prev, 12
    valignd zmm19, zmm\cur, zmm\prev, 13
    vpaddd zmm13, zmm13, zmm14
    vpaddd zmm15, zmm15, zmm18
    vpslld zmm19, zmm19, 2
    vpaddd zmm12, zmm12, zmm15
    vpaddd zmm13, zmm13, zmm15
    vpaddd zmm12, zmm12, zmm19
    vpslld zmm13, zmm13, 1
    vpaddd zmm12, zmm12, zmm13
    vpsrld zmm12, zmm12, 4
#endif
    .if \i == 0
        vpaddd zmm\sum{k7}, zmm\sum, zmm12
    .else
        vpaddd zmm\sum, zmm\sum, zmm12
    .endif
.endm
.p2align 5
.Lfilter:
    filter 0,7,5,8
    filter 1,5,7,9
    filter 2,7,5,10
    filter 3,5,7,11
    kxnorw k7, k7, k7
    dec ecx
    jnz .Lfilter
reduce
#endif
finish
#if TAPS == 7
.section .rodata
.p2align 6
.Lindices:
    .long 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
#endif

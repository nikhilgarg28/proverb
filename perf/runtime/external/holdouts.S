// SysV pointer to exactly N words. Keep recurrence order on hash folds,
// parallelize only the commutative modular reductions.
#include "../hand/common.inc"
#if defined(feedback) || defined(slope) || defined(echo)
    mov eax,1
#if defined(slope)
    mov edx,[rdi]
    shr edx,16
    add rdi,4
    mov ecx,(N-1)/2
.macro fold
    mov esi,[rdi]
    shr esi,16
    sub edx,esi
    imul eax,eax,33
    xor eax,edx
    mov edx,esi
    add rdi,4
.endm
    .set factor,2
#elif defined(echo)
    mov eax,17
    imul edx,[rdi],73
    imul esi,[rdi+4],73
    shr edx,7
    shr esi,7
    mov ecx,1500/4
.macro fold
    imul r8d,[rdi+8],73
    shr r8d,7
    imul edx,r8d
    imul eax,eax,31
    xor eax,edx
    mov edx,esi
    mov esi,r8d
    add rdi,4
.endm
    .set factor,4
#else
    mov ecx,N/4
.macro fold
    imul edx,[rdi],37
    shr edx,11
    imul eax,eax,33
    xor eax,edx
    add rdi,4
.endm
    .set factor,4
#endif
.Lordered:
    .rept factor
        fold
    .endr
    dec ecx
    jne .Lordered
#ifdef feedback
    .rept N%4
        fold
    .endr
#endif
    ret
.size bench,.-bench
.section .note.GNU-stack,"",@progbits
#else
    accumulators
.macro splat reg,val
    mov eax,\val
    vpbroadcastd zmm\reg,eax
.endm
#define DIST 0
#if defined(energy)
    splat 4,1023
#elif defined(lag)
#undef DIST
#define DIST 29
#elif defined(correlation)
#undef DIST
#define DIST 7
    splat 4,4095
#elif defined(contrast)
#undef DIST
#define DIST 5
    splat 4,71
#elif defined(delta)
#undef DIST
#define DIST 1
    splat 4,37
#elif defined(scale)
#undef DIST
#define DIST 2
    splat 4,17
    splat 5,29
#elif defined(calibration)
    splat 4,13
    splat 5,1000000
    splat 6,550000
#elif defined(gate)
    splat 4,31
    splat 5,2600000000
#else
#error Unknown holdout
#endif
#define COUNT (N-DIST)
.macro project reg
#ifdef contrast
    vpsrld zmm3,zmm\reg,15
    vpxord zmm\reg,zmm\reg,zmm3
    vpmulld zmm\reg,zmm\reg,zmm4
    vpsrld zmm\reg,zmm\reg,17
#elif defined(scale)
    vpsrld zmm\reg,zmm\reg,8
    vpmulld zmm\reg,zmm\reg,zmm4
    vpaddd zmm\reg,zmm\reg,zmm5
#elif defined(delta)
    vpsrld zmm\reg,zmm\reg,20
    vpmulld zmm\reg,zmm\reg,zmm4
#endif
.endm
.macro load reg,disp,tail
    .if \tail
        vmovdqu32 zmm\reg{k1}{z},[rdi+\disp]
    .else
        vmovdqu32 zmm\reg,[rdi+\disp]
    .endif
.endm
.macro block off,acc,tail=0
    load 0,\off,\tail
#if DIST
    load 1,\off+4*DIST,\tail
#endif
#if defined(energy)
    vpandd zmm0,zmm0,zmm4
    vpmaddwd zmm0,zmm0,zmm0
#elif defined(lag)
    vpxord zmm0,zmm0,zmm1
    vpsrld zmm0,zmm0,19
#elif defined(correlation)
    vpandd zmm0,zmm0,zmm4
    vpandd zmm1,zmm1,zmm4
    vpmaddwd zmm0,zmm0,zmm1
#elif defined(gate)
    vpsrld zmm1,zmm0,13
    vpxord zmm0,zmm0,zmm1
    vpmulld zmm0,zmm0,zmm4
    vpcmpud k2,zmm0,zmm5,6
#elif defined(calibration)
    vpsrld zmm0,zmm0,16
    vpmulld zmm0,zmm0,zmm4
    vpsubd zmm0,zmm5,zmm0
    vpcmpud k2,zmm0,zmm6,1
#else
    project 0
    project 1
#ifdef contrast
    load 2,\off+8,\tail
    project 2
    vpxord zmm0,zmm0,zmm2
    vpord zmm0,zmm0,zmm1
#else
    vpxord zmm0,zmm0,zmm1
#endif
#endif
#if defined(gate) || defined(calibration)
    vpaddd zmm\acc{k2},zmm\acc,zmm0
#else
    vpaddd zmm\acc,zmm\acc,zmm0
#endif
.endm
    mov ecx,COUNT/64
.p2align 5
.Lmain:
    block 0,8
    block 64,9
    block 128,10
    block 192,11
    add rdi,256
    dec ecx
    jne .Lmain
    .rept (COUNT%64)/16
        block 0,8
        add rdi,64
    .endr
#if COUNT%16
    mov eax,(1 << (COUNT%16))-1
    kmovw k1,eax
    block 0,9,1
#endif
    reduce
#ifdef lag
    add eax,17
#elif defined(correlation)
    add eax,31
#elif defined(scale)
    add eax,7
#elif defined(delta)
    add eax,9
#endif
    finish
#endif

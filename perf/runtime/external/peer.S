// One or two read-only arrays, SysV AMD64. Four independent accumulators.
// For the high byte keep both samples in byte 3 of each dword. Other
// bytes contribute zero to the absolute difference.
.intel_syntax noprefix
.text
.global bench
.type bench,@function
bench:
    xor eax, eax
#if defined(crest) || defined(taps)
#include "window.inc"
#elif defined(changes)
    // Compare 64 dwords. Carry the last predicate across blocks.
    mov ecx, 1700000000
    vpbroadcastd zmm0, ecx
    xor edx, edx
    cmp DWORD PTR [rdi], ecx
    setb dl
    shl rdx, 63
    lea rcx, [rdi+32768]
.p2align 5
.Lchanges:
    vpcmpnleud k1, zmm0, [rdi]
    vpcmpnleud k2, zmm0, [rdi+64]
    vpcmpnleud k3, zmm0, [rdi+128]
    vpcmpnleud k4, zmm0, [rdi+192]
    kunpckwd k5, k2, k1
    kunpckwd k6, k4, k3
    kunpckdq k7, k6, k5
    kmovq rsi, k7
    mov r8, rsi
    shld r8, rdx, 1
    xor r8, rsi
    mov rdx, rsi
    popcnt r8, r8
    add eax, r8d
    add rdi, 256
    cmp rdi, rcx
    jne .Lchanges
    vzeroupper
    ret
#else
    vpxord zmm0, zmm0, zmm0
    vpxord zmm1, zmm1, zmm1
    vpxord zmm2, zmm2, zmm2
    vpxord zmm3, zmm3, zmm3
#ifdef BYTE_VNNI
    // vpdpbusd interprets the second input as signed. Subtract
    // dot(x,-128) from dot(x,y-128) in the same wrapping lanes.
    vpxord zmm9, zmm9, zmm9
    vpxord zmm10, zmm10, zmm10
    vpxord zmm11, zmm11, zmm11
    vpxord zmm12, zmm12, zmm12
    mov ecx, 0x80808080
#elif defined(low)
    mov ecx, 255
#else
    mov ecx, 0xff000000
#endif
#ifdef classify
    vbroadcasti64x4 zmm4, [rip+.Lweights]
#else
    vpbroadcastd zmm4, ecx
#endif
#ifdef adjacent
    vpbroadcastd zmm5, DWORD PTR [rdi]
    vpandd zmm5, zmm5, zmm4
#endif
.macro block off, acc
#ifdef BYTE_VNNI
    vmovdqu64 zmm6, [rdi+rax+\off]
    vpxord zmm7, zmm4, [rsi+rax+\off]
    vpdpbusd zmm\acc, zmm6, zmm7
    .if \acc==0
        vpdpbusd zmm9, zmm6, zmm4
    .elseif \acc==1
        vpdpbusd zmm10, zmm6, zmm4
    .elseif \acc==2
        vpdpbusd zmm11, zmm6, zmm4
    .else
        vpdpbusd zmm12, zmm6, zmm4
    .endif
#elif defined(classify)
    vpsrld zmm6, ZMMWORD PTR [rdi+rax+\off], 29
    vpermd zmm8, zmm6, zmm4
#elif defined(adjacent)
    vpandd zmm6, zmm4, [rdi+rax+\off]
    valignd zmm7, zmm6, zmm5, 15
    vpsadbw zmm8, zmm6, zmm7
    vmovdqa64 zmm5, zmm6
#elif defined(product)
    vpmovzxbw zmm6, YMMWORD PTR [rdi+rax+\off]
    vpmovzxbw zmm7, YMMWORD PTR [rsi+rax+\off]
    vpmaddwd zmm8, zmm6, zmm7
#elif defined(distance)
    vmovdqu64 zmm6, [rdi+rax+\off]
    vpsadbw zmm8, zmm6, [rsi+rax+\off]
#elif defined(wide)
    vpsrld zmm6, ZMMWORD PTR [rdi+rax+\off], 23
    vpsrld zmm7, ZMMWORD PTR [rsi+rax+\off], 23
    vpsubd zmm8, zmm6, zmm7
    vpabsd zmm8, zmm8
#else
    vpandd zmm6, zmm4, [rdi+rax+\off]
    vpandd zmm7, zmm4, [rsi+rax+\off]
    vpsadbw zmm8, zmm6, zmm7
#endif
#ifndef BYTE_VNNI
    vpaddd zmm\acc, zmm\acc, zmm8
#endif
.endm
.p2align 5
.Lloop:
    block 0,0
#if defined(product) && !defined(BYTE_VNNI)
    block 32,1
    block 64,2
    block 96,3
    add eax, 128
#else
    block 64,1
    block 128,2
    block 192,3
    add eax, 256
#endif
#if defined(distance) || defined(product)
    cmp eax, 8192
#else
    cmp eax, 32768
#endif
    jne .Lloop
    vpaddd zmm0, zmm0, zmm1
    vpaddd zmm2, zmm2, zmm3
    vpaddd zmm0, zmm0, zmm2
#ifdef BYTE_VNNI
    vpaddd zmm9, zmm9, zmm10
    vpaddd zmm11, zmm11, zmm12
    vpaddd zmm9, zmm9, zmm11
    vpsubd zmm0, zmm0, zmm9
#endif
    vextracti64x4 ymm1, zmm0, 1
    vpaddd ymm0, ymm0, ymm1
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
#if defined(wide) || defined(product) || defined(classify)
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
#endif
    vmovd eax, xmm0
    vzeroupper
    ret
#endif
.size bench,.-bench
#ifdef classify
.section .rodata
.p2align 5
.Lweights:
    .long 17,-5,-5,-5,53,53,53,9
#endif
.section .note.GNU-stack,"",@progbits

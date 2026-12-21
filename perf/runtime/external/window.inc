// SysV rdi points to the input. Process each high byte once, keeping
// the previous vector for the windows crossing the register boundary.
    lea rcx, [rdi+32768]
#ifdef crest
    vpternlogd zmm7, zmm7, zmm7, 0xff
    xor edx, edx
#else
    vpxord zmm7, zmm7, zmm7
    vpxord zmm8, zmm8, zmm8
    vpxord zmm9, zmm9, zmm9
    vpxord zmm10, zmm10, zmm10
    vpxord zmm11, zmm11, zmm11
    mov eax, -8
    kmovw k7, eax
#endif
.macro window off, prev, cur, dest
    vpsrld zmm\cur, ZMMWORD PTR [rdi+\off], 24
    valignd zmm0, zmm\cur, zmm\prev, 15
#ifdef crest
    vpcmpnleud k\dest, zmm\cur, zmm0
#else
    valignd zmm1, zmm\cur, zmm\prev, 14
    valignd zmm2, zmm\cur, zmm\prev, 13
    vpaddd zmm1, zmm1, zmm\cur
    vpaddd zmm2, zmm2, zmm0
    vpaddd zmm1, zmm1, zmm0
    vpslld zmm1, zmm1, 1
    vpaddd zmm2, zmm2, zmm1
    vpsrld zmm2, zmm2, 3
    .if \off == 0
        vpaddd zmm\dest{k7}, zmm\dest, zmm2
    .else
        vpaddd zmm\dest, zmm\dest, zmm2
    .endif
#endif
.endm
#ifdef PACKED
    // 128 blocks per lane, each contribution at most 255.
    .pushsection .rodata
    .p2align 6
.Lodd:
    .set odd, 1
    .rept 32
        .short odd
        .set odd, odd+2
    .endr
    .popsection
    vmovdqa64 zmm20, [rip+.Lodd]
    kmovd k7, eax
.macro packed off, prev, cur, dest
    vmovdqu32 zmm\cur, [rdi+\off]
    vpermt2w zmm\cur, zmm20, [rdi+\off+64]
    vpsrlw zmm\cur, zmm\cur, 8
    valignq zmm0, zmm\cur, zmm\prev, 6
    vpalignr zmm1, zmm\cur, zmm0, 14
    vpalignr zmm2, zmm\cur, zmm0, 10
    valignd zmm3, zmm\cur, zmm\prev, 15
    vpaddw zmm3, zmm3, zmm\cur
    vpaddw zmm2, zmm2, zmm1
    vpaddw zmm3, zmm3, zmm1
    vpsllw zmm3, zmm3, 1
    vpaddw zmm2, zmm2, zmm3
    vpsrlw zmm2, zmm2, 3
    .if \off == 0
        vpaddw zmm\dest{k7}, zmm\dest, zmm2
    .else
        vpaddw zmm\dest, zmm\dest, zmm2
    .endif
.endm
#endif
.p2align 5
.Lwindows:
#ifdef crest
    window 0,7,5,1
    window 64,5,7,2
    window 128,7,5,3
    window 192,5,7,4
    kunpckwd k5, k2, k1
    kunpckwd k6, k4, k3
    kunpckdq k7, k6, k5
    kmovq rsi, k7
    mov r8, rsi
    shld r8, rdx, 1
    andn r8, rsi, r8
    mov rdx, rsi
    popcnt r8, r8
    add eax, r8d
#elif defined(PACKED)
    packed 0,7,5,8
    packed 128,5,7,9
    kxnord k7, k7, k7
#else
    window 0,7,5,8
    window 64,5,7,9
    window 128,7,5,10
    window 192,5,7,11
    kxnorw k7, k7, k7
#endif
    add rdi, 256
    cmp rdi, rcx
    jne .Lwindows
#ifdef PACKED
    vextracti64x4 ymm10, zmm8, 1
    vextracti64x4 ymm11, zmm9, 1
    .irp j,8,9,10,11
        vpmovzxwd zmm\j, ymm\j
    .endr
#endif
#ifndef crest
    vpaddd zmm8, zmm8, zmm9
    vpaddd zmm10, zmm10, zmm11
    vpaddd zmm8, zmm8, zmm10
    vextracti64x4 ymm0, zmm8, 1
    vpaddd ymm0, ymm0, ymm8
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vmovd eax, xmm0
#endif
    vzeroupper
    ret

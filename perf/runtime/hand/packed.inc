// Pack the high halfwords of two blocks in order, then discard the
// remaining low byte. Each 16-bit accumulator is bounded by 128 * 255.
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
    mov ecx, SAMPLES/64
    mov eax, (-1 << (TAPS-1))
    kmovd k7, eax
    vpxord zmm7, zmm7, zmm7
    vpxord zmm8, zmm8, zmm8
    vpxord zmm9, zmm9, zmm9
#if TAPS == 5
    mov eax, 6
    vpbroadcastw zmm21, eax
#endif
.macro packed a,b,prev,cur,sum
    vmovdqa64 zmm\cur, zmm\a
    vpermt2w zmm\cur, zmm20, zmm\b
    vpsrlw zmm\cur, zmm\cur, 8
#if TAPS == 7
    vpaddd zmm\a, zmm\a, zmm4
    vpaddd zmm\b, zmm\b, zmm4
#else
    jump \a
    jump \b
#endif
    // Prepend the last eight words, then align within each 128-bit lane.
    valignq zmm10, zmm\cur, zmm\prev, 6
    vpalignr zmm11, zmm\cur, zmm10, 14
    valignd zmm12, zmm\cur, zmm\prev, 15
#if TAPS == 3
    vpaddw zmm12, zmm12, zmm\cur
    vpsllw zmm11, zmm11, 1
    vpaddw zmm12, zmm12, zmm11
    vpsrlw zmm12, zmm12, 2
#else
    vpalignr zmm13, zmm\cur, zmm10, 10
    valignq zmm14, zmm\cur, zmm\prev, 7
#if TAPS == 5
    vpaddw zmm14, zmm14, zmm\cur
    vpaddw zmm11, zmm11, zmm13
    vpmullw zmm12, zmm12, zmm21
    vpsllw zmm11, zmm11, 2
    vpaddw zmm12, zmm12, zmm14
    vpaddw zmm12, zmm12, zmm11
#else
    vpalignr zmm15, zmm\cur, zmm10, 6
    valignd zmm18, zmm\cur, zmm\prev, 13
    vpaddw zmm18, zmm18, zmm\cur
    vpaddw zmm11, zmm11, zmm15
    vpaddw zmm12, zmm12, zmm14
    vpsllw zmm13, zmm13, 2
    vpaddw zmm11, zmm11, zmm12
    vpaddw zmm12, zmm12, zmm18
    vpsllw zmm11, zmm11, 1
    vpaddw zmm12, zmm12, zmm13
    vpaddw zmm12, zmm12, zmm11
#endif
    vpsrlw zmm12, zmm12, 4
#endif
    .if \a == 0
        vpaddw zmm\sum{k7}, zmm\sum, zmm12
    .else
        vpaddw zmm\sum, zmm\sum, zmm12
    .endif
.endm
.p2align 5
.Lpacked:
    packed 0,1,7,5,8
    packed 2,3,5,7,9
    kxnord k7, k7, k7
    dec ecx
    jnz .Lpacked
    vextracti64x4 ymm10, zmm8, 1
    vextracti64x4 ymm11, zmm9, 1
    .irp j,8,9,10,11
        vpmovzxwd zmm\j, ymm\j
    .endr
    reduce

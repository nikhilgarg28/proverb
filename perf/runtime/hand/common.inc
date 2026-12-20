#ifndef STREAM_M
#define STREAM_M 1664525
#define STREAM_B 1013904223
#endif
// SysV x86-64. Only caller-saved registers. Each object exports one bench.
.intel_syntax noprefix
.text
.global bench
.type bench, @function
.p2align 5
bench:

// T^i(x) = M_i*x + B_i mod 2^32. Generate coefficient tables at
// assembly time. 'pairs' interleaves vectors of odd and even powers.
.macro seed_lanes pairs=0
    .pushsection .rodata
    .p2align 6
    .irp table, M,B
.L\table:
        .set mul, 1
        .set addend, 0
        .rept 4
            .rept 16
                advance
                coefficient \table
                .if \pairs
                    advance
                .endif
            .endr
            .if \pairs
                // Each even entry is one application after the odd entry.
                .set mul, first_m
                .set addend, first_b
                .rept 16
                    advance
                    advance
                    coefficient \table
                .endr
            .endif
            .set first_m, mul
            .set first_b, addend
        .endr
        .set first_m, 1
        .set first_b, 0
    .endr
.Ljump:
    .long mul, addend
    .popsection

    vpbroadcastd zmm15, edi
    .set coeff_pos, 0
    .if \pairs
        .irp i, 0,4,1,5,2,6,3,7
            init \i
        .endr
    .else
        .irp i, 0,1,2,3
            init \i
        .endr
    .endif
    vpbroadcastd zmm16, DWORD PTR [rip+.Ljump]
    vpbroadcastd zmm17, DWORD PTR [rip+.Ljump+4]
.endm

.set first_m, 1
.set first_b, 0
.macro advance
    .set mul, (mul*STREAM_M) & 0xffffffff
    .set addend, (addend*STREAM_M+STREAM_B) & 0xffffffff
.endm
.macro coefficient table
    .ifc \table,M
        .long mul
    .else
        .long addend
    .endif
.endm
.macro init i
    vpmulld zmm\i, zmm15, [rip+.LM+coeff_pos]
    vpaddd zmm\i, zmm\i, [rip+.LB+coeff_pos]
    .set coeff_pos, coeff_pos+64
.endm
.macro jump i
    vpmulld zmm\i, zmm\i, zmm16
    vpaddd zmm\i, zmm\i, zmm17
.endm

// Sum four vectors of wrapping u32s and return the low 32 bits.
.macro reduce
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
.endm
.macro accumulators
    .irp i, 8,9,10,11
        vpxord zmm\i, zmm\i, zmm\i
    .endr
.endm
.macro finish
    vzeroupper
    ret
    .size bench, .-bench
    .section .note.GNU-stack,"",@progbits
.endm

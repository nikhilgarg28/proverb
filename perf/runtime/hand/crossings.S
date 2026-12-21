#include "common.inc"
// Pack the sign bits of 64 successive states. The previous sign supplies
// bit zero after shifting. Repeat the very first sign to exclude a fake edge.
seed_lanes
vmovd edx, xmm0
shr edx, 31
shl rdx, 63
xor eax, eax
mov ecx, 4096/64
.p2align 5
.Lsigns:
    vpmovd2m k1, zmm0
    vpmovd2m k2, zmm1
    vpmovd2m k3, zmm2
    vpmovd2m k4, zmm3
    jump 0
    jump 1
    jump 2
    jump 3
    kunpckwd k5, k2, k1
    kunpckwd k6, k4, k3
    kunpckdq k7, k6, k5
    kmovq rsi, k7
    mov rdi, rsi
    shld rdi, rdx, 1
    xor rdi, rsi
    mov rdx, rsi
    popcnt rdi, rdi
    add eax, edi
    dec ecx
    jnz .Lsigns
finish

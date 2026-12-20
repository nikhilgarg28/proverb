#include "common.inc"
// A strict rise followed by a non-rise chooses the first plateau point.
seed_lanes
mov ecx, 16384/64
xor edx, edx
xor eax, eax
vpternlogd zmm7, zmm7, zmm7, 0xff
.macro rise i, prev, cur, mask
    vpsrld zmm\cur, zmm\i, 24
    jump \i
    valignd zmm12, zmm\cur, zmm\prev, 15
    vpcmpnleud k\mask, zmm\cur, zmm12
.endm
.p2align 5
.Lpeaks:
    rise 0,7,5,1
    rise 1,5,7,2
    rise 2,7,5,3
    rise 3,5,7,4
    kunpckwd k5, k2, k1
    kunpckwd k6, k4, k3
    kunpckdq k7, k6, k5
    kmovq rsi, k7
    mov rdi, rsi
    shld rdi, rdx, 1
    andn rdi, rsi, rdi
    mov rdx, rsi
    popcnt rdi, rdi
    add eax, edi
    dec ecx
    jnz .Lpeaks
finish

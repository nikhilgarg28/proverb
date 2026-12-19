#include "common.inc"
// Top two bits index four weights. No array or data-dependent branches.
seed_lanes
accumulators
vbroadcasti32x4 zmm20, [rip+.Lweights]
mov ecx, 12288/64
.macro classify i, sum
    vpsrld zmm18, zmm\i, 30
    jump \i
    vpermd zmm19, zmm18, zmm20
    vpaddd zmm\sum, zmm\sum, zmm19
.endm
.p2align 5
.Lvalues:
    classify 0,8
    classify 1,9
    classify 2,10
    classify 3,11
    dec ecx
    jnz .Lvalues
reduce
finish
.section .rodata
.p2align 4
.Lweights:
    .long 1,3,9,27

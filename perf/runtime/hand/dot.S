#include "common.inc"
// Keep 64 consecutive pairs in registers. Move each stream 128 steps.
seed_lanes 1
accumulators
mov ecx, 1024/64
.macro dot odd, even, sum
    vpsrld zmm18, zmm\odd, 16
    vpsrld zmm19, zmm\even, 16
    jump \odd
    jump \even
    vpmulld zmm18, zmm18, zmm19
    vpaddd zmm\sum, zmm\sum, zmm18
.endm
.p2align 5
.Lpairs:
    dot 0,4,8
    dot 1,5,9
    dot 2,6,10
    dot 3,7,11
    dec ecx
    jnz .Lpairs
reduce
finish

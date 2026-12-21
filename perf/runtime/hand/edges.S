#include "common.inc"
// (x >> 13) has no bits in the top byte. Generate x = i*n by adding
// 64*n to four vectors. Byte SAD sees only the high byte of each word.
vpbroadcastd zmm4, edi
vpmulld zmm0, zmm4, [rip+.Lindices]
vpslld zmm4, zmm4, 4
vpaddd zmm1, zmm0, zmm4
vpaddd zmm2, zmm1, zmm4
vpaddd zmm3, zmm2, zmm4
vpslld zmm4, zmm4, 2
vpxord zmm7, zmm7, zmm7
accumulators
mov ecx, 8192/64
.macro diff i, prev, cur, sum
    vpsrld zmm\cur, zmm\i, 24
    vpaddd zmm\i, zmm\i, zmm4
    valignd zmm12, zmm\cur, zmm\prev, 15
    vpsadbw zmm13, zmm12, zmm\cur
    vpaddd zmm\sum, zmm\sum, zmm13
.endm
.p2align 5
.Lsamples:
    diff 0,7,5,8
    diff 1,5,7,9
    diff 2,7,5,10
    diff 3,5,7,11
    dec ecx
    jnz .Lsamples
reduce
finish
.section .rodata
.p2align 6
.Lindices:
    .long 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15

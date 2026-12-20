// Fold 16 interleaved streams with multiplier 31^16, then apply
// the residual powers. Values, products and sums all wrap modulo 2^32.
.macro checksum base,words
    .pushsection .rodata
    .p2align 6
.Lpowers:
    .set h,1
    .rept 16
        .long h
        .set h,(31*h)&0xffffffff
    .endr
    .popsection
    mov eax,h
    vpbroadcastd zmm0,eax
    accumulators
    xor ecx,ecx
.Lfold:
    vpmulld zmm8,zmm8,zmm0
    vpaddd zmm8,zmm8,[\base+rcx]
    add ecx,64
    cmp ecx,4*\words
    jb .Lfold
    vpshufd zmm8,zmm8,0x1b
    vshufi32x4 zmm8,zmm8,zmm8,0x1b
    vpmulld zmm8,zmm8,[rip+.Lpowers]
    reduce
.endm

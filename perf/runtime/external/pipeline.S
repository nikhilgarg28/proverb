// SysV, pointer to exactly N u32 values. Results wrap modulo 2^32.
.intel_syntax noprefix
.text
.globl bench
.type bench,@function
bench:
    vpxord zmm0,zmm0,zmm0
    vpxord zmm1,zmm1,zmm1
    vpxord zmm2,zmm2,zmm2
    vpxord zmm3,zmm3,zmm3
#if defined(fields) || defined(combination) || defined(weighted)
    mov eax,65535
    vpbroadcastd zmm4,eax
#ifdef combination
    mov eax,[rdi+20]
    xor eax,[rdi+68]
    vpbroadcastd zmm5,eax
#endif
#elif defined(small)
    mov eax,511
    vpbroadcastd zmm4,eax
#elif defined(layers)
    mov eax,37
    vpbroadcastd zmm4,eax
#elif defined(bias)
    movzx eax,WORD PTR [rdi+2]
    imul eax,eax,13
    vpbroadcastd zmm4,eax
#elif defined(sparse)
    mov eax,4095
    vpbroadcastd zmm4,eax
    mov eax,N
    vpbroadcastd zmm5,eax
#elif defined(filled) || defined(table)
    mov eax,N-1
    vpbroadcastd zmm4,eax
#endif
// Compare the two effective address forms with an otherwise identical loop.
.macro gather reg
#ifdef BYTE_OFFSETS
    vpslld zmm13,zmm13,2
    vpgatherdd zmm\reg{k2},[rdi+zmm13]
#else
    vpgatherdd zmm\reg{k2},[rdi+zmm13*4]
#endif
.endm
.macro step off,acc,reg,tail=0
    .if \tail
        vmovdqu32 zmm\reg{k1}{z},[rdx+\off]
    .else
        vmovdqu32 zmm\reg,[rdx+\off]
    .endif
#if defined(weighted)
    vpandd zmm\reg,zmm4,zmm\reg
#elif defined(chain)
    vpsrld zmm\reg,zmm\reg,16
#elif defined(fields) || defined(combination)
    vpandd zmm13,zmm4,zmm\reg
    vpsrld zmm\reg,zmm\reg,16
#ifdef combination
    vpaddd zmm\reg,zmm\reg,zmm13
    vpxord zmm\reg,zmm\reg,zmm5
#else
    vpxord zmm\reg,zmm\reg,zmm13
#endif
#elif defined(small)
    vpandd zmm13,zmm4,zmm\reg
    vpsrld zmm\reg,zmm\reg,23
    vpmaddwd zmm\reg,zmm\reg,zmm13
#elif defined(layers)
    vpsrld zmm\reg,zmm\reg,15
    vpmulld zmm13,zmm4,zmm\reg
    vpxord zmm\reg,zmm\reg,zmm13
#elif defined(bias)
    .if \tail
        vpxord zmm\reg{k1}{z},zmm\reg,zmm4
    .else
        vpxord zmm\reg,zmm\reg,zmm4
    .endif
#elif defined(sparse)
    vpandd zmm13,zmm4,zmm\reg
    vpcmpud k2,zmm13,zmm5,1
    vpxord zmm\reg,zmm\reg,zmm\reg
    gather \reg
#elif defined(filled) || defined(table) || defined(lookup)
#ifdef lookup
    vpsrld zmm13,zmm\reg,19
#else
    vpandd zmm13,zmm4,zmm\reg
#endif
    kxnorw k2,k2,k2
    gather \reg
#ifndef filled
    vpsrld zmm\reg,zmm\reg,11
#endif
#else
#error Unknown benchmark
#endif
    vpaddd zmm\acc,zmm\acc,zmm\reg
.endm
    mov rdx,rdi
    mov ecx,N/64
.p2align 5
.Lmain:
    step 0,0,6
    step 64,1,7
    step 128,2,8
    step 192,3,9
    add rdx,256
    dec ecx
    jne .Lmain
#if N%64 >= 16
    step 0,0,6
#endif
#if N%64 >= 32
    step 64,1,7
#endif
#if N%64 >= 48
    step 128,2,8
#endif
#if N%16
    mov eax,(1 << (N%16))-1
    kmovw k1,eax
    step ((N%64)/16*64),3,9,1
#endif
    vpaddd zmm0,zmm0,zmm1
    vpaddd zmm2,zmm2,zmm3
    vpaddd zmm0,zmm0,zmm2
    vextracti64x4 ymm1,zmm0,1
    vpaddd ymm0,ymm0,ymm1
    vextracti128 xmm1,ymm0,1
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,0x4e
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,0xb1
    vpaddd xmm0,xmm0,xmm1
    vmovd eax,xmm0
#if defined(weighted)
    imul eax,eax,65537
    add eax,109
#elif defined(chain) || defined(filled)
    // Distribute the common multiplier over the modular sum.
    imul eax,eax,13
#elif defined(sparse)
    imul eax,eax,127
    add eax,[rdi+8]
#elif defined(table)
    add eax,[rdi]
#elif defined(layers)
    add eax,17
#endif
    vzeroupper
    ret
.size bench,.-bench
.section .note.GNU-stack,"",@progbits

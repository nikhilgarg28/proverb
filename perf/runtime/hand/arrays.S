#if defined(K_deviations)
#define STREAM_M 214013
#define STREAM_B 2531011
#endif
#include "common.inc"
#include "checksum.inc"
#if defined(K_matmul)
    // Row-major A and B, then four rows of C at once per 32-term dot.
    sub rsp,12288
    seed_lanes 1
    xor ecx,ecx
.Lgenerate:
    .set pos,0
    .irp i,0,1,2,3,4,5,6,7
        vpsrld zmm18,zmm\i,16
        jump \i
        vmovdqu32 [rsp+rcx+(pos%256)+(pos/256)*4096],zmm18
        .set pos,pos+64
    .endr
    add ecx,256
    cmp ecx,4096
    jne .Lgenerate
    xor esi,esi
.Lrows:
    .irp i,0,1,2,3,4,5,6,7
        vpxord zmm\i,zmm\i,zmm\i
    .endr
    xor ecx,ecx
    lea rdx,[rsp+rsi]
    lea rax,[rsp+4096]
.macro row lo,hi,disp
    vpbroadcastd zmm12,[rdx+rcx+\disp]
    vpmulld zmm13,zmm12,zmm8
    vpmulld zmm14,zmm12,zmm9
    vpaddd zmm\lo,zmm\lo,zmm13
    vpaddd zmm\hi,zmm\hi,zmm14
.endm
.Linner:
    vmovdqu32 zmm8,[rax]
    vmovdqu32 zmm9,[rax+64]
    row 0,1,0
    row 2,3,128
    row 4,5,256
    row 6,7,384
    add rax,128
    add ecx,4
    cmp ecx,128
    jne .Linner
    .set pos,8192
    .irp i,0,1,2,3,4,5,6,7
        vmovdqu32 [rdx+pos],zmm\i
        .set pos,pos+64
    .endr
    add esi,512
    cmp esi,4096
    jne .Lrows
    lea rdi,[rsp+8192]
    checksum rdi,1024
    add rsp,12288
#elif defined(K_quicksort)
    // Only the sorted sequence is observed. Two stable radix passes
    // suffice because the full key fits in 16 bits.
    sub rsp,6144
    xor eax,eax
    vpxord zmm0,zmm0,zmm0
.Lclear:
    vmovdqu32 [rsp+4096+rax],zmm0
    add eax,64
    cmp eax,2048
    jb .Lclear
    xor ecx,ecx
.Lkeys:
    imul edi,edi,1664525
    add edi,1013904223
    mov eax,edi
    shr eax,16
    mov [rsp+rcx*4],eax
    movzx edx,al
    inc DWORD PTR [rsp+4096+rdx*4]
    shr eax,8
    inc DWORD PTR [rsp+5120+rax*4]
    inc ecx
    cmp ecx,512
    jne .Lkeys
    xor ecx,ecx
    xor eax,eax
    xor edx,edx
.Lprefix:
    mov esi,[rsp+4096+rcx]
    mov edi,[rsp+5120+rcx]
    mov [rsp+4096+rcx],eax
    mov [rsp+5120+rcx],edx
    add eax,esi
    add edx,edi
    add ecx,4
    cmp ecx,1024
    jne .Lprefix
.macro scatter src,dst,counts,part
    xor ecx,ecx
1:
    mov eax,[rsp+rcx+\src]
    movzx edx,\part
    mov esi,[rsp+rdx*4+\counts]
    lea edi,[rsi+1]
    mov [rsp+rdx*4+\counts],edi
    mov [rsp+rsi*4+\dst],eax
    add ecx,4
    cmp ecx,2048
    jne 1b
.endm
    scatter 0,2048,4096,al
    scatter 2048,0,5120,ah
    checksum rsp,512
    add rsp,6144
#elif defined(K_deviations)
    sub rsp,12288
    seed_lanes
    accumulators
    xor ecx,ecx
.macro sample i,acc,disp
    vpsrld zmm18,zmm\i,17
    jump \i
    vmovdqu32 [rsp+rcx+\disp],zmm18
    vpaddd zmm\acc,zmm\acc,zmm18
.endm
.Lfill:
    sample 0,8,0
    sample 1,9,64
    sample 2,10,128
    sample 3,11,192
    add ecx,256
    cmp ecx,12288
    jne .Lfill
    reduce
    xor edx,edx
    mov ecx,3072
    div ecx
    vpbroadcastd zmm0,eax
    accumulators
    xor ecx,ecx
.Ldeviation:
    .set pos,0
    .irp i,8,9,10,11
        vpsubd zmm1,zmm0,[rsp+rcx+pos]
        vpabsd zmm1,zmm1
        vpaddd zmm\i,zmm\i,zmm1
        .set pos,pos+64
    .endr
    add ecx,256
    cmp ecx,12288
    jne .Ldeviation
    reduce
    add rsp,12288
#elif defined(K_partition)
    // Forwarding the just-generated element through the swap avoids
    // the first traversal. Initialize the self-swap slot before reading.
    sub rsp,32768
    mov r8d,edi
    shr r8d,24
    xor ecx,ecx
    xor esi,esi
    cmp r8d,1
    je .Lsorted
    cmp r8d,2
    je .Lbiased
.macro partition biased
1:
    imul edi,edi,22695477
    inc edi
    mov eax,edi
    shr eax,19
    .if \biased
        mov edx,4096
        test edi,3
        cmovnz eax,edx
    .endif
    mov [rsp+rcx*4],eax
    mov edx,[rsp+rsi*4]
    cmp eax,4096
    mov r9d,eax
    cmovb r9d,edx
    cmovb edx,eax
    mov [rsp+rcx*4],r9d
    mov [rsp+rsi*4],edx
    adc esi,0
    inc ecx
    cmp ecx,8192
    jb 1b
    jmp .Lweighted
.endm
    partition 0
.Lbiased:
    partition 1
.Lsorted:
    // The input is 0..8191 and the partition is already complete.
    mov eax,((8191*8192*16383/6)+4096)&0xffffffff
    jmp .Lend
.Lweighted:
    .pushsection .rodata
    .p2align 6
.Lpositions:
    .set pos,0
    .rept 16
        .long pos
        .set pos,pos+1
    .endr
    .popsection
    vmovdqa32 zmm0,[rip+.Lpositions]
    mov eax,16
    vpbroadcastd zmm1,eax
    accumulators
    xor ecx,ecx
.Lweight:
    vpmulld zmm2,zmm0,[rsp+rcx]
    vpaddd zmm0,zmm0,zmm1
    vpaddd zmm8,zmm8,zmm2
    add ecx,64
    cmp ecx,32768
    jne .Lweight
    reduce
    add eax,esi
.Lend:
    add rsp,32768
#else
#error Unknown array benchmark
#endif
finish

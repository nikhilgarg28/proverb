#include "common.inc"
#if defined(K_sieve) || defined(K_periods)
    // One byte per odd candidate (sieve) or per due time (periods).
#ifdef K_sieve
    cmp edi,32768
    ja .Lbad
    xor eax,eax
    cmp edi,2
    jb .Lzero
#else
    cmp edi,16384
    ja .Lbad
#endif
    sub rsp,16384
    vpxord zmm0,zmm0,zmm0
    xor eax,eax
.Lclear:
    vmovdqu64 [rsp+rax],zmm0
    add eax,64
    cmp eax,16384
    jb .Lclear
#ifdef K_sieve
    mov edx,3
.Lcandidate:
    mov ecx,edx
    imul ecx,ecx
    cmp ecx,edi
    ja .Lcount
    mov eax,edx
    shr eax,1
    cmp BYTE PTR [rsp+rax],0
    jne .Lnext
.Lmark:
    mov eax,ecx
    shr eax,1
    mov BYTE PTR [rsp+rax],1
    lea ecx,[rcx+rdx*2]
    cmp ecx,edi
    jbe .Lmark
.Lnext:
    add edx,2
    jmp .Lcandidate
#else
    lea edx,[rdi+1]
    add edi,65
.Lnext:
    cmp edx,16384
    jae .Lcount
    mov ecx,edx
.Lmark:
    mov BYTE PTR [rsp+rcx],1
    add ecx,edx
    cmp ecx,16384
    jb .Lmark
    inc edx
    cmp edx,edi
    jb .Lnext
#endif
.Lcount:
    accumulators
    xor ecx,ecx
.Lsum:
    .set displacement,0
    .irp i,8,9,10,11
        vpsadbw zmm1,zmm0,[rsp+rcx+displacement]
        vpaddd zmm\i,zmm\i,zmm1
        .set displacement,displacement+64
    .endr
    add ecx,256
    cmp ecx,16384
    jb .Lsum
    reduce
#ifdef K_sieve
    // Exclude 1 and include 2, leaving ceil(n/2) minus marked odds.
    inc edi
    shr edi,1
    sub edi,eax
    mov eax,edi
#endif
    add rsp,16384
    vzeroupper
.Lzero:
    ret
.Lbad:
    mov eax,-1
    ret

#else
    // Rank in the progression 0,d,... is min(size,ceil(key/d))
    // or min(size,floor(key/d)+1) for the strict upper bound.
    // ceil(65536/d)*v fits a dword. For d=3 its excess is
    // 2*v/(3*65536) < 1/3 here. Division by 2 or 4 is exact.
#ifdef K_binarysearch
    .set size,1024
    .set shift,20
    .set queries,512
    mov ecx,3
#elif defined(K_lookup) || defined(K_ceiling)
#ifdef K_lookup
    .set size,4096
    .set shift,18
#else
    .set size,2048
    .set shift,19
#endif
    .set queries,2*size
    mov eax,edi
    mov ecx,3
    xor edx,edx
    div ecx
    lea ecx,[rdx+2]
#else
#error Unknown search
#endif
    lea eax,[rcx+65535]
    xor edx,edx
    div ecx
    vpbroadcastd zmm20,eax
#ifndef K_ceiling
    dec ecx
#endif
    vpbroadcastd zmm21,ecx
    mov edx,size
    vpbroadcastd zmm22,edx
    accumulators
#ifndef K_binarysearch
    mov esi,edi
    shr esi,24
    cmp esi,1
    je .Lascending
    cmp esi,2
    jne .Lrandom
    and edi,queries-1
    add edi,ecx
    imul eax,edi
    shr eax,16
    cmp eax,edx
    cmova eax,edx
    imul eax,eax,queries
    vzeroupper
    ret
.Lascending:
    .pushsection .rodata
    .p2align 6
.Lkeys:
    .set pos,0
    .rept 16
        .long pos
        .set pos,pos+2
    .endr
    .popsection
    vmovdqa32 zmm0,[rip+.Lkeys]
    mov eax,32
    vpbroadcastd zmm1,eax
    mov ecx,queries/16
.Lordered:
    vpaddd zmm2,zmm0,zmm21
    vpaddd zmm0,zmm0,zmm1
    vpmulld zmm2,zmm2,zmm20
    vpsrld zmm2,zmm2,16
    vpminud zmm2,zmm2,zmm22
    vpaddd zmm8,zmm8,zmm2
    dec ecx
    jnz .Lordered
    jmp .Lreduce
#endif
.Lrandom:
    seed_lanes
    mov ecx,queries/64
.macro query i,acc
    vpsrld zmm18,zmm\i,shift
    jump \i
    vpaddd zmm18,zmm18,zmm21
    vpmulld zmm18,zmm18,zmm20
    vpsrld zmm18,zmm18,16
    vpminud zmm18,zmm18,zmm22
    vpaddd zmm\acc,zmm\acc,zmm18
.endm
.Lbatch:
    query 0,8
    query 1,9
    query 2,10
    query 3,11
    dec ecx
    jnz .Lbatch
.Lreduce:
    reduce
    vzeroupper
    ret
#endif
.size bench,.-bench
.section .note.GNU-stack,"",@progbits

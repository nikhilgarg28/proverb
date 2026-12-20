// SysV AMD64. One input buffer of N words. No input-dependent setup
// outside the measured call.
#include "../hand/common.inc"

#if defined(moments)
    accumulators
    mov eax,4095
    vpbroadcastd zmm0,eax
    mov ecx,N/32
.Lnext:
    vpandd zmm1,zmm0,[rdi]
    vpandd zmm2,zmm0,[rdi+64]
    vpaddd zmm8,zmm8,zmm1
    vpaddd zmm9,zmm9,zmm2
    // Each signed halfword pair is (v, 0), with v below 4096.
    vpmaddwd zmm1,zmm1,zmm1
    vpmaddwd zmm2,zmm2,zmm2
    vpaddd zmm10,zmm10,zmm1
    vpaddd zmm11,zmm11,zmm2
    add rdi,128
    dec ecx
    jne .Lnext
    vpaddd zmm12,zmm10,zmm11
    vpxord zmm10,zmm10,zmm10
    vpxord zmm11,zmm11,zmm11
    reduce
    shr eax,3
    mov edx,eax
    accumulators
    vmovdqa32 zmm8,zmm12
    reduce
    add eax,edx
#elif defined(framing)
    mov edx,0xffff0000
    vpbroadcastd zmm0,edx
    xor eax,eax
.Lnext:
    vpcmpud k1,zmm0,[rdi+rax*4],2
    kortestw k1,k1
    jne .Lfound
    add eax,16
    cmp eax,N-1
    jb .Lnext
    cmp DWORD PTR [rdi+rax*4],edx
    adc eax,0
    jmp .Ldone
.Lfound:
    kmovw edx,k1
    tzcnt edx,edx
    add eax,edx
.Ldone:
#elif defined(words)
    mov eax,255
    vpbroadcastd zmm0,eax
    mov eax,32
    vpbroadcastd zmm1,eax
    xor eax,eax
    xor esi,esi
    mov ecx,N/16
.Lnext:
    vpandd zmm2,zmm0,[rdi]
    vpcmpud k1,zmm1,zmm2,1
    kmovw edx,k1
    // Popcount rising edges, including the carry from the previous block.
    lea r8d,[rdx+rdx]
    or r8d,esi
    andn r8d,r8d,edx
    popcnt r8d,r8d
    mov esi,edx
    shr esi,15
    add eax,r8d
    add rdi,64
    dec ecx
    jne .Lnext
#elif defined(drawdown)
    xor eax,eax
    xor edx,edx
    mov ecx,N
.Lnext:
    mov esi,[rdi]
    shr esi,8
    cmp edx,esi
    cmovb edx,esi
    mov r8d,edx
    sub r8d,esi
    cmp eax,r8d
    cmovb eax,r8d
    add rdi,4
    dec ecx
    jne .Lnext
#elif defined(routes)
    xor eax,eax
    mov ecx,N/16
.Lnext:
    .rept 16
        and eax,N-1
        mov eax,[rdi+rax*4]
    .endr
    dec ecx
    jne .Lnext
#elif defined(frequency)
    // Four independent histograms shorten the dependency chain for hot bins.
    sub rsp,1024
    vpxord zmm0,zmm0,zmm0
    .set pos,0
    .rept 16
        vmovdqu32 [rsp+pos],zmm0
        .set pos,pos+64
    .endr
    mov ecx,N/4
.Lnext:
    .irp i,0,1,2,3
        mov eax,[rdi+4*\i]
        shr eax,26
        inc DWORD PTR [rsp+rax*4+256*\i]
    .endr
    add rdi,16
    dec ecx
    jne .Lnext
    .set pos,0
    .irp reg,8,9,10,11
        vmovdqu32 zmm0,[rsp+pos]
        vmovdqu32 zmm1,[rsp+pos+512]
        vpaddd zmm0,zmm0,[rsp+pos+256]
        vpaddd zmm1,zmm1,[rsp+pos+768]
        vpaddd zmm0,zmm0,zmm1
        vpmulld zmm\reg,zmm0,zmm0
        .set pos,pos+64
    .endr
    add rsp,1024
    reduce
#else
#error unknown workload
#endif
    finish

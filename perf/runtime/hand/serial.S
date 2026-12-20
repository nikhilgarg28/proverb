#include "common.inc"
#include "checksum.inc"
.macro advance_word
    imul edi,edi,1664525
    add edi,1013904223
.endm

#if defined(K_fnv1a)
    mov eax,-1
    cmp edi,65536
    ja .Ldone
    mov eax,2166136261
    xor ecx,ecx
    test edi,edi
    jz .Ldone
.Lbyte:
    xor al,cl
    imul eax,eax,16777619
    inc ecx
    cmp ecx,edi
    jb .Lbyte
.Ldone:
#elif defined(K_histogram)
    // The affine generator has period 256 modulo 256 (odd increment,
    // multiplier 1 mod 4). Each low byte occurs exactly 16 times.
    sub rsp,1024
    mov eax,16
    vpbroadcastd zmm0,eax
    .set pos,0
    .rept 16
        vmovdqu32 [rsp+pos],zmm0
        .set pos,pos+64
    .endr
    mov esi,1024
.Lword:
    .rept 4
        advance_word
        mov eax,edi
        shr eax,8
        movzx edx,al
        inc DWORD PTR [rsp+rdx*4]
        movzx edx,ah
        inc DWORD PTR [rsp+rdx*4]
        shr eax,16
        inc DWORD PTR [rsp+rax*4]
    .endr
    dec esi
    jnz .Lword
    checksum rsp,256
    add rsp,1024
    vzeroupper
#elif defined(K_gcd)
    xor eax,eax
    mov esi,1024
.Lpair:
    mov ecx,edi
    shr ecx,16
    advance_word
    mov edx,edi
    shr edx,16
    jz .Ladd
    test ecx,ecx
    jz .Lzero
    tzcnt r8d,ecx
    shrx ecx,ecx,r8d
    tzcnt r9d,edx
    cmp r8d,r9d
    cmova r8d,r9d
.Lodd:
    tzcnt r9d,edx
    shrx edx,edx,r9d
    mov r10d,edx
    sub edx,ecx
    mov r9d,ecx
    cmovb ecx,r10d
    sub r9d,r10d
    cmova edx,r9d
    test edx,edx
    jnz .Lodd
    shlx ecx,ecx,r8d
    jmp .Ladd
.Lzero:
    mov ecx,edx
.Ladd:
    add eax,ecx
    dec esi
    jnz .Lpair
#elif defined(K_queue)
    mov ecx,256
    mov esi,8192
    mov r8d,512
    xor eax,eax
    xor r9d,r9d
.Lpacket:
    advance_word
    mov edx,edi
    shr edx,24
    cmp ecx,edx
    cmovb edx,r9d
    add eax,edx
    sub ecx,edx
    add ecx,97
    cmp ecx,r8d
    cmova ecx,r8d
    dec esi
    jnz .Lpacket
#elif defined(K_grid)
    sub rsp,512
    vpcmpeqd ymm0,ymm0,ymm0
    .set pos,0
    .rept 16
        vmovdqu [rsp+pos],ymm0
        .set pos,pos+32
    .endr
    mov DWORD PTR [rsp],0
    mov esi,128
.Lrow:
    mov eax,-1
    xor ecx,ecx
.Lcell:
    .set pos,0
    .rept 4
        advance_word
        mov edx,edi
        shr edx,24
        mov r8d,[rsp+rcx+pos]
        cmp eax,r8d
        cmova eax,r8d
        add eax,edx
        mov [rsp+rcx+pos],eax
        .set pos,pos+4
    .endr
    add ecx,16
    cmp ecx,512
    jne .Lcell
    dec esi
    jne .Lrow
    add rsp,512
    vzeroupper
#elif defined(K_decimal)
    xor eax,eax
    xor ecx,ecx
    xor r8d,r8d
    mov esi,8192
.Ldigit:
    advance_word
    mov edx,edi
    shr edx,28
    sub edx,4
    lea r9d,[rcx+rcx*4]
    lea r9d,[rdx+r9*2]
    lea r10d,[rax+rcx]
    cmp edx,10
    cmovae eax,r10d
    cmovae r9d,r8d
    mov ecx,r9d
    dec esi
    jnz .Ldigit
    add eax,ecx
#elif defined(K_segments)
    // Compare full words against the last value of the cutoff bucket.
    mov edx,edi
    or edx,0xffffff
    xor eax,eax
    xor ecx,ecx
    xor r8d,r8d
    mov esi,4096
.Lrun:
    .rept 8
        imul edi,edi,22695477
        inc edi
        inc ecx
        cmp edi,edx
        cmovbe ecx,r8d
        cmp eax,ecx
        cmovb eax,ecx
    .endr
    dec esi
    jnz .Lrun
#else
#error Unknown serial kernel
#endif
    ret
.size bench,.-bench
.section .note.GNU-stack,"",@progbits

# SysV x86-64. Return the first byte requiring the scalar JSON parser.
# Signed byte < 32 also flags every non-ASCII byte. Never load past n.
.intel_syntax noprefix
.text
.globl plain_run
.hidden plain_run
.type plain_run, @function
plain_run:
    mov eax, esi
    sub edx, esi
    cmp edx, 32
    jb .Ltail
    vpbroadcastb ymm1, BYTE PTR [rip+.Lspace]
    vpbroadcastb ymm2, BYTE PTR [rip+.Lquote]
    vpbroadcastb ymm3, BYTE PTR [rip+.Lslash]
.p2align 4
.Lscan:
    vmovdqu ymm0, [rdi+rax]
    vpcmpgtb ymm4, ymm1, ymm0
    vpcmpeqb ymm5, ymm2, ymm0
    vpcmpeqb ymm6, ymm3, ymm0
    vpor ymm4, ymm4, ymm5
    vpor ymm4, ymm4, ymm6
    vpmovmskb ecx, ymm4
    test ecx, ecx
    jnz .Lhit
    add eax, 32
    sub edx, 32
    cmp edx, 32
    jae .Lscan
    vzeroupper
.Ltail:
    test edx, edx
    jz .Ldone
.Lbyte:
    movzx ecx, byte ptr [rdi+rax]
    cmp cl, 32
    jl .Ldone
    cmp cl, 34
    je .Ldone
    cmp cl, 92
    je .Ldone
    inc eax
    dec edx
    jnz .Lbyte
.Ldone:
    ret
.Lhit:
    bsf ecx, ecx
    add eax, ecx
    vzeroupper
    ret
.size plain_run, .-plain_run
.section .rodata
.Lspace: .byte 32
.Lquote: .byte 34
.Lslash: .byte 92
.section .note.GNU-stack,"",@progbits

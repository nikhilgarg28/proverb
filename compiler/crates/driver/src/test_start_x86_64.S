# SysV Linux. The system linker enters main, the development linker enters
# pv_test_start with the kernel's initial stack. Both use the same result ABI.
.text
.globl pv_test_start
.type pv_test_start,@function
pv_test_start:
    mov (%rsp), %edi
    lea 8(%rsp), %rsi
    call main
    mov %eax, %edi
    mov $231, %eax
    syscall
    ud2
.size pv_test_start, .-pv_test_start

.globl main
.type main,@function
main:
    cmp $4, %edi
    jne .Lbad_args
    push %rbx
    sub $48, %rsp
    mov %rsi, %rbx
    mov 24(%rbx), %rsi
    mov %rsp, %rdi
    mov $32, %ecx
.Lnonce:
    lodsb
    test %al, %al
    jz .Lfail
    stosb
    loop .Lnonce
    cmpb $0, (%rsi)
    jne .Lfail
    mov 8(%rbx), %rsi
    xor %eax, %eax
    cmpb $0, (%rsi)
    je .Lfail
.Ldigit:
    movzbl (%rsi), %edx
    sub $48, %edx
    cmp $9, %edx
    ja .Lfail
    imul $10, %rax
    jo .Lfail
    add %rdx, %rax
    jo .Lfail
    inc %rsi
    cmpb $0, (%rsi)
    jne .Ldigit
    cmp pv_test_count(%rip), %rax
    jae .Lfail
    lea pv_test_entries(%rip), %rdx
    lea (%rdx,%rax,4), %rdx
    movslq (%rdx), %rax
    add %rdx, %rax
    call *%rax
    # NumericReport is two u32 members returned in rax.
    test %eax, %eax
    jz .Lpass
    cmp $1, %eax
    jne .Lfail
    shr $32, %rax
    movb $70, 32(%rsp)
    mov %eax, 33(%rsp)
    mov $37, %r8d
    jmp .Lframe
.Lpass:
    movw $0x0a50, 32(%rsp)
    mov $34, %r8d
.Lframe:
    mov 16(%rbx), %rdi
    mov $577, %esi  # O_WRONLY | O_CREAT | O_TRUNC
    mov $384, %edx  # 0600
    mov $2, %eax
    syscall
    test %rax, %rax
    js .Lfail
    mov %eax, %edi
    mov %rsp, %rsi
    mov %r8d, %edx
.Lwrite:
    mov $1, %eax
    syscall
    cmp $-4, %rax  # EINTR
    je .Lwrite
    test %rax, %rax
    jle .Lfail
    add %rax, %rsi
    sub %eax, %edx
    jne .Lwrite
    mov $3, %eax
    syscall
    test %rax, %rax
    js .Lfail
    xor %eax, %eax
    jmp .Lreturn
.Lfail:
    mov $2, %eax
.Lreturn:
    add $48, %rsp
    pop %rbx
    ret
.Lbad_args:
    mov $2, %eax
    ret
.size main, .-main
.section .note.GNU-stack,"",@progbits

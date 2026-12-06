# Linux enters with a 16-byte aligned stack. The Cranelift main adapter
# takes no arguments. This startup is used only for self-contained objects.
.section .text
.globl _start
.type _start,@function
_start:
    call main
    mov %eax, %edi
    mov $231, %eax
    syscall
    ud2
.size _start, .-_start

# Compiler-private fatal check. Report the static message and terminate with
# SIGABRT, even if the caller inherited a blocked or ignored disposition.
.Lproverb_dev_abort:
    cmp $PROVERB_ABORT_MESSAGE_COUNT, %edi
    jae .Lsignal_abort
    lea .Lproverb_abort_messages(%rip), %rax
    movslq (%rax,%rdi,8), %rsi
    mov 4(%rax,%rdi,8), %edx
    add %rax, %rsi
    mov $2, %edi
.Lwrite_abort:
    mov $1, %eax                 # write
    syscall
    cmp $-4, %rax                # EINTR
    je .Lwrite_abort
    test %rax, %rax
    jle .Lsignal_abort
    add %rax, %rsi
    sub %rax, %rdx
    jne .Lwrite_abort
.Lsignal_abort:
    mov $6, %edi                 # SIGABRT
    lea .Ldefault_action(%rip), %rsi
    xor %edx, %edx
    mov $8, %r10d                # kernel sigset size
    mov $13, %eax                # rt_sigaction
    syscall
    mov $1, %edi                 # SIG_UNBLOCK
    lea .Labort_mask(%rip), %rsi
    mov $14, %eax                # rt_sigprocmask
    syscall
    mov $39, %eax                # getpid
    syscall
    mov %eax, %edi
    mov $186, %eax               # gettid
    syscall
    mov %eax, %esi
    mov $6, %edx                 # SIGABRT
    mov $234, %eax               # tgkill
    syscall
    mov $134, %edi
    mov $231, %eax               # exit_group if signaling is unavailable
    syscall
    ud2
.Lproverb_dev_abort_end:
.include "proverb-abort.inc"

.section .rodata
.p2align 3
.Ldefault_action:
    .quad 0, 0, 0, 0             # SIG_DFL, flags, restorer, mask
.Labort_mask:
    .quad 1 << (6 - 1)
.section .note.GNU-stack,"",@progbits

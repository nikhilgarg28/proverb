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
.section .note.GNU-stack,"",@progbits

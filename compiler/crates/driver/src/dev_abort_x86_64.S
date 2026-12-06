# The platform-linker fallback uses libc to report the same fatal check.
# Cranelift passes an index into the shared diagnostic table.
.text
.Lproverb_dev_abort:
    sub $8, %rsp
    cmp $PROVERB_ABORT_MESSAGE_COUNT, %edi
    jae .Lhost_abort
    lea .Lproverb_abort_messages(%rip), %rax
    movslq (%rax,%rdi,8), %rdi
    add %rax, %rdi
    mov stderr@GOTPCREL(%rip), %rsi
    mov (%rsi), %rsi
    call fputs@PLT
.Lhost_abort:
    call abort@PLT
    ud2
.Lproverb_dev_abort_end:
#include "proverb-abort.inc"
.section .note.GNU-stack,"",@progbits

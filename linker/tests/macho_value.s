.text
.p2align 2
.globl _dispatch
_dispatch:
    adrp x16, _pointer@PAGE
    add x16, x16, _pointer@PAGEOFF
    ldr x16, [x16]
    br x16

.section __TEXT,__const
.p2align 2
.globl _answer
_answer:
    .long 42

.data
.p2align 3
.globl _pointer
_pointer:
    .quad _value

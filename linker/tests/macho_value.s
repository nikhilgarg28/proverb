.text
.p2align 2
.globl _dispatch
_dispatch:
    adrp x16, _value@PAGE
    add x16, x16, _value@PAGEOFF
    br x16

.section __TEXT,__const
.p2align 2
.globl _answer
_answer:
    .long 42

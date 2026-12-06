// The exported entry lies after the first instruction in its contribution.
.text
.p2align 2
nop
.globl _main
_main:
    b _dispatch
.globl _value
_value:
    adrp x16, _answer@PAGE
    ldr w0, [x16, _answer@PAGEOFF]
    ret

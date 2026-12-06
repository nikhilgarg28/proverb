// The exported entry lies after the first instruction in its contribution.
.text
.p2align 2
nop
.globl _main
_main:
    b _dispatch
.globl _value
_value:
    mov w0, #42
    ret

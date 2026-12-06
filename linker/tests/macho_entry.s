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
Lvalue_end:

.section __LD,__compact_unwind,regular,debug
.p2align 3
.quad _value
.long Lvalue_end-_value
.long 0x02000000
.quad 0
.quad 0

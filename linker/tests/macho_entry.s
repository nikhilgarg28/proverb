// The exported entry lies after the first instruction in its contribution.
.text
.p2align 2
nop
.globl _main
_main:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl _dispatch
    ldp x29, x30, [sp], #16
    ret
Lmain_end:
.globl _value
_value:
    sub sp, sp, #32
    adrp x16, _answer@PAGE
    ldr w0, [x16, _answer@PAGEOFF]
    add sp, sp, #32
    ret
Lvalue_end:

.section __LD,__compact_unwind,regular,debug
.p2align 3
.quad _value
.long Lvalue_end-_value
.long 0x02002000
.quad 0
.quad 0

.quad _main
.long Lmain_end-_main
.long 0x04000000
.quad 0
.quad 0

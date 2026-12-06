// An instruction before the entry checks symbol-to-file-offset translation.
.text
.p2align 2
nop
.globl _main
_main:
    mov w0, #42
    ret

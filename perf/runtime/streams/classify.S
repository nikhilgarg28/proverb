// SysV x86-64. Tables generated from the independent Python reference.
.intel_syntax noprefix
.section .rodata
.balign 64
.digits:
.incbin "digits.bin"
.width:
.incbin "width.bin"
.hex:
.incbin "hex.bin"
.pack:
.set i,0
.rept 16
.byte i+2,i+1,i
.set i,i+4
.endr
.zero 16
.pairs: .long 0x01400140
.quads: .long 0x00011000

.text
.global packet
packet:
    cmp edx,2097152
    ja .error
    xor eax,eax
    test edx,edx
    jz .end
    lea r8,[rip+.width]
    add rdx,rdi
.pnext:
    movzx ecx,BYTE PTR [rdi]
    test cl,cl
    js .longer
    inc rdi
.pstore:
    mov [rsi+rax],cl
    inc eax
    cmp rdi,rdx
    jb .pnext
.end:
    ret
.longer:
    movzx r9d,BYTE PTR [r8+rcx]
    test r9d,r9d
    jz .error
    add rdi,r9
    cmp rdi,rdx
    jbe .pstore
.error:
    mov eax,-1
    ret

// AVX-512 VBMI. Two 64-byte registers cover ASCII. The input's
// high bit is separate because vpermi2b only sees seven bits.
.macro tables
    lea rcx,[rip+.digits]
    vmovdqa64 zmm0,[rcx]
    vmovdqa64 zmm1,[rcx+64]
.endm

.global dense
dense:
    cmp edx,2097152
    ja .error
    lea rcx,[rip+.digits]
    lea r9,[rip+.hex]
    cmp r8d,5
    cmove rcx,r9
    lea r9,[rip+.width]
    cmp r8d,6
    jne .ascii
    // MessagePack's low half is constant 1. Swap the role of the halves.
    add r9,128
    mov rcx,r9
    mov r10d,1
    vpbroadcastb zmm3,r10d
    vpternlogd zmm4,zmm4,zmm4,255
    jmp .start
.ascii:
    vpternlogd zmm3,zmm3,zmm3,255
    vpxord zmm4,zmm4,zmm4
.start:
    vmovdqa64 zmm0,[rcx]
    vmovdqa64 zmm1,[rcx+64]
    xor eax,eax
    cmp edx,64
    jb .dtail

.macro classify
    vpxord zmm5,zmm2,zmm4
    vpmovb2m k1,zmm5
    vpermi2b zmm2,zmm0,zmm1
    vmovdqu8 zmm2{k1},zmm3
.endm
.dloop:
    vmovdqu8 zmm2,[rdi+rax]
    classify
    vmovdqu8 [rsi+rax],zmm2
    add eax,64
    sub edx,64
    cmp edx,64
    jae .dloop
.dtail:
    test edx,edx
    jz .done
    mov ecx,edx
    mov r8,-1
    shl r8,cl
    not r8
    kmovq k2,r8
    vmovdqu8 zmm2{k2}{z},[rdi+rax]
    classify
    vmovdqu8 [rsi+rax]{k2},zmm2
    add eax,edx
.done:
    vzeroupper
    ret

.global decode
decode:
    cmp edx,2097152
    ja .error
    test dl,3
    jnz .error
    tables
    xor eax,eax
    cmp edx,64
    jb .tail
    vpbroadcastd zmm4,[rip+.pairs]
    vpbroadcastd zmm5,[rip+.quads]
    vmovdqu8 zmm6,[rip+.pack]
    mov r8,0xffffffffffff
    kmovq k2,r8
.loop:
    vmovdqu8 zmm2,[rdi]
    vmovdqa64 zmm3,zmm2
    vpermi2b zmm2,zmm0,zmm1
    vpord zmm3,zmm3,zmm2
    vpmovb2m k1,zmm3
    kortestq k1,k1
    jnz .bad
    vpmaddubsw zmm2,zmm2,zmm4
    vpmaddwd zmm2,zmm2,zmm5
    vpermb zmm2,zmm6,zmm2
    vmovdqu8 [rsi+rax]{k2},zmm2
    add rdi,64
    add eax,48
    sub edx,64
    cmp edx,64
    jae .loop
.tail:
    vzeroupper
    test edx,edx
    jz .end
.quartet:
    xor r9d,r9d
    .irp offset,0,1,2,3
    movzx r8d,BYTE PTR [rdi+\offset]
    movzx r8d,BYTE PTR [rcx+r8]
    cmp r8d,63
    ja .error
    shl r9d,6
    or r9d,r8d
    .endr
    bswap r9d
    shr r9d,8
    mov [rsi+rax],r9w
    shr r9d,16
    mov [rsi+rax+2],r9b
    add rdi,4
    add eax,3
    sub edx,4
    jnz .quartet
    ret
.bad:
    vzeroupper
    jmp .error
.section .note.GNU-stack,"",@progbits

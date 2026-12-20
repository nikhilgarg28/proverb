# SysV x86-64. Exact-length loads, including the final partial vector.
# x and y are disjoint, n is a u32. Only decimal requires a multiple of 8.
.intel_syntax noprefix
.text
.macro start name
.globl \name
.type \name,@function
.p2align 5
\name:
    xor eax,eax
    mov edx,edx
    test edx,edx
    jz .Ldone
.endm
.macro byteconst reg,value
    mov ecx,\value
    vpbroadcastb \reg,ecx
.endm
.macro counted name
start \name
.ifc \name,json
    byteconst zmm1,32
    byteconst zmm2,123
    byteconst zmm3,125
    byteconst zmm4,44
    byteconst zmm5,58
.endif
.ifc \name,csv
    byteconst zmm1,44
    byteconst zmm2,10
    byteconst zmm3,34
.endif
.ifc \name,base64
    byteconst zmm1,32
    byteconst zmm2,97
    byteconst zmm3,25
    byteconst zmm4,48
    byteconst zmm5,9
    byteconst zmm6,43
    byteconst zmm7,47
.endif
    kxnorq k7,k7,k7
.p2align 4
1:  cmp edx,64
    jae 2f
    mov r8,-1
    bzhi r8,r8,rdx
    kmovq k7,r8
2:  vmovdqu8 zmm0{k7}{z},[rdi]
.ifc \name,json
    # '[' and '{' differ only by bit five, as do ']' and '}'.
    vpord zmm6,zmm0,zmm1
    vpcmpeqb k1,zmm6,zmm2
    vpcmpeqb k2,zmm6,zmm3
    vpcmpeqb k3,zmm0,zmm4
    vpcmpeqb k4,zmm0,zmm5
    korq k1,k1,k2
    korq k3,k3,k4
    korq k1,k1,k3
.endif
.ifc \name,csv
    vpcmpeqb k1,zmm0,zmm1
    vpcmpeqb k2,zmm0,zmm2
    vpcmpeqb k3,zmm0,zmm3
    korq k1,k1,k2
    korq k1,k1,k3
.endif
.ifc \name,base64
    vpord zmm8,zmm0,zmm1
    vpsubb zmm8,zmm8,zmm2
    vpsubb zmm9,zmm0,zmm4
    vpcmpleub k1,zmm8,zmm3
    vpcmpleub k2,zmm9,zmm5
    vpcmpeqb k3,zmm0,zmm6
    vpcmpeqb k4,zmm0,zmm7
    korq k1,k1,k2
    korq k3,k3,k4
    korq k1,k1,k3
.endif
.ifc \name,ascii
    vpmovb2m k1,zmm0
.endif
    # Padding zeros never contribute to these counts.
    kmovq rcx,k1
    popcnt rcx,rcx
    add eax,ecx
    add rdi,64
    sub edx,64
    ja 1b
    jmp .Ldone
.endm
counted json
counted csv
counted base64
counted ascii

.macro first name
start \name
    kxnorq k7,k7,k7
1:  cmp edx,64
    jae 2f
    mov r8,-1
    bzhi r8,r8,rdx
    kmovq k7,r8
2:  vmovdqu8 zmm0{k7}{z},[rdi+rax]
.ifc \name,lz
    vpcmpneqb k1{k7},zmm0,[rsi+rax]
.else
    vptestnmb k1{k7},zmm0,zmm0
.endif
    kortestq k1,k1
    jnz 3f
    add eax,64
    sub edx,64
    ja 1b
    add eax,edx
    jmp .Ldone
3:  kmovq rcx,k1
    tzcnt rcx,rcx
    add eax,ecx
    jmp .Ldone
.endm
first lz
first probe

.macro reduce
    vextracti64x4 ymm1,zmm0,1
    vpaddd ymm0,ymm0,ymm1
    vextracti128 xmm1,ymm0,1
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,78
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,177
    vpaddd xmm0,xmm0,xmm1
    vmovd eax,xmm0
    jmp .Ldone
.endm
start ring
.globl image
.set image,ring
    vpxord zmm0,zmm0,zmm0
    vpxord zmm1,zmm1,zmm1
    kxnorq k7,k7,k7
1:  cmp edx,64
    jae 2f
    mov r8,-1
    bzhi r8,r8,rdx
    kmovq k7,r8
2:  vmovdqu8 zmm2{k7}{z},[rdi]
    vpsadbw zmm2,zmm2,zmm1
    vpaddd zmm0,zmm0,zmm2
    add rdi,64
    sub edx,64
    ja 1b
    reduce

start dot
    vpxord zmm0,zmm0,zmm0
    kxnorq k7,k7,k7
1:  cmp edx,32
    jae 2f
    mov r8,-1
    bzhi r8,r8,rdx
    kmovd k7,r8d
2:  vpmovzxbw zmm1{k7}{z},[rdi]
    vpmovzxbw zmm2{k7}{z},[rsi]
    vpmaddwd zmm1,zmm1,zmm2
    vpaddd zmm0,zmm0,zmm1
    add rdi,32
    add rsi,32
    sub edx,32
    ja 1b
    reduce

# Eight ASCII digits per value, already validated. Each pair <= 99,
# each group of four <= 9999. The saturated operations are exact.
start decimal
    vpxord zmm0,zmm0,zmm0
    byteconst zmm1,48
    mov ecx,0x010a
    vpbroadcastw zmm2,ecx
    mov ecx,0x10064
    vpbroadcastd zmm3,ecx
    mov ecx,0x12710
    vpbroadcastd zmm4,ecx
    kxnorq k7,k7,k7
1:  cmp edx,64
    jae 2f
    mov r8,-1
    bzhi r8,r8,rdx
    kmovq k7,r8
2:  vmovdqu8 zmm5{k7}{z},[rdi]
    vpsubb zmm5{k7}{z},zmm5,zmm1
    vpmaddubsw zmm5,zmm5,zmm2
    vpmaddwd zmm5,zmm5,zmm3
    vpmovdw ymm6,zmm5
    vpmaddwd ymm6,ymm6,ymm4
    vpaddd ymm0,ymm0,ymm6
    add rdi,64
    sub edx,64
    ja 1b
    reduce
.Ldone:
    vzeroupper
    ret
.section .note.GNU-stack,"",@progbits

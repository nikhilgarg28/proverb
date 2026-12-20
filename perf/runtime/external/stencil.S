// SysV x86-64. Read exactly the caller's byte array.
.intel_syntax noprefix
.text
.global bench
.type bench,@function
.p2align 5
bench:
#ifdef AVX2
#define LANES 16
#define V(i) ymm##i
#define LOAD vmovdqu
#else
#define LANES 32
#define V(i) zmm##i
#define LOAD vmovdqu16
#endif
#ifdef ridge
    // 8192 real edges, with no edge before the first one.
    xor eax,eax
    xor edx,edx
    lea rcx,[rdi+8192]
#ifdef AVX2
    mov esi,128
    vmovd xmm3,esi
    vpbroadcastb ymm3,xmm3
#endif
.p2align 5
.Ledges:
#ifdef AVX2
    vpxor ymm0,ymm3,[rdi]
    vpxor ymm1,ymm3,[rdi+1]
    vpcmpgtb ymm0,ymm1,ymm0
    vpmovmskb esi,ymm0
    mov r8d,esi
    shld r8d,edx,1
    andn r8d,esi,r8d
    popcnt r8d,r8d
#else
    vmovdqu8 zmm0,[rdi+1]
    vpcmpnleub k1,zmm0,[rdi]
    kmovq rsi,k1
    mov r8,rsi
    shld r8,rdx,1
    andn r8,rsi,r8
    popcnt r8,r8
#endif
    mov rdx,rsi
    add eax,r8d
    add rdi,2*LANES
    cmp rdi,rcx
    jne .Ledges
#else
#if defined(triad) || defined(mix)
#ifdef triad
    // 4112 windows. Process the last 16 with one YMM register.
    lea rcx,[rdi+4096]
    vpxor xmm4,xmm4,xmm4
    vpxor xmm5,xmm5,xmm5
.macro tri off, acc, a, b, c
    vpmovzxbw \a,[rdi+\off]
    vpmovzxbw \b,[rdi+\off+1]
    vpmovzxbw \c,[rdi+\off+2]
    vpaddw \a,\a,\c
    vpaddw \b,\b,\c
    vpaddw \a,\a,\b
    vpsllw \a,\a,1
    vpaddw \a,\a,\b
    vpsrlw \a,\a,4
    vpaddw \acc,\acc,\a
.endm
.p2align 5
.Ltri:
    tri 0,V(4),V(0),V(1),V(2)
    tri LANES,V(5),V(0),V(1),V(2)
    add rdi,2*LANES
    cmp rdi,rcx
    jne .Ltri
    vpxor xmm3,xmm3,xmm3
    tri 0,ymm3,ymm0,ymm1,ymm2
    vpaddw V(4),V(4),V(3)
#else
    // Split the 8192 outputs between two sums. At 16 lanes the
    // maximum is (8192/32)*255 = 65280, so widen before combining.
    lea rcx,[rdi+8192]
    vpxor xmm4,xmm4,xmm4
    vpxor xmm5,xmm5,xmm5
.macro filter off, acc
    vpmovzxbw V(0),[rdi+\off]
    vpmovzxbw V(1),[rdi+\off+1]
    vpmovzxbw V(2),[rdi+\off+2]
    vpmovzxbw V(3),[rdi+\off+3]
    vpaddw V(0),V(0),V(2)
    vpaddw V(1),V(1),V(3)
    vpaddw V(1),V(1),V(2)
    vpsllw V(1),V(1),1
    vpaddw V(0),V(0),V(1)
    vpsrlw V(0),V(0),3
    vpaddw \acc,\acc,V(0)
.endm
.p2align 5
.Lmix:
    filter 0,V(4)
    filter LANES,V(5)
    add rdi,2*LANES
    cmp rdi,rcx
    jne .Lmix
#endif
#ifdef AVX2
    vextracti128 xmm2,ymm4,1
    vextracti128 xmm3,ymm5,1
    vpmovzxwd ymm0,xmm4
    vpmovzxwd ymm1,xmm5
    vpmovzxwd ymm2,xmm2
    vpmovzxwd ymm3,xmm3
#else
    vextracti64x4 ymm2,zmm4,1
    vextracti64x4 ymm3,zmm5,1
    vpmovzxwd zmm0,ymm4
    vpmovzxwd zmm1,ymm5
    vpmovzxwd zmm2,ymm2
    vpmovzxwd zmm3,ymm3
#endif
    vpaddd V(0),V(0),V(1)
    vpaddd V(2),V(2),V(3)
    vpaddd V(0),V(0),V(2)
    xor eax,eax
#else
#ifdef GENERATED
#define N 4096
#define STEPS 16
#elif defined(spread)
#define N 4099
#define STEPS 6
#else
#define N 3077
#define STEPS 4
#endif
    mov r11,rsp
    sub rsp,4*N+128
    and rsp,-64
    mov rsi,rsp
    lea rdx,[rsp+2*N+64]
    xor ecx,ecx
#ifdef GENERATED
    // Lane j starts at stride*j. A stride times 32 advances the block.
    // The source XOR with a right shift cannot affect the high byte.
    .pushsection .rodata
    .p2align 6
.Lindices:
    .long 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .popsection
    vpbroadcastd zmm1,edi
    vpmulld zmm2,zmm1,[rip+.Lindices]
    vpslld zmm1,zmm1,4
    vpaddd zmm3,zmm2,zmm1
    vpslld zmm1,zmm1,1
.Lgenerate:
    vpsrld zmm4,zmm2,24
    vpsrld zmm5,zmm3,24
    vpaddd zmm2,zmm2,zmm1
    vpaddd zmm3,zmm3,zmm1
    vpmovdw [rsi+2*rcx],zmm4
    vpmovdw [rsi+2*rcx+32],zmm5
    add rcx,32
    cmp rcx,N
    jne .Lgenerate
#else
.Linit:
    vpmovzxbw V(0),[rdi+rcx]
    LOAD [rsi+2*rcx],V(0)
    add rcx,LANES
    cmp rcx,(N/LANES)*LANES
    jne .Linit
    vpmovzxbw V(0),[rdi+N-LANES]
    LOAD [rsi+2*(N-LANES)],V(0)
#endif
    mov WORD PTR [rsi],0
    mov WORD PTR [rdx],0
    mov WORD PTR [rsi+2*N-2],0
    mov WORD PTR [rdx+2*N-2],0
    mov edi,STEPS
.macro step
    LOAD V(0),[rsi+rcx]
#ifdef spread
    LOAD V(1),[rsi+rcx+2]
    vpaddw V(0),V(0),[rsi+rcx+4]
#else
    LOAD V(1),[rsi+rcx+4]
    vpaddw V(0),V(0),[rsi+rcx+2]
#endif
    vpsllw V(1),V(1),1
    vpaddw V(0),V(0),V(1)
    vpsrlw V(0),V(0),2
    LOAD [rdx+rcx+2],V(0)
.endm
.Lpass:
    xor ecx,ecx
.p2align 5
.Lstep:
    step
    add rcx,2*LANES
    cmp rcx,2*((N-2)/LANES)*LANES
    jne .Lstep
    mov ecx,2*(N-2-LANES)
    step
    xchg rsi,rdx
    dec edi
    jnz .Lpass
    vpxor xmm0,xmm0,xmm0
    mov eax,1
    vmovd xmm1,eax
    vpbroadcastw V(1),xmm1
    xor ecx,ecx
.Lsum:
    vpmaddwd V(2),V(1),[rsi+2*rcx]
    vpaddd V(0),V(0),V(2)
    add rcx,LANES
    cmp rcx,(N/LANES)*LANES
    jne .Lsum
    xor eax,eax
#if N % LANES
.Llast:
    movzx edx,WORD PTR [rsi+2*rcx]
    add eax,edx
    inc ecx
    cmp ecx,N
    jne .Llast
#endif
    mov rsp,r11
#endif
#ifndef AVX2
    vextracti64x4 ymm1,zmm0,1
    vpaddd ymm0,ymm0,ymm1
#endif
    vextracti128 xmm1,ymm0,1
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,0x4e
    vpaddd xmm0,xmm0,xmm1
    vpshufd xmm1,xmm0,0xb1
    vpaddd xmm0,xmm0,xmm1
    vmovd ecx,xmm0
    add eax,ecx
#endif
    vzeroupper
    ret
.size bench,.-bench
.section .note.GNU-stack,"",@progbits

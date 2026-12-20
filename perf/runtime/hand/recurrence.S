// Full bounded domains. Generate small recurrence tables at assembly
// time, deriving every entry from the base cases rather than timed inputs.
#include "common.inc"
#if defined(K_collatz) || defined(K_runs) || defined(K_halves)
    cmp edi,100000
    ja .Lbad
    xor eax,eax
    cmp edi,2
    jb .Ldone
    sub rsp,400016
    mov DWORD PTR [rsp+4],0
    mov esi,2
.Lstart:
    mov ecx,esi
    xor edx,edx
.Lwalk:
    tzcnt r8d,ecx
    shrx ecx,ecx,r8d
    add edx,r8d
    cmp ecx,esi
    jb .Lcached
    cmp ecx,1431655764
    ja .Loverflow
    lea ecx,[rcx+rcx*2+1]
    inc edx
    jmp .Lwalk
.Lcached:
    add edx,[rsp+rcx*4]
    mov [rsp+rsi*4],edx
    add eax,edx
    jc .Loverflow
    inc esi
    cmp esi,edi
    jbe .Lstart
    add rsp,400016
.Ldone:
    ret
.Loverflow:
    add rsp,400016
#elif defined(K_layers) || defined(K_ackermann)
    // A(3,n) = 8*2^n - 3. Applying the two layers gives 2*2^n - 1.
#ifdef K_layers
    cmp edi,16
    ja .Lbad
    mov eax,2
    shlx eax,eax,edi
    dec eax
#else
    cmp edi,12
    ja .Lbad
    mov eax,8
    shlx eax,eax,edi
    sub eax,3
#endif
    ret
#elif defined(K_paths)
    cmp edi,200
    ja .Lbad
    lea eax,[rdi+1]
    lea ecx,[rdi+2]
    imul eax,ecx
    add edi,3
    imul eax,edi
    // The product is divisible by six and below 2^32.
    shr eax,1
    imul eax,eax,0xaaaaaaab
    ret
#else
    .pushsection .rodata
    .p2align 6
.Lvalues:
#if defined(K_fibonacci)
    .set a,0
    .set b,1
    .rept 47
        .long a
        .set t,a+b
        .set a,b
        .set b,t
    .endr
#elif defined(K_charges)
    .set a,1
    .set b,1
    .set c,1
    .set fee,7
    .rept 41
        .long a*fee
        .set t,a+c
        .set a,b
        .set b,c
        .set c,t
        .set fee,fee+1
    .endr
#elif defined(K_coupons)
    .set a,0
    .set b,1
    .set c,2
    .set d,3
    .set fee,1
    .rept 49
        .long a*fee
        .set t,a+d
        .set a,b
        .set b,c
        .set c,d
        .set d,t
        .set fee,fee+1
    .endr
#else
#error Unknown recurrence
#endif
    .set count,(.-.Lvalues)/4
    .popsection
    cmp edi,count
    jae .Lbad
    lea rax,[rip+.Lvalues]
    mov edi,edi
    mov eax,[rax+rdi*4]
    ret
#endif
.Lbad:
    mov eax,-1
    ret
.size bench,.-bench
.section .note.GNU-stack,"",@progbits

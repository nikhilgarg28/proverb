# RFC 0121: Asm code

- **Status:** proposed
- **Issue:** issues/asm-code.md
- **Supersedes:** none

## Summary

```
let (sum, high) = asm {
    cpu.rdx = x;
    cpu.rcx = y;
    cpu.rax = z;
    mulx(&mut cpu.r9, &mut cpu.r8, cpu.rcx);    // mulx r9, r8, rcx
    add(&mut cpu.rax, cpu.r8);                  // add rax, r8
    (cpu.rax, cpu.r9)
};
```

This is in a function that has a proof that the CPU has `mulx`. An `asm` block names the machine
instructions to run and the registers they use. Each instruction is a function with a contract,
an `asm fn`, so asm code is proved with the contracts, borrows and proofs that other code has.
The compiler emits exactly the instructions written, and chooses only those for a move such as
`cpu.rdx = x`.

One rule is new in kind: what a register holds follows the last write to it. The rest
reuses places, borrows, `needs`, `gives` and kept bindings.

Accepting this RFC authorizes [chapter 121](../../spec/121-proposed-asm-code.md): the two
syntactic forms, the module `std::arch` with trusted instructions for x86-64 and aarch64, and
the revisions of existing rules listed at that chapter's end. It narrows one recorded decision,
"no pointer-integer casts": asm code may read a pointer's address as a number. Nothing makes a
pointer of a number, as before.

This PR is design only. Nothing here is built. A throwaway prototype
applied the register rules to the programs named under "What was tried", and
nothing else has run.

## Motivation

Shipped libraries write some code in assembly: sums of long numbers that pass a carry from word to
word, wide multiplication, vector code that rearranges its elements, branch-free code that has to
stay so, and loops whose registers are chosen by hand. The premise of this RFC is that AI agents
will write such code well, for a given CPU. In C and Rust it is a string that the compiler does
not understand, inside `unsafe`.

This is libgcrypt's addition of two big numbers. Its loop keeps the carry in the CPU's carry flag
from round to round. `rcx` counts from `-n` up to 0:

```
fn add_n(r: &mut [u64], a: &[u64], b: &[u64], n: u64) -> (k: u64)
    needs(@(0 < n), @(r.len() === n), @(a.len() === n), @(b.len() === n))
{
    asm {
        cpu.rsi = a.ptr(); cpu.rdi = r.ptr(); cpu.rdx = b.ptr(); cpu.rcx = n;
        lea(&mut cpu.rsi, cpu.rsi.index(cpu.rcx, 8));
        lea(&mut cpu.rdi, cpu.rdi.index(cpu.rcx, 8));
        lea(&mut cpu.rdx, cpu.rdx.index(cpu.rcx, 8));
        neg(&mut cpu.rcx);
        zero(&mut cpu.rax);                                     // xor eax, eax
        let mut i: Nat = 0;                                     // this round's limb; no code
        let mut at: @(cpu.rcx + n === 18446744073709551616 + i) = _;
        loop {
            mov(&mut cpu.rax, cpu.rsi.index(cpu.rcx, 8).mem(&a[i]));
            mov(&mut cpu.r10, cpu.rdx.index(cpu.rcx, 8).mem(&b[i]));
            adc(&mut cpu.rax, cpu.r10);
            mov(cpu.rdi.index(cpu.rcx, 8).mem(&mut r[i]), cpu.rax);
            inc(&mut cpu.rcx);                                  // leaves the carry alone
            if equal() { break; }                               // jne to the top
            let on: @(cpu.rcx !== 0) = _;                       // no code, nor below
            i = i + 1;
            at = _;
        }
        mov(&mut cpu.rax, cpu.rcx);
        adc(&mut cpu.rax, cpu.rax);
        cpu.rax
    }
}
```

The machine code is the 13 instructions that libgcrypt ships. Every load and store is proved to
be inside its slice, once today's search limits are raised ("What was tried"). If someone puts an
instruction between `adc` and the next round that changes the carry, the carry holds nothing, and
reading it is an error, or it holds another value. This version does not state that the
result is the sum. A contract that does would catch the second case.

## Design

### Registers are places

In an `asm` block, `cpu.rax` is a place, like a field of a struct. It is borrowed and
named as one: `&mut cpu.rax` lends it to an instruction, and `let acc = &mut
cpu.rax;` gives it a name. There is one `rax`, so ordinary borrowing already says
that two values cannot be in it at once.

`cpu` comes with the block, as `self` comes with a method. It is not a value. A
program cannot store it, pass it on or make one, so registers never leave asm code.
The stack pointer has no field.

### What a register holds

The type of `cpu.rax` is `Rax<T>`, where `T` is what it holds now. A write sets `T`:

```
cpu.rax = xs.ptr();                             // Rax<Ptr<u64>>
mov(&mut cpu.rax, cpu.rax.mem(&xs[0]));         // Rax<u64>
```

A register starts with nothing readable, and a call may leave it so. Reading it
then is an error that says why. This is how the compiler already treats `let x: u64;`,
with the type added.

A register has no tag, so an enum of what it may hold would need a run-time value that
does not exist. The point in the program always knows. Three questions are left, and each
has one answer.

**An instruction reads another type.** The bits are what they are, so reading a
`u64` as a `u32` or a `[u32; 4]` as a `[u8; 16]` is allowed and costs nothing. The value
is what `transmute` of RFC 0111 gives. For a type like `bool`, not every byte is a
value, so it takes a proof. No number is ever read as a pointer. This is implicit where a
parameter asks for a type, because it happens at every ninth instruction in shipped x86-64
code. A read that drops a part of the value is not implicit. As with `as`, either a
proof says that the value fits, or the program writes `cpu.rcx.read<u32>()`. An instruction that finds
its register itself can be given such a part by name: `let count = &cpu.rcx.read<u8>();`. About one in
five of the x86-64 functions that fit, and one in nine for aarch64, has such a read, half of them one or two.

**An instruction writes a part.** `Gpr<u32, 8>` is a register with a `u32` in its lowest
bytes and zeros up to the 8th. That is what a 32-bit instruction leaves on x86-64 and
aarch64. `Gpr<u8>` says that one byte is known and nothing about the others, which is what
`mov8` leaves. A later read may use only the known bytes. The difference is in the
signature of each instruction, so the language needs no table of CPU quirks.

**Paths meet.** Where both leave the same type, it stays. Where the types differ, an unsigned
integer as wide as the wider one stays, if both paths know that many bytes. Otherwise nothing stays.

### Instructions are functions

In the listings here `2^64` stands for the number written out, since the language has no such operator.

```
asm fn mulx(hi: &mut Gpr, lo: &mut Gpr, b: Place<u64>)
    needs(a: Rdx<u64>, @Has(Bmi2))
    gives(hi: Gpr<u64>, lo: Gpr<u64>, @(final!(lo) + final!(hi) * 2^64 === a * b));
```

- **`Gpr`** is any general register, chosen by the caller. Written without a type, the
  function cannot read it before it writes it.
- **`needs`** lists the registers that the instruction fixes, here `rdx`, and flags. A call
  does not repeat them. There is only one `rdx`, so the call cannot find a wrong one.
- **`gives`** says what each register holds afterwards. If a register is taken without a type and
  `gives` does not mention it, the function only used it for its own work, and the caller cannot
  read it.

A program's own `asm fn` looks the same and has a body:

```
asm fn mul_add(acc: &mut Gpr<u64>, hi: &mut Gpr, t: &mut Gpr, b: Gpr<u64>)
    needs(a: Rdx<u64>, f: &mut Flags, @Has(Bmi2), @(a * b + acc < 2^64))
    gives(hi: Gpr<u64>, @(final!(acc) === acc + a * b))
{
    mulx(&mut hi, &mut t, b);
    add(&mut acc, t);
}
```

It is checked once, for every choice of registers. It sees only the registers in its
signature. A call puts the body in place: there is one form of call, no
call instruction and nothing to choose. The cost is code size, and that an `asm fn`
cannot call itself.

`&`, `&mut` and no mark mean what they do elsewhere, with one addition that hardware
needs. An instruction reads its inputs before it writes, so a register that it takes with no
mark may also be one that it writes: `add(&mut cpu.rax, cpu.rax)`. A function with a body
reads its inputs at any time, so there they are held for the whole call.

### Operands and memory

A register alone never gives access to memory. A memory operand is an address and a right:

```
mov(&mut cpu.rax, cpu.rdi.index(cpu.rcx, 8).at(16).mem(&xs[i]));    // mov rax, [rdi+rcx*8+16]
```

`&xs[i]` is an ordinary borrow. It emits nothing, its bound is proved, and so is that the
address is that of `xs[i]`. A `Grant` can stand in the place of the borrow. A constant table is a `static`, whose type has the
`align` that the instruction needs: `MASK.mem(&MASK)`. So a pointer
still means nothing without its permission, and a wrong address is a failed proof. Arithmetic on
a pointer gives a number, which is good for an address and is never a pointer again.

An `asm fn` of your own takes a pointer in a register, and the right to the memory beside it, which
emits nothing:

```
asm fn third(d: &mut Gpr, at: Gpr<Ptr<u64>>, xs: &[u64])
    needs(@(2 < xs.len()), @(at.read<usize>() === addr!(xs)))
    gives(d: Gpr<u64>, @(final!(d) === xs[2]))
{
    mov(&mut d, at.at(16).mem(&xs[2]));
}
```

`Value<T>` takes a register, a memory operand or a constant, `Place<T>` the first two. Where
an instruction cannot encode a combination, or faults on it, its `needs` says so:

```
needs(@imm32(operand!(s)), @one_memory(operand!(d), operand!(s)))
```

`operand!(s)` is how `s` was written: `Register(n)`, `Memory(address)` or `Constant(c)`. The functions
over it are ordinary logic fns, so a new restriction of the hardware needs no new rule. Alignment
and lists of consecutive registers are said in the same way.

`addr!(xs)` is the address of a place, in proofs only. It is a number that goes with the name `xs`, as
if each variable and each borrow had a second, logical variable for it, and a call passes it along.
So it is no function of the value: two equal values have addresses of their own. Any function's
contracts and proofs may speak of it, so a function with vector code asks its caller for an aligned
buffer in its contract: `needs(@(addr!(xs) % 32 === 0))`. The caller has one by the `align` of a type,
or by a test at run time. In the shipped code 30% of the x86-64 functions use an aligned instruction on a
pointer whose alignment they never test.

A variable of the surrounding function, or stack data declared with `let` in asm code, can be
an operand too: `add(&mut cpu.rax, s[0])`. The compiler places it and writes the address. Asm
code never touches the stack pointer.

### Control flow

`if`, `loop`, `while`, `break`, `continue` and labels work as in ordinary code, and so do
kept bindings, so loops are proved in the way the reader knows. Each becomes fixed jumps
(`asm.flow`). A test is a *condition*, an instruction such as `equal()` or
`below()` that is one conditional jump. `&&` would be two jumps, so it is written as
two `if`s. A `while` runs two jumps in each round, and a `loop` with its test at the end runs one. A
label may also stand before a plain block, which gives the forward jumps to one point that
hand-written code is full of. `#[out_of_line]` puts a rare branch behind the function's code.

### What asm code cannot do

The list in `asm.code` is closed. Asm code calls only `asm fn`s, moves plain values in and
out, and jumps. Apart from the moves, whatever would make the compiler choose instructions is an error:
operators, `match`, ordinary calls, destructors. All logical code is allowed, because it
emits nothing.

A block's value may hold a proof, as any block's may. That is how a fact about something
other than the value, such as a variable that the block stored, reaches the code after it.

### Architectures and CPU features

`std::arch::x86_64` and `std::arch::aarch64` hold the registers and instructions. Asm code
finds them by name without a `use`, and code for another architecture is behind
`#[cfg(target_arch = "..")]`. One ordinary function holds the contract, and each
version has to meet it:

```
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::has_avx2;
fn sum(xs: &[u32]) -> (r: u32) gives(@(r === total(xs))) {
    #[cfg(target_arch = "x86_64")]
    if has_avx2() { return sum_avx2(&xs); }
    #[cfg(target_arch = "aarch64")]
    return sum_neon(&xs);
    #[cfg(not(target_arch = "aarch64"))]
    sum_plain(&xs)
}
```

`has_avx2()` proves `@Has(Avx2)`, which the AVX2 instructions need. Using one without the test is a
compile error. A build made for CPUs that all have AVX2 needs no test, and does not run on others,
as in C.

### Exactly these instructions

Between a block's first and last instruction the machine code is what is written, in that order
(`asm.exact`). The one thing that the compiler makes in between is the move of a value into or
out of a register, where the program writes `cpu.rax = x`. Saving registers and the like stays
outside. A block that runs is never removed, repeated or moved past another block. What the
machine cannot encode is an error, not other code. `#[align(32)]` before a loop is the one way
to ask for padding.

### The instructions that the examples use

These are the declarations in `std::arch::x86_64` that the examples rely on, without the text
for the assembler. `W` stands for 18446744073709551616. `flags` stands for the entries of all
flags that the instruction leaves defined.

| Instruction | `needs` | `gives` |
|---|---|---|
| `mov<T: Data<8>>(d: &mut Place, s: Value<T>)` | `one_memory`, `imm32` | `d: Place<T>`, `final!(d) === s` |
| `mov32`, `mov8`: the same for 4 and 1 bytes | `one_memory` | as `mov`, but `d: Place<T, 8>` for `mov32`, which clears the upper half of a register. So do `add32` and most others on 4 bytes |
| `zero(d: &mut Gpr)` | `f: &mut Flags` | `d: Gpr<u64>`, `flags`, `final!(d) === 0`; carry and overflow are false, the zero flag true |
| `lea(d: &mut Gpr, a: Address)` | | `d: Gpr<usize>`, `final!(d) === a` |
| `add(d: &mut Place<u64>, s: Value<u64>)` | `f: &mut Flags`, `one_memory`, `imm32` | `flags`, `final!(d) + num(final!(f.carry)) * W === d + s` |
| `adc`, as `add` | each flag by name, the carry as `c: &mut Carry<bool>` | as `add`, with `+ num(c)` on the right |
| `sub`, as `add` | | `flags`, `final!(d) + s === d + num(final!(f.carry)) * W` |
| `cmp(d: Place<u64>, s: Value<u64>)` | `f: &mut Flags`, `one_memory`, `imm32` | `flags`; the carry is `d < s`, the zero flag `d === s` |
| `inc(d: &mut Place<u64>)`, `dec` | each flag but the carry | those flags; `final!(d) === (d + 1) % W`, or `(d + W - 1) % W` |
| `neg(d: &mut Place<u64>)` | `f: &mut Flags` | `flags`, `final!(d) === (W - d) % W` |
| `mul(b: Place<u64>)` | `a: &mut Rax<u64>`, `d: &mut Rdx`, `f: &mut Flags` | `d: Rdx<u64>`, carry and overflow, `final!(a) + final!(d) * W === a * b` |
| `mulx(hi: &mut Gpr, lo: &mut Gpr, b: Place<u64>)` | `a: Rdx<u64>`, `Has(Bmi2)` | `hi: Gpr<u64>`, `lo: Gpr<u64>`, `final!(lo) + final!(hi) * W === a * b` |
| `popcnt(d: &mut Gpr, s: Place<u64>)` | `f: &mut Flags`, `Has(Popcnt)` | `d: Gpr<u64>`, `flags`, `final!(d) <= 64` |
| `movdqu<T: Vector<16>>(d: &mut Place, s: Place<T>)` | `one_memory`, `low16` of both | `d: Place<T>`, `snap!(final!(d)) === snap!(s)` |
| `pxor_self(d: &mut Xmm)` | `low16` | `d: Xmm<[u8; 16]>`, every byte is 0 |
| `pxor(d: &mut Xmm<[u8; 16]>, s: Place<[u8; 16]>)` | `aligned` to 16, `low16` of both | each byte is the `^` of the two |
| `movq(d: &mut Gpr, s: Xmm<[u64; 1]>)` | `low16` | `d: Gpr<u64>`, `final!(d) === s[0]` |
| `shl_cl(d: &mut Place<u64>)` | `c: Rcx<u8>`, `f: &mut Flags` | `d` shifted left by `c % 64`; every flag holds nothing |
| `equal()`, `below()`, `above()` | the flags each reads | `b` is the zero flag, the carry, or neither of the two |

A contract with `num(c)` also says `num(c) <= 1`. The instructions that set the zero flag from a
result also give two facts about it:
`final!(f.zero) ==> final!(d) === 0` and `!final!(f.zero) ==> final!(d) !== 0`. `cmp` gives each
of its flags in the same way, and the sign and overflow flags as the order of the two as signed
numbers.

### Trust

The contract of each instruction in `std::arch` is assumed. So are the CPU's features, what is
said of addresses, and that the backend places the code as `asm.exact` says and passes a pointer
where a signature speaks of an address. Accepting the RFC
adds these rows to [the trust model](../TRUST.md):

| ID | What it asserts | What would detect a violation |
|---|---|---|
| `trusted.instructions` | Each instruction of `std::arch` does what its contract says on every CPU with the features it needs, changes nothing that its signature does not name and that another declared instruction reads, never faults under its `needs`, and its text assembles to that instruction | Contracts generated from vendors' formal models where these exist (Arm publishes one); each contract run against the CPU on random and edge inputs |
| `trusted.addresses` | Every place, also one without bytes, has an address that is not 0, stays the same for as long as the variable or the loan lasts, and ends at least 4096 bytes before the end of the address space. One with bytes is aligned for its type and starts at address 4096 or later | Run-time checks in a test build; the target's memory map |
| `trusted.cpu-features` | `has_f()` answers for every CPU that the program may run on, and a target's features are there | Comparison with the operating system's own report |

`trusted.backend` gains: placing a block's instructions unchanged with the registers
they name, and keeping the code around them correct for what the block's signature
changes.

## What was tried

**Shipped code against the rules.** A script followed every register and flag through
3,068 x86-64 and 996 aarch64 functions of hand-written assembly from thirteen libraries, among them
OpenSSL, libgcrypt, GMP, x264, libvpx, glibc and LuaJIT. It asks whether the
register rules and control flow above can express the function. It
proves nothing about memory.

Each row adds to the one above it.

| Share of functions that fit | x86-64 | aarch64 |
|---|---|---|
| Each register read at exactly the type last written | 5% | 28% |
| Also read at the instruction's type | 13% | 45% |
| Also partial writes, and instructions with one register twice | 24% | 46% |
| Also constants in memory | 43% | 46% |
| Also forward jumps to a shared point, with a label on a block | 49% | 53% |
| Also rare code out of line | 54% | 55% |
| Also other asm functions expanded in place, and C calls between blocks | 77% | 85% |

The reads at another type alone make this difference: without them, and with all the rest, 24% and 50%
would fit.

The rest needs MMX or x87 (12% of x86-64), computed jumps (5% and 11%, mostly LuaJIT), jumps
into the middle of a loop (3% and 4%), or a different stack, system calls and CPU modes
(under 3% and 1%). The RFC leaves these out. The script does not test every form of operand. Two that it
missed are in the rules now: about half of the aarch64 functions add a register to an address after
the access, or use a list of consecutive registers. Scalable vectors (SVE) are left out too. By their
names, 148 of 247 x86-64 string functions of glibc may read past the end of what they are given.

**Whole routines.** Eight routines were rewritten in a first version of this syntax and run through a
prototype that applies the rules, writes the machine code, and turns the program into
ordinary Proverb with stand-ins for the instructions, which the compiler then checked.

| Routine | Machine code next to the shipped code | Every access in bounds |
|---|---|---|
| libgcrypt big-number add | same 13 instructions | proved, with raised search limits |
| libgcrypt multiply and add | same 17 | proved, with raised search limits |
| OpenSSL constant-time compare | one jump in place of a second `ret` | proved, with raised search limits |
| OpenSSL AES, one block | same 16, except how the round count is read | proved |
| OpenSSL negation for P-256 | same 28 | proved |
| ChaCha rounds, the usual SSE2 code, from one `asm fn` | not compared | proved |
| libvpx 16 by 16 SAD | same, without two sign extensions | not proved: products of row and stride |
| libgcrypt add for aarch64 | same 24 | not checked: needs loop labels |

The x86-64 routines agree with C on 200,000 random inputs each, the SAD on 10,000. What they compute is
not proved. Twenty-four wrong programs were all refused. The prototype was simpler than the rules in two
ways that matter: pointers were plain numbers, and of an array that a loop changes it kept only the
length.

Two reviewers then wrote 22 more by hand, ten under the first version of the rules and twelve
under the second. A throwaway checker followed the registers, flags and jumps of the twelve and
compared their machine code with the shipped code. No proof about them has run.

| Of the twelve | Routines |
|---|---|
| Same instructions, apart from jumps and returns | OpenSSL's MD5, P-256 squaring with `adcx` and `adox`, and SHA-256 for both CPUs; glibc's `memcpy` for aarch64; an x264 loop with `ld3` and post-indexed stores |
| 1 to 7 instructions changed or added | GMP's `gcd_11`, glibc's `memcmp`, x264's NAL escape and CABAC coder for aarch64 |
| Two correct accesses could not be proved | an x264 AVX2 loop into an aligned buffer, glibc's `memmove` going backward |

The last row led to two changes: any contract may speak of an address, and no place lies within
4096 bytes of either end of memory, so a pointer may step past an end. The bounds of the twelve
take 137 lines of proof text for 1,487 instructions. Listings are about twice as long as the
assembly.

Of the ten, six fit, among them the product of OpenSSL's X25519 with 15 registers in use, whose
accesses were proved without a line of proof. glibc's `memchr` and `strlen` do not fit, since
they read past the end of what they are given. Keccak fits only if its two buffers are one
array.

**Random programs on a CPU.** A reviewer wrote a model of the rules for registers, flags, joins and
jumps from chapter 121 alone, with about 120 instruction contracts, and made random programs. The
75,609 that the model accepts were assembled and run on an x86-64 CPU, each on three inputs. No
register, flag or byte of memory that the rules call known had another value. A second reviewer brought the
model up to a later version of the rules and ran 62,592 more, with the same result. The two compared 74 million
values of registers and flags. Nearly all mistakes put into the model on purpose were found, and the rest
cannot show as a wrong value. The model covers neither aarch64 nor proofs. The rules for
joins and `.read` changed after that. A third reviewer tried the new ones on every combination of three
paths and on 3,000 more programs, and found no difference.

**What it showed about proof search.**

- Each instruction adds the facts of its contract, flags included. Today's search stops at 32
  facts and 32 unknowns, which a loop of 13 instructions reaches. The RFC raises both to 96, and
  the inequalities that it may keep from 256 to 4096.
  Checking an empty program with `std` took the same time with either limit, 10 to 11 seconds of
  CPU in four runs each. In straight-line code with the higher limits, 50 pairs of a load and an
  addition from one slice took 0.6 seconds, 100 took 2 and 200 took 8.
- A conditional jump gives an implication about the flags, so a proof that needs the compared
  numbers later takes a line of its own, such as `let on` above. 20 of the 47 proof steps that
  the twelve routines name are signed comparisons, for which the contract of `cmp` has to give
  the order directly.
- `mov` gives an equation, and a hole does not put one side for the other inside a product. So where
  `rax` and `rcx` were copied from `x` and `y`, a routine that multiplies them says so in a line of
  its own: `let m: @(cpu.rax * cpu.rcx === x * y) = _;`. With stand-ins for the instructions,
  today's compiler proves that line, and the contract with it, and refuses the contract without it.
- Bit operations have no laws that a hole uses, so the contracts of `and` and of the
  instructions that gather bits have to state bounds.

Blocks of several hundred instructions need a search that takes fewer facts for each goal. That
is part of the build.

## Rules

| Rule | Examples |
|---|---|
| `syntax.asm` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/asm-in-logic.reject.json`, `litmus-packages/asm-code/cpu-declared.reject.json`, `litmus-packages/asm-code/trait-member.reject.json` |
| `asm.code` | `litmus-packages/asm-code/alias-names-a-register.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/labeled-block.accept.json`, `litmus-packages/asm-code/leave-an-outer-loop.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/while-with-else.accept.json`, `litmus-packages/asm-code/condition-alone.reject.json`, `litmus-packages/asm-code/ordinary-arithmetic.reject.json`, `litmus-packages/asm-code/ordinary-call.reject.json` |
| `asm.proof` | `litmus-packages/asm-code/condition-gives-a-fact.accept.json`, `litmus-packages/asm-code/proof-inside.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/proof-names-unreadable.reject.json` |
| `asm.arch` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/logic-fn-beside-an-instruction.accept.json`, `litmus-packages/asm-code/ordinary-name-hides-nothing.accept.json`, `litmus-packages/asm-code/arch-other-register.reject.json`, `litmus-packages/asm-code/name-hides-an-instruction.reject.json` |
| `asm.arch.has` | `litmus-packages/asm-code/feature-of-the-build.accept.json`, `litmus-packages/asm-code/feature-tested.accept.json`, `litmus-packages/asm-code/feature-of-a-register.reject.json`, `litmus-packages/asm-code/feature-unproved.reject.json` |
| `asm.cpu` | `litmus-packages/asm-code/alias-names-a-register.accept.json`, `litmus-packages/asm-code/alias-of-an-empty-register.accept.json`, `litmus-packages/asm-code/alias-holds-the-register.reject.json`, `litmus-packages/asm-code/arch-other-register.reject.json`, `litmus-packages/asm-code/cpu-as-a-value.reject.json`, `litmus-packages/asm-code/stack-pointer.reject.json` |
| `asm.reg.type` | `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/read-above-an-asm-fn.reject.json`, `litmus-packages/asm-code/register-type-of-a-local.reject.json` |
| `asm.reg.contents` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/proof-names-unreadable.reject.json`, `litmus-packages/asm-code/read-empty.reject.json`, `litmus-packages/asm-code/undefined-flag.reject.json` |
| `asm.reg.read` | `litmus-packages/asm-code/bool-of-a-number.accept.json`, `litmus-packages/asm-code/join-of-two-types.accept.json`, `litmus-packages/asm-code/loop-changes-the-type.accept.json`, `litmus-packages/asm-code/part-of-a-register-named.accept.json`, `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/read-what-fits.accept.json`, `litmus-packages/asm-code/read-wider.accept.json`, `litmus-packages/asm-code/register-keeps-its-low-part.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json`, `litmus-packages/asm-code/bool-of-a-number.reject.json`, `litmus-packages/asm-code/number-as-pointer.reject.json`, `litmus-packages/asm-code/pointer-to-another-type.reject.json`, `litmus-packages/asm-code/read-above-an-asm-fn.reject.json`, `litmus-packages/asm-code/read-above-what-is-known.reject.json`, `litmus-packages/asm-code/read-drops-by-itself.reject.json`, `litmus-packages/asm-code/read-wider-than-the-type.reject.json` |
| `asm.reg.join` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/join-of-two-types.accept.json`, `litmus-packages/asm-code/loop-changes-the-type.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/join-in-any-order.reject.json`, `litmus-packages/asm-code/join-keeps-the-fewest-bytes.reject.json`, `litmus-packages/asm-code/kept-fact-of-another-type.reject.json`, `litmus-packages/asm-code/loop-without-a-kept-fact.reject.json`, `litmus-packages/asm-code/scratch-across-rounds.reject.json`, `litmus-packages/asm-code/written-after-a-jump.reject.json`, `litmus-packages/asm-code/written-on-one-path.reject.json` |
| `asm.move` | `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/carry-chain.accept.json`, `litmus-packages/asm-code/move-out-to-a-variable.accept.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/move-an-array.reject.json`, `litmus-packages/asm-code/move-between-registers.reject.json`, `litmus-packages/asm-code/pointer-to-no-bytes.reject.json`, `litmus-packages/asm-code/right-has-no-length.reject.json` |
| `asm.stack` | `litmus-packages/asm-code/stack-data-any-index.accept.json`, `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json` |
| `asm.block` | `litmus-packages/asm-code/block-gives-a-proof.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/break-out-of-a-block.reject.json`, `litmus-packages/asm-code/return-from-a-block.reject.json` |
| `asm.block.facts` | `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/block-gives-a-proof.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/block-keeps-its-facts.reject.json` |
| `asm.fn` | `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/fixed-register-as-a-result.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/right-and-logical-parameters.accept.json`, `litmus-packages/asm-code/asm-fn-as-a-value.reject.json`, `litmus-packages/asm-code/asm-fn-called-outside.reject.json`, `litmus-packages/asm-code/outside-the-signature.reject.json`, `litmus-packages/asm-code/right-has-no-length.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json` |
| `asm.fn.needs` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/flags-one-by-one.accept.json`, `litmus-packages/asm-code/part-of-a-register-named.accept.json`, `litmus-packages/asm-code/register-keeps-its-low-part.accept.json`, `litmus-packages/asm-code/alias-holds-the-register.reject.json`, `litmus-packages/asm-code/carry-lost.reject.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `asm.fn.gives` | `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/read-wider.accept.json`, `litmus-packages/asm-code/broken-promise.reject.json`, `litmus-packages/asm-code/entry-of-another-size.reject.json`, `litmus-packages/asm-code/operand-left-unwritten.reject.json`, `litmus-packages/asm-code/read-above-an-asm-fn.reject.json`, `litmus-packages/asm-code/read-above-what-is-known.reject.json`, `litmus-packages/asm-code/read-wider-than-the-type.reject.json`, `litmus-packages/asm-code/scratch-after-the-call.reject.json` |
| `asm.fn.expand` | `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/asm-fn-with-a-hint.reject.json`, `litmus-packages/asm-code/expands-to-itself.reject.json`, `litmus-packages/asm-code/register-without-an-encoding.reject.json` |
| `asm.operand` | `litmus-packages/asm-code/local-without-a-value.accept.json`, `litmus-packages/asm-code/negative-constant.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/large-constant.reject.json`, `litmus-packages/asm-code/operand-left-unwritten.reject.json` |
| `asm.operand.form` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/negative-constant.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/large-constant.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json`, `litmus-packages/asm-code/register-without-an-encoding.reject.json`, `litmus-packages/asm-code/two-memory-operands.reject.json`, `litmus-packages/asm-code/unaligned.reject.json` |
| `asm.operand.order` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/fixed-register-as-a-result.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/address-register-changed-inside.reject.json`, `litmus-packages/asm-code/input-changed-inside.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json` |
| `asm.mem.address` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/address-of-the-place-lent.accept.json`, `litmus-packages/asm-code/address-through-a-tuple-passed-on.accept.json`, `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/aligned-by-its-type.accept.json`, `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json`, `litmus-packages/asm-code/field-through-a-grant.accept.json`, `litmus-packages/asm-code/length-from-an-address.accept.json`, `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/slice-with-elements-is-aligned.accept.json`, `litmus-packages/asm-code/static-table.accept.json`, `litmus-packages/asm-code/step-below-a-buffer.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json`, `litmus-packages/asm-code/address-in-a-logic-fn.reject.json`, `litmus-packages/asm-code/address-in-a-result.reject.json`, `litmus-packages/asm-code/address-of-a-tuple-parameter.reject.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/address-out-of-range.reject.json`, `litmus-packages/asm-code/address-past-the-end.reject.json`, `litmus-packages/asm-code/address-through-an-accessor.reject.json`, `litmus-packages/asm-code/array-of-no-known-length-may-be-unaligned.reject.json`, `litmus-packages/asm-code/distance-of-two-lent-slices.reject.json`, `litmus-packages/asm-code/empty-slice-may-be-unaligned.reject.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/guarded-address-gives-no-fact.reject.json`, `litmus-packages/asm-code/wrong-address.reject.json` |
| `asm.mem.right` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/bool-stored.accept.json`, `litmus-packages/asm-code/bytes-as-a-number.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/field-through-a-grant.accept.json`, `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/right-and-logical-parameters.accept.json`, `litmus-packages/asm-code/static-table.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/marked-memory-operand.reject.json`, `litmus-packages/asm-code/no-right-to-memory.reject.json`, `litmus-packages/asm-code/number-into-a-bool.reject.json`, `litmus-packages/asm-code/out-of-bounds.reject.json`, `litmus-packages/asm-code/store-through-shared.reject.json`, `litmus-packages/asm-code/wrong-address.reject.json` |
| `asm.cond` | `litmus-packages/asm-code/condition-gives-a-fact.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/condition-alone.reject.json`, `litmus-packages/asm-code/condition-joined.reject.json` |
| `asm.flow` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/labeled-block.accept.json`, `litmus-packages/asm-code/leave-an-outer-loop.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/while-with-else.accept.json`, `litmus-packages/asm-code/condition-joined.reject.json`, `litmus-packages/asm-code/continue-a-block.reject.json`, `litmus-packages/asm-code/never-reached.reject.json`, `litmus-packages/asm-code/written-after-a-jump.reject.json` |
| `asm.flow.align` | `litmus-packages/asm-code/aligned-loop.accept.json`, `litmus-packages/asm-code/aligned-to-three.reject.json` |
| `asm.flow.out-of-line` | `litmus-packages/asm-code/branch-out-of-line.accept.json`, `litmus-packages/asm-code/hint-in-asm-code.reject.json` |
| `asm.exact` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/carry-chain.accept.json`, `litmus-packages/asm-code/carry-lost.reject.json` |
| `asm.instr` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/own-instruction.reject.json`, `litmus-packages/asm-code/unaligned.reject.json`, `litmus-packages/asm-code/undefined-flag.reject.json` |
| `syntax.lex.names` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/cpu-declared.reject.json` |
| `syntax.fn` | `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/trait-member.reject.json` |
| `syntax.stmt` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/cpu-declared.reject.json` |
| `syntax.attr` | `litmus-packages/asm-code/aligned-loop.accept.json`, `litmus-packages/asm-code/branch-out-of-line.accept.json`, `litmus-packages/asm-code/aligned-to-three.reject.json`, `litmus-packages/asm-code/own-instruction.reject.json` |
| `builtin.syntax` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json` |
| `syntax.expr.builtin` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json` |
| `types.primitive` | `litmus-packages/asm-code/block-in-expression.accept.json` |
| `mod.names.lookup` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/logic-fn-beside-an-instruction.accept.json`, `litmus-packages/asm-code/ordinary-name-hides-nothing.accept.json`, `litmus-packages/asm-code/name-hides-an-instruction.reject.json` |
| `mod.prelude` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/name-hides-an-instruction.reject.json` |
| `mod.use.glob` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/name-hides-an-instruction.reject.json` |
| `values.modes.call-site` | `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/marked-memory-operand.reject.json` |
| `values.modes.meaning` | `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/address-of-the-place-lent.accept.json`, `litmus-packages/asm-code/address-through-an-accessor.reject.json` |
| `values.alias.exclusive` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json` |
| `values.local` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json` |
| `logic.capture` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json` |
| `values.alias` | `litmus-packages/asm-code/part-of-a-register-named.accept.json` |
| `values.open.borrowed` | `litmus-packages/asm-code/alias-of-an-empty-register.accept.json`, `litmus-packages/asm-code/local-without-a-value.accept.json` |
| `values.alias.whole` | `litmus-packages/asm-code/alias-names-a-register.accept.json`, `litmus-packages/asm-code/alias-of-an-empty-register.accept.json` |
| `core.check.element` | `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json` |
| `values.exclusive` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/input-changed-inside.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json` |
| `values.exclusive.extent` | `litmus-packages/asm-code/input-changed-inside.reject.json` |
| `fn.contract.only` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.entries` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.scope` | `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/broken-promise.reject.json` |
| `fn.contract.find` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/flags-one-by-one.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.explicit` | `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `fn.contract.explicit.named` | `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `fn.pointer.from` | `litmus-packages/asm-code/asm-fn-as-a-value.reject.json` |
| `logic.hole.fact` | `litmus-packages/asm-code/feature-of-the-build.accept.json`, `litmus-packages/asm-code/feature-unproved.reject.json` |
| `logic.hole.linear.facts` | `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json`, `litmus-packages/asm-code/length-from-an-address.accept.json`, `litmus-packages/asm-code/slice-with-elements-is-aligned.accept.json`, `litmus-packages/asm-code/step-below-a-buffer.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/guarded-address-gives-no-fact.reject.json` |
| `logic.hole.linear.method` | `litmus-packages/asm-code/big-number-add.accept.json` |
| `ops.no-reinterpret` | `litmus-packages/asm-code/bytes-as-a-number.accept.json`, `litmus-packages/asm-code/number-into-a-bool.reject.json` |
| `types.ptr` | `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json`, `litmus-packages/asm-code/pointer-to-another-type.reject.json` |
| `mem.model` | `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json` |
| `mem.no-local-ptr` | `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json` |
| `mod.std.trusted` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/own-instruction.reject.json` |
| `trust.base` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/own-instruction.reject.json` |

A rule from another chapter lists the cases for its revision here, and keeps its own. Some
revisions go one way and need one side. Asm code only allows more than `types.primitive`,
`values.open.borrowed`, `values.alias`, `values.alias.whole`, `values.alias.exclusive` and
`logic.capture`, and the new limit of `logic.hole.linear.method` only proves more. Asm code only refuses what `fn.pointer.from` and
`values.exclusive.extent` would allow. Every case is for an x86-64 build with the features every
such CPU has, unless its source selects another. A package case cannot choose a target, so the
forms that only aarch64 has, `.post` and `.pre`, have none. `asm.exact` is about machine code,
which these cases cannot show. The build tests it by comparing the instructions of an object
file with the source.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Register types exist only in signatures of `asm fn`s. An `asm fn` is an item with visibility and generics, not a value, and not a trait member. A block has an ordinary type. |
| Contracts, logic and proofs | Asm code is proved by ordinary means. `needs` finds a register by which one it is. `addr!(p)` is a number that goes with the name of a place: a logic function, whose parameters are values, cannot ask for it, and any other function's proofs and contracts can. `operand!(p)` stands only in asm code and in signatures of `asm fn`s. |
| Ownership and permissions | Registers borrow as struct fields do. Memory is reached only through a borrow or a permission. Values that are not plain cannot enter a register. Where a signature speaks of a parameter's address, a variable or a part of one is lent to it by a pointer and never as a copy. |
| Erasure and runtime behavior | Logical code and rights erase. The rest is emitted as written. |
| Modules, compilation and caching | A body is checked once, at its declaration. As with a generic function, code that calls an `asm fn` is compiled again when its body changes, and not checked again. Checking depends on the target's architecture and features. `std` is prebuilt for one target today and needs a prebuilt copy for each target first. |
| Constants | None. A constant's initializer calls no function (`const.expr`). An RFC that allows calls there has to refuse those that reach asm code. |
| C interoperability | None. A C call stands between two blocks. A block may stand in an exported function. |
| Diagnostics | An unreadable register names the write, call or path that left it so. A read of too many bytes names both counts. A proof that names a flag after a later instruction changed it reads the new flag, which is an easy mistake, so a failed proof about a flag names the instruction that wrote it last. |
| Loop labels (RFC 0097, draft) | Asm code uses its labels, and also allows one before a plain block, which RFC 0097 leaves out. Without labels, about 6% of the scanned functions do not fit. An `asm` block is not left by a label outside it. Whether ordinary code gets labels on blocks too is [choice A9](../../issues/asm-code.md). |
| Fixed layouts and transmute (RFC 0111, proposed) | `asm.reg.read` and `asm.mem.right` use its classes and `transmute.value`. |
| The hints RFC (PR 366, to be numbered 0096) | No hint stands in asm code or before an `asm fn`: a hint is a preference, and here every instruction and its place is fixed. Moving a rare branch out of line has an attribute of its own, `#[out_of_line]`, that has to be obeyed. Hints stay useful for ordinary code. |
| Machine model (RFC 0082) | It is sequential, so instructions that order memory between threads, atomic ones and non-temporal stores wait for a model with threads. |
| Trust model and Lean model | Three new trusted rows and a wider `trusted.backend`, above. The core gains asm blocks with register places, whose contents change type, and the checks of `asm.reg.*`, `asm.operand.order` and `asm.fn.gives`. The elaborator stays untrusted: the core checker itself decides what each register holds. The Lean model comes first. A spike (PR 439) proved, for a small machine and an earlier form of this design, that asm code changes nothing it was not lent and that registers may be chosen late. |

## Alternatives

- **Intrinsics and hints only.** Each instruction as an ordinary function, with
  registers left to the compiler, as C and Rust have. Flags cannot pass from one call to the
  next, and compilers may replace the instructions. In one of our tests clang replaced four AVX2
  intrinsics with other instructions.
- **A string of assembly with a trusted contract**, as in Rust and C. It is the smallest to
  build, and proves nothing. A register that the block forgets to list breaks the code
  around it without a warning in all of Rust, C, C++ and Zig, which we tried.
- **Only blocks, no `asm fn`.** Instructions would still be functions with registers in their
  signatures, and pieces that keep flags alive could not be shared.
- **Any code in a block, with the compiler choosing registers for the ordinary lines.** A small edit to
  such a line can change the flags or the registers around it. It can be added later.
- **An enum of what a register holds.** The tag would exist only in proofs, each read would
  need a proof of which it is, and the point in the program already decides it.
- **Contents as plain bits, with their meaning only in facts.** Every vector instruction then needs a
  conversion in its contract, and every load needs a fact to say what was loaded.
- **`let a: Rax<u64> = x;`**, where a register is declared as a variable. It needs a rule against
  two variables in one register, which places give for free.
- **A separate name for each width**, `cpu.eax` beside `cpu.rax`. Two names for one place need a
  rule about which pairs overlap.
- **A type for each kind of operand**, such as "register or constant". The owner turned it down.
  `operand!` says the same in the contract, for every restriction that hardware has.
- **A head on a block that states what it proves.** A proof in the block's value does this already.
- **No field for the frame pointer.** The backend would be simpler, and 15% of the scanned
  x86-64 functions would need another register.
- **Letting an author say "any free register".** An `asm fn` can, with `Gpr`. In a block it would
  help when a program is changed. It can be added without changing these rules.
- **Reads that drop bytes without a word**, as the CPU does. `cmp32(cpu.rdi, 16)` would then compare
  the low half of a length, which is a well-known kind of bug in C.
- **Alignment as the only thing that ordinary contracts say of an address.** It needs the same rules
  as `addr!`: where a place has an address, and that a call passes a pointer to it. So it would only
  add a second form.
- **`#[hint(unlikely)]` for `#[out_of_line]`.** The compiler may ignore a hint.

## Prior art

- **[Rust inline assembly](https://doc.rust-lang.org/reference/inline-assembly.html)** and
  [GCC's](https://gcc.gnu.org/onlinedocs/gcc/Extended-Asm.html): a block of text with lists of
  inputs, outputs and clobbers that the compiler believes. We take the placement of a block in a
  function, and derive the lists from contracts.
- **[Jasmin](https://github.com/jasmin-lang/jasmin)**: one variable is one register, loops and
  functions are structured, and compilation keeps the instructions. It is a separate language,
  with proofs in EasyCrypt.
- **[Typed assembly language](https://www.cs.cornell.edu/talc/papers.html)**: the type of a
  register changes with each instruction, and code states what registers hold where it is
  entered. This is the source of `asm.reg.contents`. -
  **[Vale](https://www.microsoft.com/en-us/research/publication/vale-verifying-high-performance-cryptographic-assembly-code/)**:
  verified assembly with contracts on instructions, written in Dafny and F\*. It shows that
  ordinary proof search handles such code, and what its size costs.
- **[Arm's machine-readable architecture](https://alastairreid.github.io/ARM-v8a-xml-release)**
  and [Sail](https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf): formal instruction
  semantics to generate contracts from.

## Unresolved questions

The owner's choices are on [asm-code](../../issues/asm-code.md), each with a recommendation. The
RFC is written for the recommended ones, except that A9 has labels on blocks in asm code only.
They block the build.

Implementation, each step a PR of its own after acceptance:

1. The Lean model: register places, contents, joins, operands, expansion.
2. One prebuilt `std` for each target, and `std::arch` with its register types.
3. Parser, resolution and types, with their reference models.
4. Core and elaboration, and the proof search work named above.
5. The LLVM backend. A block whose registers are all named is one opaque inline assembly
   statement, with the lists taken from the checked code, so no assembler of our own is needed.
   Plain operands do for most blocks. A block that names the frame pointer, as 15% of the
   scanned x86-64 functions do, or nearly every register, has to bring its own frame: LLVM
   addresses its operands through the frame pointer even after the block has changed it, without
   a warning, and the program crashes. We saw that with clang 18. A version that saves the frame
   pointer, copies its inputs to a small frame of its own and addresses it from the stack
   pointer passed 28 combinations of frames and registers at three settings. That frame lies
   below the 128 bytes that the platform lets a function use without moving the stack pointer.
   Labels need a new name in each copy, the lists have to be compared with what LLVM accepted,
   and the assembled bytes with the source: LLVM cut an address constant that was too large
   without a word, and swaps the operands of instructions such as `vaddps` for a shorter
   encoding, which changes which NaN comes out. Writing `{vex3}` before them stops that. All
   three backends give an empty slice the address 0 today, and the slots of locals too small an
   alignment, which `trusted.addresses` rules out. Then the C backend in the same way. The
   development backend has no assembler and may use LLVM for functions with asm code.
6. Instructions in order of use. On x86-64 the first 300 mnemonics cover 71% of the scanned
   functions, on aarch64 the first 200 cover 83%.

Verification: the cases above once they parse, the Lean and Rust checkers compared on random asm
code, every instruction's contract run against hardware, the eight routines compiled and
compared with their shipped instructions, and `xtask bench` for blocks of 25 to 400
instructions.

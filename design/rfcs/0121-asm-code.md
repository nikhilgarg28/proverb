# RFC 0121: Asm code

- **Status:** accepted
- **Issue:** issues/asm-code.md
- **Supersedes:** none

## Summary

```
#[cfg(target_arch = "x86_64")]
use foundation::arch::x86_64::mul;
#[cfg(target_arch = "aarch64")]
use foundation::arch::aarch64::{mul, umulh};

fn wide(x: u64, y: u64) -> (lo: u64, hi: u64)
    gives(@(lo + hi * 2^64 === x * y))
{
    if cfg!(target_arch = "x86_64") {
        asm x86_64 [rax = x, rcx = y] {
            mul(rcx);                   // rdx:rax = rax * rcx
            (rax.get(), rdx.get())
        }
    } else if cfg!(target_arch = "aarch64") {
        asm aarch64 [x0 = x, x1 = y] {
            mul(&mut x2, x0, x1);
            umulh(&mut x3, x0, x1);
            (x2.get(), x3.get())
        }
    } else {
        wide_plain(x, y)
    }
}
```

An `asm` block names its architecture, the machine instructions to run and the registers they use.
Each instruction is a function with a contract, an `asm fn`, so asm code is proved with the
contracts, borrows and proofs that other code has. The brackets before a block hold its inputs: the
values that registers start with, given by ordinary expressions. Between the braces the CPU runs
exactly the instructions written.

A register is a place of an ordinary type: a union that says whether the program may count on what
it holds. No type changes from line to line, and there is no `unsafe`. Control flow is what the CPU
has: jumps to labels. A label says what has to be true where it stands, and the code after it relies
on that.

(In the listings here `2^64` stands for the number written out, since the language has no such
operator. The listings below leave out their `use`.)

Accepting this RFC authorizes [chapter 121](../../spec/121-proposed-asm-code.md): the syntactic
forms, the module `foundation::arch` with trusted instructions for x86-64 and aarch64, and the
revisions of existing rules listed at that chapter's end. One of these concerns all code: an `if
cfg!(..)` leaves out the branch that is not selected. It also narrows one recorded decision, "no
pointer-integer casts": asm code may read a pointer's address as a number, and a number becomes a
pointer again only where the program names that pointer and proves that the number is its address.

The owner [accepted this](../decisions/rfc-0121-accepted.md) on 2026-12-25. Nothing here is built. "What was tried" says what has run.

## Motivation

Shipped libraries write some code in assembly: sums of long numbers that pass a carry from word to
word, wide multiplication, vector code that rearranges its elements, branch-free code that has to
stay so, interpreters, and loops whose registers are chosen by hand. The premise of this RFC is that
AI agents will write such code well, for a given CPU. In C and Rust it is a string that the compiler
does not understand, inside `unsafe`.

This is libgcrypt's addition of two big numbers. Its loop keeps the carry in the CPU's carry flag
from round to round. `rcx` counts from `-n` up to 0:

```
fn add_n(r: &mut [u64], a: &[u64], b: &[u64], n: u64) -> (k: u64)
    needs(@(0 < n), @(r.len() === n), @(a.len() === n), @(b.len() === n))
{
    asm x86_64 [rsi = a.ptr(), rdi = r.ptr(), rdx = b.ptr(), rcx = n] {
        lea(&mut rsi, rsi.index(rcx, 8));
        lea(&mut rdi, rdi.index(rcx, 8));
        lea(&mut rdx, rdx.index(rcx, 8));
        neg(&mut rcx);
        zero(&mut rax);                                 // xor eax, eax: clears the carry too
        let mut i: Nat = 0;                             // this round's limb: logical, so no code
    'next: needs(@(matches!(rcx, Set(_)) && matches!(flags.carry, Set(_))),
                 @(0 < rcx.get()), @(rcx.get() + n === 2^64 + i))
        mov(&mut rax, rsi.index(rcx, 8).mem(&a[i]));
        mov(&mut r10, rdx.index(rcx, 8).mem(&b[i]));
        adc(&mut rax, r10);
        mov_mem(rdi.index(rcx, 8).mem(&mut r[i]), rax);
        inc(&mut rcx);                                  // leaves the carry alone
        i = i + 1;                                      // no code here
        jne('next);                                     // to `'next` if rcx is not 0
        mov(&mut rax, rcx);
        adc(&mut rax, rax);
        rax.get()
    }
}
```

The machine code is the 13 instructions that libgcrypt ships. Every load and store has to be proved
to be inside its slice. The label asks that the carry flag holds something, so an instruction
between `adc` and the next round that leaves it undefined is an error at `jne`. One that sets it to
something else needs a contract about the sum to be caught, which this version does not have.

## Design

### Registers are places

In an `asm` block `rax` is a place, like a local variable. It is borrowed and named as one:
`&mut rax` lends it to an instruction, and `let acc = &mut rax;` gives it a name. There is one
`rax`, so ordinary borrowing already says that two values cannot be in it at once.

Its type is `Rax`, which `foundation::arch` declares as it would any type, with a union for each
class of registers and a name for each register:

```
#[derive(Copy)] pub union Gpr<R: General> { Unset, Set(u64) }
impl<R: General> Gpr<R> { .. set .. get .. u32 .. i64 .. }
pub type Rax = Gpr<names::Rax>;
```

`Set(x)` says that the register holds `x`. `Unset` says that the program may not count on what it
holds. This is an ordinary Proverb union: it takes no room, no tag exists at run time, and reading
the contents takes a proof that it is `Set`. Vector registers hold bytes in the same way, and flags
a `bool`, as `flags.carry`.

When a block starts nothing is known of any register. A call says nothing about a register that it
used as scratch. Where paths meet, at a label, what one path proves about a register that it writes
ends, that the register is `Set` included, unless the label asks for it:

```
    jne('end);
    mov(&mut rax, rcx);
'end: needs(@(matches!(rax, Set(_))))
    rax.get()                                   // reject without the `needs`
```

So one idea covers what an earlier version of this RFC needed three rules for: reading before a
write, scratch registers, and paths that leave different things in a register.

The language adds two things to that: in asm code the names of registers stand for places, and no
other place has such a type. So registers never leave asm code, and `let saved = rax;` is an error,
since the compiler would have to invent an instruction for it. The stack pointer has no name.

A variable that has a register's name cannot be used in asm code. The error
asks to rename it. This happens mostly on aarch64, where registers are called `x0` and `v1`.

### Numbers in and out

| | As an input | Back out |
|---|---|---|
| `u64` | `rax = x` | `rax.get()` |
| `u32` | `rax = x as u64` | `rax.u32()`, the low half |
| `i64` | `rax = x.transmute()` | `rax.i64()` |
| pointer `p` | `rdi = p`, which puts in its address | `rax.ptr(snap!(q))`, with a proof that `rax` holds the address of `q` |

A register holds bits, and an instruction decides how it reads them, so the reads are methods and
not variants of the union. In the shipped code, 11% of the x86-64 functions read one value both as
signed and as unsigned, and about as many calculate with an address.

A read that drops part of a number is written out, as `as` is elsewhere: `cmp32(rdi.u32(), 16)`.
Where a proof shows that nothing is lost, `cmp32(rdi, 16)` will do.

`rax.ptr(snap!(q))` makes no pointer. The program names one that it already has in its proofs, such
as `v.next` for a field just loaded, and gets that one back. It still needs that pointer's
permission to read through it. For `Option<Ptr<T>>`, 0 stands for `None`.

### Instructions are functions

```
asm x86_64 fn mulx(hi: &mut Gpr, lo: &mut Gpr, b: u64)
    needs(a: Rdx, @Has(Bmi2), @no_constant(operand!(b)))
    gives(@(matches!(final!(hi), Set(_))), @(matches!(final!(lo), Set(_))),
          @(final!(lo).get() + final!(hi).get() * 2^64 === a.get() * b));
```

- **`&mut Gpr`** is any general register, chosen by the caller. It may be `Unset`, so the function
  cannot read it before it writes it.
- **`b: u64`** is an input. The caller writes a register, a place in memory or a constant there.
- **`needs`** lists the registers that the instruction fixes, here `rdx`, and flags. A call
  does not repeat them. There is only one `rdx`, so the call cannot find a wrong one.
- **`gives`** says what is known afterwards. A register that it does not mention may hold anything,
  so the caller cannot read it.

A register taken by `&` or by value has to be `Set`, as a variable has to have a value to be lent.

A program's own `asm fn` looks the same and has a body:

```
asm x86_64 fn mul_add(acc: &mut Gpr, hi: &mut Gpr, t: &mut Gpr, b: &Gpr)
    needs(a: &Rdx, f: &mut Flags, @Has(Bmi2), @(matches!(acc, Set(_))),
          @(a.get() * b.get() + acc.get() < 2^64))
    gives(@(matches!(final!(hi), Set(_))), @(final!(acc) === Set(acc.get() + a.get() * b.get())))
{
    mulx(&mut hi, &mut t, b);
    add(&mut acc, t);
}
```

It is checked once, for every choice of registers. It sees only the registers in its
signature.

Each call of it says what the CPU runs:

```
mul_add(&mut rax, &mut r9, &mut r8, &rcx);           // a call instruction, to a copy of the body
inline mul_add(&mut rax, &mut r9, &mut r8, &rcx);    // the body stands here
add(&mut rax, rcx);                                  // one instruction
```

Both forms prove the same, so one may be changed to the other, with two exceptions: a real call
cannot take the caller's stack data as an operand, and on aarch64 it overwrites `x30`. Of the
scanned functions 14% on x86-64 and 8% on aarch64 call another assembly function. OpenSSL's
`ecp_nistz256_point_add` makes 22 calls to 4 helpers. With them it has 666 instructions, and with
every call expanded 2,889. For a helper of 64 instructions we saw no difference in speed: 6.0 ns
called, 6.1 ns expanded. For one of two or three, such as `mul_add`, the call is most of the cost.

A call uses a copy of the body that is compiled for its registers, as a generic function is for its
types. The copy has its own frame, so stack data goes to it by an address in a register. On aarch64
the return address goes to `x30`, so an `asm fn` that makes calls has `x30` in its signature.

Instructions read their inputs before they write, so one register may be both: `add(&mut rax, rax)`.
That is one in five x86-64 instructions in shipped code, and one in four on aarch64. It follows from
the rule that a read of a `Copy` value ends with its expression. A function with a body may read its
registers at any time, so it takes them by `&`, and the same call of it is a borrow error.

### Operands and memory

A register alone never gives access to memory. A memory operand is an address and a right:

```
mov(&mut rax, rdi.index(rcx, 8).at(16).mem(&xs[i]));    // mov rax, [rdi+rcx*8+16]
mov_mem(rdi.mem(&mut xs[j]), rax);                      // mov [rdi], rax
```

`&xs[i]` is an ordinary borrow. It emits nothing, its bound is proved, and so is that the
address is that of `xs[i]`. A `Grant` can stand in the place of the borrow. A constant table is a
`static`, whose type has the `align` that the instruction needs: `MASK.mem(&MASK)`. So a pointer
still means nothing without its permission, and a wrong address is a failed proof. An address in a
register is a number, and any instruction may calculate with it.

What is written is a `&mut Mem<T>`, a union with `Unset` and `Set` like the registers. So memory
that has no value yet, on the stack or behind a `Grant` whose slot is `Uninit`, can be filled by asm
code.

An `asm fn` of your own takes the address in a register, and the right to the memory beside it,
which emits nothing:

```
asm x86_64 fn third(d: &mut Gpr, at: &Gpr, xs: &[u64])
    needs(@(2 < xs.len()), @(at.get() === xs.ptr().addr()))
    gives(@(final!(d) === Set(xs[2])))
{
    mov(&mut d, at.at(16).mem(&xs[2]));
}
```

Where an instruction cannot encode a combination, or faults on it, its `needs` says so with
`operand!(s)`, which is how `s` was written: `Register(n)`, `Memory(address)` or `Constant(c)`. The
functions over it, such as `imm32` and `no_constant`, are ordinary logic fns, so a new restriction
of the hardware needs no new rule.

`xs.ptr()` is the pointer to a place, and `xs.ptr().addr()` its address. It goes with the name `xs`,
as if each variable and each borrow had a second, logical variable for it, and a call passes it
along. So it is no function of the value: two equal values have addresses of their own. Proofs and
contracts may name it anywhere. Only asm code may compute it at run time.

A function with vector code asks its caller for an aligned buffer with an ordinary logic fn,
`std::mem::aligned`, over the pointer. `foundation` declares it and `std` re-exports it:

```
logic fn aligned<T>(p: Ptr<T>, n: Nat) -> Prop { p.addr() % n === 0 }

fn fold(xs: &[u8]) -> u64
    needs(h: @aligned(xs.ptr(), 32))
{ .. }

if xs.is_aligned(32) { return fold(&xs); }
```

The caller has an aligned buffer by the `align` of a type, or by this test at run time. In the
shipped code 30% of the x86-64 functions use an aligned instruction on a pointer whose alignment
they never test. `_` passes the fact on as it is. Where the number matters, the program opens it
once, `let at: @unfold!(aligned(xs.ptr(), 32)) = h;`, and `linear` finds the rest, such as that
`xs[8..]` is aligned too for elements of 4 bytes.

A variable of the surrounding function, or stack data declared with `let` in asm code, can be
an operand too: `add(&mut rax, s[0])`. The compiler places it and writes the address. Asm
code never touches the stack pointer.

### Control flow

Asm code is a straight list of instructions and labels. A jump is an instruction with a label for
its operand, and any label of the block will do:

```
    cmp(rcx, 0);
    jne('other);            // the test and the jump are one instruction
    mov(&mut rax, y);
    jmp('end);              // always jumps
'other:
    add(&mut rax, 1);
'end: needs(@(matches!(rax, Set(_))))
    rax.get()
```

Some instructions do more than jump. `cbz(x0, 'done)` on aarch64 also compares a register with 0,
and `loop_('next)` on x86-64 also counts `rcx` down. Each says in its contract what is true where it
jumps, and on the next line where it does not. There is no `if`, `else`, `loop` or `while` in asm
code, so the instruction that runs is always the one that the source shows.

**A label may ask for something, and each way to it proves that.** This is the idea of typed
assembly, with contracts for types. `needs` is checked for each jump and for the line above. The
code after the label is checked once.

**What no path changes needs no words.** All paths to a label pass some last common point: the line
above for the top of a loop, the first jump for code that is skipped. What was known there is still
known after the label, unless it is about something that a path from there to the label changes. In
`add_n` the label does not speak of `rsi`, `rdi` and `rdx`, which no round changes. About `rcx`, the
carry and `i` it does. In the shipped code about 70% of the jump targets are reached only from
above, and most of these need little or nothing.

Many labels that ask for the same can share it: a kept binding made before them holds at each, if
each way there proves it, as at the top of a loop in ordinary code.

An interpreter jumps through a table, which is a list of labels. The two instructions are written
out:

```
    let ops = ['stop, 'push, 'plus, 'dup];
    ..
    lea(&mut r8, ops);
    jmp_mem(r8.index(rdi, 8).mem(&ops[op]));
'push: needs(@(op === 1))                       // the jump proves it from the place in the table
```

The right `&ops[op]` proves that the index is in range, as for any load. A program may keep the
table's address in a register and load it once.

Rare code stands behind the `return;` of an `asm fn`, so that the usual path runs no extra jump.
`#[align(32)]` before a label places it at a multiple of 32.

With labels and jumps 91% of the x86-64 functions that we looked at and that use no MMX or x87
register can be written, and 89% of the aarch64 ones. With tables it is 97% and 99%.

### What asm code cannot do

**Between its braces, a block runs only instructions that the program writes.** The brackets hold
ordinary code, which runs before the block: `[rax = a + b, rsi = xs.ptr()]`. In the braces the list
in `asm.code` is closed. Whatever would make the compiler choose an instruction is an error there:
operators, `if` (but for `cfg!`), loops, `match`, ordinary calls, destructors, and a store with `=`,
where `mov_mem` says which instruction it is. All logical code is allowed, because it emits nothing.
An ordinary call stands in an input, or between two blocks.

A block's value may hold a proof, as any block's may. That is how a fact about something
other than the value, such as a variable that the block stored, reaches the code after it.

### Architectures and CPU features

Asm code says which architecture it is for: `asm x86_64 { .. }`, and `asm x86_64 fn` for a function.
So a reader sees it where the code is. The registers of that architecture are there by name. Its
instructions and register types are items of `foundation::arch::x86_64`, and are imported as any
others. They are in `foundation`, the crate below `std`, so that `std` can be written with asm code
too.

The name selects nothing. Which code goes into which build is what `cfg` is for, and asm code for
another architecture than the build's is an error unless `cfg` leaves it out. `#[cfg(target_arch =
"..")]` on an `asm fn`, a module or a block works as it does today. For several versions in one
function that is clumsy, since the last one has to list every architecture that it is not for. So
the RFC changes what `if cfg!(..)` means, in all code: the branch that is not selected is left out,
as by `#[cfg]`, where today both are checked. Then the versions stand in an `if` chain, as in the
summary, and every one proves the contract of the function around them. In a function with a result,
a chain that lacks the build's architecture and has no last `else` lacks a value, which is an error
like any other.

The price is that a build no longer checks the branch that it does not select, such as the body of
`if cfg!(debug_assertions)` in a release build.

Only the branch is left out. What stands after an `if cfg!(..) { return ..; }` is checked in every
build, as today, so asm code for another architecture belongs in an `else`. Where the selected
branch of a chain returns, code after the chain is an error, as nothing reaches it. So is code after
a `loop` whose only `break` is left out. In asm code no path goes round a selected `return;`, so
what stands after it is an error too, unless a label stands before it.

A form that leaves out code must not reach a signature, which RFC 0050 keeps the same in every
configuration. So `cfg!` becomes an error there, where today a contract may contain it: then
`gives(@(cfg!(debug_assertions) ==> p))` promises different things in two builds. A signature may
still name a constant or a type that differs, as before.

A feature that only some CPUs have is a test at run time:

```
use foundation::arch::x86_64::has_avx2;         // under the same `cfg` where a file is for several

fn sum(xs: &[u32]) -> (r: u32) gives(@(r === total(xs))) {
    if has_avx2() { asm x86_64 { .. } } else { asm x86_64 { .. } }
}
```

`has_avx2()` proves `@Has(Avx2)`, which the AVX2 instructions need. Using one without the test is a
compile error. In a build for CPUs that all have AVX2 the test costs nothing, and the program does
not run on others, as in C.

The test is an ordinary call where the program writes it. The first one in a run asks the CPU, and
the answer is kept, as Rust's `is_x86_feature_detected!` does. Asking took about 20 microseconds on
a virtual machine, and reading the kept answer well under a nanosecond. The proof costs nothing and
holds for the whole run. So a program tests once, outside its loops, and the functions inside ask
for the proof: `fn sum_avx2(xs: &[u32]) -> u32 needs(@Has(Avx2))`.

### Exactly these instructions

Between a block's first and last instruction the machine code is what is written, in that order
(`asm.exact`). Getting the inputs in and the result out, saving registers and the like stay outside.
The copy of an `asm fn` that is called has a frame around its instructions, if it has stack data,
and a `ret`. A block that runs is never removed, repeated or moved past another block. What the
machine cannot encode is an error, not other code. `#[align(32)]` before a label is the one way to
ask for padding. Targets that want a landing instruction where a table jumps to, such as `endbr64`,
get it from the program, which is an error to forget.

### The instructions that the examples use

These are the declarations in `foundation::arch::x86_64` that the examples rely on, without the text
for the assembler. `W` stands for 18446744073709551616. *Flags* stands for an entry `&mut Flag<..>`
in `needs` for each flag that the instruction writes and, in `gives`, that each one it leaves
defined is `Set`. That `d` is `Set` afterwards is left out too, where `===` with a `Set` does not
say it.

| Instruction | `needs` | `gives` |
|---|---|---|
| `mov(d: &mut Gpr, s: u64)` | | `final!(d) === Set(s)` |
| `mov32(d: &mut Gpr, s: u32)` | | `final!(d) === Set(s)`: the upper half is 0. So do `add32` and most others on 4 bytes |
| `mov8(d: &mut Gpr, s: u8)` | | `final!(d).u8() === s`; the bytes above are kept where `d` is `Set` |
| `movzx8(d: &mut Gpr, s: u8)` | `no_constant` of `s` | `final!(d) === Set(s)` |
| `mov_mem(d: &mut Mem<u64>, s: u64)` | `no_memory`, `imm32` of `s` | `final!(d) === Set(s)` |
| `mov32_mem(d: &mut Mem<u32>, s: u32)`, `mov8_mem` | `no_memory` of `s` | `final!(d) === Set(s)` |
| `zero(d: &mut Gpr)` | flags | `final!(d) === Set(0)`; carry and overflow are false, the zero flag true |
| `lea(d: &mut Gpr, a: Address)` | | `final!(d) === Set(a)` |
| `add(d: &mut Gpr, s: u64)` | `d` is `Set`, flags, `imm32` of `s` | `final!(d).get() + num(final!(c).get()) * W === d.get() + s`, with `c` the carry |
| `add_mem(d: &mut Mem<u64>, s: u64)` | as `add`, and `no_memory` of `s` | as `add` |
| `adc`, as `add` | the carry is `Set` | as `add`, with `+ num(c.get())` on the right |
| `sub`, as `add` | as `add` | `final!(d).get() + s === d.get() + num(final!(c).get()) * W` |
| `cmp(a: u64, s: u64)` | flags, `imm32` of `s`, not both in memory, `a` no constant | the carry is `a < s`, the zero flag `a === s`, sign and overflow the order as signed numbers |
| `test(a: u64, s: u64)` | as `cmp` | the zero flag is that `a & s` is 0 |
| `inc(d: &mut Gpr)`, `dec` | `d` is `Set`, flags but not the carry | `final!(d) === Set((d.get() + 1) % W)`, or `Set((d.get() + 18446744073709551615) % W)` |
| `neg(d: &mut Gpr)` | `d` is `Set`, flags | `final!(d).get() + d.get() === num(final!(c).get()) * W`, with `c` the carry |
| `mul(b: u64)` | `a: &mut Rax`, `Set`; `d: &mut Rdx`; flags; `no_constant` of `b` | `final!(a).get() + final!(d).get() * W === a.get() * b`; carry and overflow |
| `mulx(hi: &mut Gpr, lo: &mut Gpr, b: u64)` | `a: Rdx`, `Has(Bmi2)`, `no_constant` of `b` | `final!(lo).get() + final!(hi).get() * W === a.get() * b` |
| `popcnt(d: &mut Gpr, s: u64)` | flags, `Has(Popcnt)`, `no_constant` of `s` | `final!(d).get() <= 64` |
| `shl_cl(d: &mut Gpr)` | `c: Rcx`, `d` is `Set`, flags | `d` shifted left by `c.u8() % 64`; nothing of any flag |
| `setb(d: &mut Gpr)` | `c: Carry` | `final!(d).u8() === num(c.get())`; the bytes above as `mov8` |
| `zero_xmm(d: &mut Vector)` | `low16` of `d` | the lowest 16 bytes of `final!(d)` are 0, and those above are kept |
| `movdqu<T>(d: &mut Vector, s: T)`, for `T` of 16 bytes | `low16` of `d`, `no_constant` of `s` | `final!(d).read<T>() === s` |
| `movdqu_mem<T>(d: &mut Mem<T>, s: T)` | `low16`, `no_memory`, `no_constant` of `s` | `final!(d) === Set(s)` |
| `pxor(d: &mut Vector, s: [u8; 16])` | `d` is `Set`, `aligned` to 16 and `no_constant` of `s`, `low16` | each byte is the `^` of the two |
| `movq(d: &mut Gpr, s: [u64; 1])` | `low16`, `no_memory`, `no_constant` of `s` | `final!(d) === Set(s[0])` |
| `je(to: Label)`, `jne`, `jb`, `ja`, `jae` | the flags each reads | `taken` is the zero flag, its opposite, the carry, that neither is set, or that the carry is not |
| `loop_(to: Label)` | `c: &mut Rcx`, `Set` | `final!(c) === Set((c.get() + 18446744073709551615) % W)`; `taken` is that it is not 0 |
| `jmp(to: Label)`, `jmp_mem(to: &Mem<Label>)` | | the result `!`: it always jumps |

The instructions that set the zero flag from a result say both `final!(z).get() ==> final!(d).get()
=== 0` and `!final!(z).get() ==> 0 < final!(d).get()`, and `cmp` says of each flag what follows from
it and from its opposite. `neg` and `sub` state sums, since today's search does not look into a
subtraction under `%`. In these forms a proof uses the contracts without being told to, or with one
line that restates what a flag said.

### Trust

The contract of each instruction in `foundation::arch` is assumed. So are the CPU's features, what
is said of addresses, and that the backend places the code as `asm.exact` says and passes a pointer
where a signature has `.ptr()` of a parameter. It adds these rows to [the trust
model](../TRUST.md):

| ID | What it asserts | What would detect a violation |
|---|---|---|
| `trusted.instructions` | Each instruction of `foundation::arch` does what its contract says on every CPU with the features it needs, changes nothing that its signature does not name and that another declared instruction reads, never faults under its `needs`, and its text assembles to that instruction | Contracts generated from vendors' formal models where these exist (Arm publishes one); each contract run against the CPU on random and edge inputs |
| `trusted.addresses` | Every place, also one without bytes, has an address that is not 0, stays the same for as long as the variable or the loan lasts, and ends at least 4096 bytes before the end of the address space. One with bytes is aligned for its type and starts at address 4096 or later | Run-time checks in a test build; the target's memory map |
| `trusted.cpu-features` | `has_f()` answers for every CPU that the program may run on, and a target's features are there | Comparison with the operating system's own report |

`trusted.backend` gains: placing a block's instructions, jumps and calls unchanged with the
registers they name, keeping the code around them correct for what they change, the frame of a copy,
with the return address that it saves on aarch64, and treating a pointer whose address asm code
reads as one that may come back from it.

### Known limits

- The addresses of labels cannot stand in the program's own data, as in bytecode that holds the
  address of each handler. Code between labels cannot call an ordinary function in the middle of its
  work.
- A jump through a table proves what each label in it asks for. An interpreter with 200 operations
  that jumps from the end of each one has 40,000 such checks. They are few where the labels ask for
  little, or say it in a kept binding. A table with a contract of its own can be added if this is
  slow.
- A loop is not marked as one. A reader finds it by a jump back.
- In an `asm` block, which has no `return`, rare code costs the usual path one `jmp` over it.
- A permission that a path to a label assigns has to fit its type at every way there, also where the
  code after the label does not use it.
- Two asm functions are needed where one operand may be in a register or in memory.
- A load of two registers at once, such as `ldp`, takes two neighbouring places. A vector register
  loaded from two fields of different kinds, such as a pointer beside its length, has no contract
  yet.
- Memory without a value is filled one operand at a time. A struct larger than one store becomes
  `Init` as a whole only when each field has a cell of its own. A run of cells under one permission
  has no operand yet, so a copy into a new allocation holds a `Grant` for each cell. An `asm fn`
  that is lent stack data without a value cannot fill it in pieces.
- The value of a register can be proved only as far as the contracts of the instructions state it.
  The first contracts of bit operations and of vector shuffles will be weak.

## What was tried

Nothing in this syntax has been compiled. The tests below used scripts, stand-ins and, some of them,
earlier forms of the design. Each says which.

**Shipped code against the rules.** A script followed every register and flag through 3,068 x86-64
and 996 aarch64 functions of hand-written assembly from thirteen libraries, among them OpenSSL,
libgcrypt, GMP, x264, libvpx, glibc and LuaJIT. It asks whether the rules for registers and control
flow can express the function. It proves nothing about memory. 12% of the x86-64 functions use MMX
or x87 registers, which this RFC leaves out. Of the others fit:

| | x86-64 | aarch64 |
|---|---|---|
| With labels and jumps | 91% | 89% |
| Also with tables of labels | 97% | 99% |

The rest changes the stack, enters the operating system or changes a CPU mode. No function fails
because of what a register may hold. Scalable vectors (SVE) are left out. By their names, 148 of 247
x86-64 string functions of glibc may read past the end of what they are given, which the script does
not see and `asm.mem.right` refuses.

The same script measured what the forms have to be good at: 19% of the x86-64 instructions and 27%
of the aarch64 ones read a register that they also write, 11% and 7% of the functions read one value
both as signed and as unsigned, and 11% of both do arithmetic on an address for which a separate
kind of contents would need conversions.

**Shipped routines on today's compiler.** Five routines were written as ordinary Proverb, with
registers as the unions of this RFC and stand-ins for the instructions: libgcrypt's big-number add
and its multiply-and-add, OpenSSL's constant-time compare, one AES block, and the negation for
P-256. All five were proved to stay in their buffers, and six broken versions were refused. The four
with loops need the higher search limits that this RFC asks for. They take 12 to 18 lines of proof
each. About half of those say only that what is read now is what was written before, which a hole
does by itself under `asm.reg.facts`.

Registers with methods, `rax.set(x)` and `rax.get()`, were tried in small programs: a loop that
keeps a sum in a register was proved, and reading a register that was not set was refused. The
arithmetic of `add_n` above, of a sum over a slice and of a loop entered in its middle is proved
with contracts in the form of the table above. With other forms of the same contracts it was not:
today's search does not use a `!==`, or a subtraction under `%`, in those places.

Labels were tried in the same way, each as a function that never returns. The compiler proved the
full result of a loop entered in its middle, accepted three handlers of an interpreter that jump to
each other, and refused a wrong step, a jump to the wrong label and a read of a register that was
never written. One loop with a skipped step was written with structured control flow and with labels
alone, where the facts that `asm.label.facts` keeps were written out by hand. Both were proved, with
about as much proof text. No tool computes those facts yet.

**Contracts on a CPU.** `adc`, `sub`, `cmp`, `inc`, `dec`, `neg`, `mul`, `mulx`, `shl_cl`, `setb`,
`mov8`, `movzx8` and `popcnt` were run on about 450 pairs of edge values, and did what the table
says. The vector instructions, `lea` and `test` have not been run against their contracts.

**Machine code.** In the first form of the design, a prototype wrote the machine code of six shipped
x86-64 routines and one for aarch64. It was the shipped code except for a second `ret`, two sign
extensions and the way one round count is read. The x86-64 routines agree with C on 200,000 random
inputs each, except one that was run on 10,000. A checker followed twelve more by hand, among them
SHA-256 for both CPUs, glibc's `memcpy` for aarch64 and x264's CABAC coder: at most seven
instructions changed or were added. For those twelve, the bounds took 137 lines of proof text for
1,487 instructions, and the listings were about twice as long as the assembly.

**Routines in the present form.** A reviewer wrote nine by hand: a bytecode interpreter with a jump
table, a list insertion, `memcpy`, a vector sum, a branch-free binary search, 256-bit addition and
multiplication, an aarch64 loop, clamping of signed numbers, and code that spills to the stack. The
list showed that pointers that may be absent had no form, and the interpreter that labels could not
use what holds from the start of the block. The rules have both now. No proof about the nine has run
as a whole.

**Random programs on a CPU.** In the first form, two reviewers wrote models of the rules for
registers, flags, joins and jumps, and made random programs. The 138,000 that the models accept were
run on an x86-64 CPU, each on three inputs. No register, flag or byte that the rules call known had
another value. What a register may be read as has changed since, and the labels of this form did not
exist then.

**What it showed about proof search.**

- Each instruction adds the facts of its contract, flags included. When this was tried, the search
  stopped at 32 facts and 32 unknowns, which a loop of 13 instructions reached. It has 64 of each
  today. The RFC raises both to 96, and the inequalities that it may keep from 256 to 4096. Checking
  an empty program with `std` took the same time with either limit. In straight-line code with the
  higher limits, 50 pairs of a load and an addition from one slice took 0.6 seconds, 100 took 2 and
  200 took 8.
- After a loop's round, today's search has forgotten facts about parts of a struct that the round
  never wrote. Every struct has this, and with one place for each register most asm code would.
- A conditional jump gives an implication about the flags, so a proof that needs the compared
  numbers later may take a line of its own.
- Where a path to a label writes a register, the label has to ask that it is `Set`, even where every
  path writes it. Today's compiler does the same after an `if`.
- After a store into a slice, today's search has forgotten that its length is the same. A routine
  that stores twice into one slice needs that, in ordinary code too.
- Bit operations have no laws that a hole uses, so the contracts of `and` and of the instructions
  that gather bits have to state bounds.

Blocks of several hundred instructions need a search that takes fewer facts for each goal. That is
part of the build.

## Rules

| Rule | Examples |
|---|---|
| `syntax.asm` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/label-entered-in-the-middle.accept.json`, `litmus-packages/asm-code/arch-not-named.reject.json`, `litmus-packages/asm-code/asm-in-logic.reject.json`, `litmus-packages/asm-code/trait-member.reject.json` |
| `asm.code` | `litmus-packages/asm-code/alias-names-a-register.accept.json`, `litmus-packages/asm-code/cfg-before-a-jump.accept.json`, `litmus-packages/asm-code/cfg-if-in-asm-code.accept.json`, `litmus-packages/asm-code/cfg-selected-write.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/instruction-by-path.accept.json`, `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/jumps-to-one-point.accept.json`, `litmus-packages/asm-code/logic-fn-beside-an-instruction.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/break-out-of-a-block.reject.json`, `litmus-packages/asm-code/cfg-name-after-a-label.reject.json`, `litmus-packages/asm-code/cfg-return-then-code.reject.json`, `litmus-packages/asm-code/hint-in-asm-code.reject.json`, `litmus-packages/asm-code/if-in-asm-code.reject.json`, `litmus-packages/asm-code/jump-result-as-a-value.reject.json`, `litmus-packages/asm-code/ordinary-arithmetic.reject.json`, `litmus-packages/asm-code/ordinary-call.reject.json`, `litmus-packages/asm-code/register-assigned.reject.json`, `litmus-packages/asm-code/store-by-assignment.reject.json` |
| `asm.proof` | `litmus-packages/asm-code/jump-gives-a-fact.accept.json`, `litmus-packages/asm-code/proof-inside.accept.json`, `litmus-packages/asm-code/proof-names-any-register.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/logical-variable-changed-in-a-block.reject.json`, `litmus-packages/asm-code/proof-of-an-unset-register.reject.json` |
| `asm.arch` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/feature-tested.accept.json`, `litmus-packages/asm-code/instruction-by-path.accept.json`, `litmus-packages/asm-code/logic-fn-beside-an-instruction.accept.json`, `litmus-packages/asm-code/arch-of-another-build-fn.reject.json`, `litmus-packages/asm-code/arch-of-another-build.reject.json`, `litmus-packages/asm-code/arch-other-register.reject.json`, `litmus-packages/asm-code/arch-unknown.reject.json`, `litmus-packages/asm-code/instruction-not-imported.reject.json`, `litmus-packages/asm-code/register-type-not-imported.reject.json` |
| `asm.arch.has` | `litmus-packages/asm-code/feature-of-the-build.accept.json`, `litmus-packages/asm-code/feature-tested.accept.json`, `litmus-packages/asm-code/feature-of-a-register.reject.json`, `litmus-packages/asm-code/feature-unproved.reject.json` |
| `asm.reg` | `litmus-packages/asm-code/alias-names-a-register.accept.json`, `litmus-packages/asm-code/alias-of-an-unset-register.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/input-from-a-variable-of-that-name.accept.json`, `litmus-packages/asm-code/proof-names-any-register.accept.json`, `litmus-packages/asm-code/register-in-a-logic-fn.accept.json`, `litmus-packages/asm-code/register-name-elsewhere.accept.json`, `litmus-packages/asm-code/alias-holds-the-register.reject.json`, `litmus-packages/asm-code/arch-other-register.reject.json`, `litmus-packages/asm-code/outside-the-signature.reject.json`, `litmus-packages/asm-code/proof-of-an-unset-register.reject.json`, `litmus-packages/asm-code/read-before-a-write.reject.json`, `litmus-packages/asm-code/register-name-taken.reject.json`, `litmus-packages/asm-code/register-type-not-imported.reject.json`, `litmus-packages/asm-code/stack-pointer.reject.json` |
| `asm.reg.only` | `litmus-packages/asm-code/register-in-a-logic-fn.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/register-saved-in-a-variable.reject.json`, `litmus-packages/asm-code/register-type-of-a-local.reject.json` |
| `asm.reg.read` | `litmus-packages/asm-code/bool-of-a-number.accept.json`, `litmus-packages/asm-code/carry-as-a-bool.accept.json`, `litmus-packages/asm-code/float-in-and-out.accept.json`, `litmus-packages/asm-code/label-carries-a-register.accept.json`, `litmus-packages/asm-code/next-of-a-list.accept.json`, `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/read-what-fits.accept.json`, `litmus-packages/asm-code/read-wider.accept.json`, `litmus-packages/asm-code/register-in-a-logic-fn.accept.json`, `litmus-packages/asm-code/shift-by-the-lowest-byte.accept.json`, `litmus-packages/asm-code/signed-in-and-out.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json`, `litmus-packages/asm-code/bool-of-a-number.reject.json`, `litmus-packages/asm-code/bytes-above-are-unknown.reject.json`, `litmus-packages/asm-code/char-from-a-wrong-code.reject.json`, `litmus-packages/asm-code/number-as-pointer.reject.json`, `litmus-packages/asm-code/read-before-a-write.reject.json`, `litmus-packages/asm-code/read-drops-by-itself.reject.json`, `litmus-packages/asm-code/scratch-after-the-call.reject.json`, `litmus-packages/asm-code/undefined-flag.reject.json` |
| `asm.reg.facts` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/bool-from-memory.accept.json`, `litmus-packages/asm-code/label-asks-for-set.accept.json`, `litmus-packages/asm-code/label-carries-a-register.accept.json`, `litmus-packages/asm-code/signed-in-and-out.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/usize-from-memory.accept.json`, `litmus-packages/asm-code/bound-lost-at-a-label.reject.json`, `litmus-packages/asm-code/char-from-a-wrong-code.reject.json`, `litmus-packages/asm-code/label-does-not-ask-for-set.reject.json`, `litmus-packages/asm-code/written-on-one-path.reject.json` |
| `asm.input` | `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/carry-chain.accept.json`, `litmus-packages/asm-code/float-in-and-out.accept.json`, `litmus-packages/asm-code/input-by-cfg.accept.json`, `litmus-packages/asm-code/input-from-a-variable-of-that-name.accept.json`, `litmus-packages/asm-code/input-is-an-expression.accept.json`, `litmus-packages/asm-code/input-of-an-end-address.accept.json`, `litmus-packages/asm-code/move-out-to-a-variable.accept.json`, `litmus-packages/asm-code/signed-in-and-out.accept.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/feature-of-a-register.reject.json`, `litmus-packages/asm-code/input-given-twice.reject.json`, `litmus-packages/asm-code/input-names-a-register.reject.json`, `litmus-packages/asm-code/input-of-a-narrower-type.reject.json`, `litmus-packages/asm-code/input-of-an-array.reject.json`, `litmus-packages/asm-code/pointer-to-no-bytes.reject.json`, `litmus-packages/asm-code/store-by-assignment.reject.json` |
| `asm.stack` | `litmus-packages/asm-code/inline-call-with-stack-data.accept.json`, `litmus-packages/asm-code/label-with-stack-data.accept.json`, `litmus-packages/asm-code/stack-data-after-any-write.accept.json`, `litmus-packages/asm-code/stack-data-any-index.accept.json`, `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/label-with-stack-data-on-one-path.reject.json`, `litmus-packages/asm-code/stack-data-after-any-write.reject.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json`, `litmus-packages/asm-code/stack-data-with-a-value.reject.json` |
| `asm.block` | `litmus-packages/asm-code/block-gives-a-proof.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/label-at-the-end.accept.json`, `litmus-packages/asm-code/break-out-of-a-block.reject.json`, `litmus-packages/asm-code/label-of-another-block.reject.json`, `litmus-packages/asm-code/logical-variable-changed-in-a-block.reject.json`, `litmus-packages/asm-code/return-from-a-block.reject.json` |
| `asm.block.facts` | `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/block-gives-a-proof.accept.json`, `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/block-keeps-its-facts.reject.json` |
| `asm.fn` | `litmus-packages/asm-code/alias-of-an-unset-register.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/fixed-register-as-a-result.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/rare-code-after-a-return.accept.json`, `litmus-packages/asm-code/right-and-logical-parameters.accept.json`, `litmus-packages/asm-code/arch-of-another-build-fn.reject.json`, `litmus-packages/asm-code/asm-fn-as-a-value.reject.json`, `litmus-packages/asm-code/asm-fn-called-outside.reject.json`, `litmus-packages/asm-code/broken-promise.reject.json`, `litmus-packages/asm-code/input-changed-inside.reject.json`, `litmus-packages/asm-code/label-in-an-asm-fn.reject.json`, `litmus-packages/asm-code/operand-left-unwritten.reject.json`, `litmus-packages/asm-code/outside-the-signature.reject.json`, `litmus-packages/asm-code/right-has-no-length.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json`, `litmus-packages/asm-code/scratch-across-rounds.reject.json`, `litmus-packages/asm-code/scratch-after-the-call.reject.json` |
| `asm.fn.needs` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/flags-one-by-one.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/shift-by-the-lowest-byte.accept.json`, `litmus-packages/asm-code/alias-holds-the-register.reject.json`, `litmus-packages/asm-code/carry-lost.reject.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `asm.fn.call` | `litmus-packages/asm-code/call-and-inline-prove-the-same.accept.json`, `litmus-packages/asm-code/call-with-the-address-of-stack-data.accept.json`, `litmus-packages/asm-code/call-with-x30.accept.json`, `litmus-packages/asm-code/calls-itself.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/inline-call-with-stack-data.accept.json`, `litmus-packages/asm-code/rare-code-after-a-return.accept.json`, `litmus-packages/asm-code/call-with-stack-data.reject.json`, `litmus-packages/asm-code/call-with-x30-as-an-argument.reject.json`, `litmus-packages/asm-code/call-without-x30.reject.json`, `litmus-packages/asm-code/stack-data-handed-to-a-call.reject.json` |
| `asm.fn.expand` | `litmus-packages/asm-code/call-and-inline-prove-the-same.accept.json`, `litmus-packages/asm-code/inline-call-with-stack-data.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/asm-fn-with-a-hint.reject.json`, `litmus-packages/asm-code/expands-to-itself.reject.json`, `litmus-packages/asm-code/inline-in-ordinary-code.reject.json`, `litmus-packages/asm-code/inline-of-an-instruction.reject.json`, `litmus-packages/asm-code/register-without-an-encoding.reject.json`, `litmus-packages/asm-code/stack-data-handed-to-a-call.reject.json` |
| `asm.operand` | `litmus-packages/asm-code/constant-of-four-bytes.accept.json`, `litmus-packages/asm-code/negative-constant.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/read-narrower.accept.json`, `litmus-packages/asm-code/read-what-fits.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/large-constant.reject.json`, `litmus-packages/asm-code/read-drops-by-itself.reject.json`, `litmus-packages/asm-code/right-has-no-length.reject.json` |
| `asm.operand.memory` | `litmus-packages/asm-code/bool-stored.accept.json`, `litmus-packages/asm-code/fill-a-new-cell.accept.json`, `litmus-packages/asm-code/local-without-a-value.accept.json`, `litmus-packages/asm-code/move-out-to-a-variable.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/stack-data.accept.json`, `litmus-packages/asm-code/address-register-changed-inside.reject.json`, `litmus-packages/asm-code/memory-left-without-a-value.reject.json`, `litmus-packages/asm-code/memory-of-another-size.reject.json`, `litmus-packages/asm-code/operand-left-unwritten.reject.json`, `litmus-packages/asm-code/place-that-is-no-such-value.reject.json`, `litmus-packages/asm-code/value-lost-before-a-label.reject.json` |
| `asm.operand.form` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/constant-of-four-bytes.accept.json`, `litmus-packages/asm-code/negative-constant.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/large-constant.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json`, `litmus-packages/asm-code/register-without-an-encoding.reject.json`, `litmus-packages/asm-code/two-memory-operands.reject.json`, `litmus-packages/asm-code/unaligned.reject.json` |
| `asm.operand.order` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/fixed-register-as-a-result.accept.json`, `litmus-packages/asm-code/mul-add.accept.json`, `litmus-packages/asm-code/address-register-changed-inside.reject.json`, `litmus-packages/asm-code/input-changed-inside.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json` |
| `asm.mem.address` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/address-of-the-place-lent.accept.json`, `litmus-packages/asm-code/address-through-a-tuple-passed-on.accept.json`, `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/aligned-by-a-test.accept.json`, `litmus-packages/asm-code/aligned-by-its-type.accept.json`, `litmus-packages/asm-code/alignment-of-a-part.accept.json`, `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/call-with-the-address-of-stack-data.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json`, `litmus-packages/asm-code/field-through-a-grant.accept.json`, `litmus-packages/asm-code/input-of-an-end-address.accept.json`, `litmus-packages/asm-code/is-aligned.accept.json`, `litmus-packages/asm-code/length-from-an-address.accept.json`, `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/next-of-a-list.accept.json`, `litmus-packages/asm-code/slice-with-elements-is-aligned.accept.json`, `litmus-packages/asm-code/static-table.accept.json`, `litmus-packages/asm-code/step-below-a-buffer.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-in-a-logic-fn.reject.json`, `litmus-packages/asm-code/address-in-a-result.reject.json`, `litmus-packages/asm-code/address-of-a-tuple-parameter.reject.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/address-out-of-range.reject.json`, `litmus-packages/asm-code/address-past-the-end.reject.json`, `litmus-packages/asm-code/address-through-an-accessor.reject.json`, `litmus-packages/asm-code/alignment-of-a-part.reject.json`, `litmus-packages/asm-code/array-of-no-known-length-may-be-unaligned.reject.json`, `litmus-packages/asm-code/distance-of-two-lent-slices.reject.json`, `litmus-packages/asm-code/empty-slice-may-be-unaligned.reject.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/guarded-address-gives-no-fact.reject.json`, `litmus-packages/asm-code/write-back-changes-the-base.reject.json`, `litmus-packages/asm-code/wrong-address.reject.json` |
| `asm.mem.right` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/bool-from-memory.accept.json`, `litmus-packages/asm-code/bool-stored.accept.json`, `litmus-packages/asm-code/bytes-as-a-number.accept.json`, `litmus-packages/asm-code/contents-change.accept.json`, `litmus-packages/asm-code/field-through-a-grant.accept.json`, `litmus-packages/asm-code/fill-a-new-cell.accept.json`, `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/next-of-a-list.accept.json`, `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/right-and-logical-parameters.accept.json`, `litmus-packages/asm-code/static-table.accept.json`, `litmus-packages/asm-code/stores-into-one-slice.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/usize-from-memory.accept.json`, `litmus-packages/asm-code/equal-values-wrong-place.reject.json`, `litmus-packages/asm-code/marked-memory-operand.reject.json`, `litmus-packages/asm-code/memory-of-another-size.reject.json`, `litmus-packages/asm-code/no-right-to-memory.reject.json`, `litmus-packages/asm-code/number-into-a-bool.reject.json`, `litmus-packages/asm-code/out-of-bounds.reject.json`, `litmus-packages/asm-code/store-in-a-loop-changes-the-slice.reject.json`, `litmus-packages/asm-code/store-through-shared.reject.json`, `litmus-packages/asm-code/table-wrong-place.reject.json`, `litmus-packages/asm-code/wrong-address.reject.json` |
| `asm.jump` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/cfg-before-a-jump.accept.json`, `litmus-packages/asm-code/counts-and-jumps.accept.json`, `litmus-packages/asm-code/early-return.accept.json`, `litmus-packages/asm-code/interpreter.accept.json`, `litmus-packages/asm-code/jump-back-from-the-middle.accept.json`, `litmus-packages/asm-code/jump-gives-a-fact.accept.json`, `litmus-packages/asm-code/leave-two-loops.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/rare-code-after-a-return.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/two-branches.accept.json`, `litmus-packages/asm-code/code-after-a-jump.reject.json`, `litmus-packages/asm-code/jump-fact-at-the-label.reject.json`, `litmus-packages/asm-code/jump-result-as-a-value.reject.json`, `litmus-packages/asm-code/label-in-an-asm-fn.reject.json`, `litmus-packages/asm-code/never-reached.reject.json`, `litmus-packages/asm-code/undefined-flag.reject.json` |
| `asm.label` | `litmus-packages/asm-code/interpreter.accept.json`, `litmus-packages/asm-code/jump-back-from-the-middle.accept.json`, `litmus-packages/asm-code/jumps-to-one-point.accept.json`, `litmus-packages/asm-code/label-at-the-end.accept.json`, `litmus-packages/asm-code/label-entered-in-the-middle.accept.json`, `litmus-packages/asm-code/label-under-cfg.accept.json`, `litmus-packages/asm-code/leave-two-loops.accept.json`, `litmus-packages/asm-code/loops-and-tests.accept.json`, `litmus-packages/asm-code/rare-code-after-a-return.accept.json`, `litmus-packages/asm-code/two-branches.accept.json`, `litmus-packages/asm-code/label-of-another-block.reject.json`, `litmus-packages/asm-code/label-reached-only-from-itself.reject.json`, `litmus-packages/asm-code/label-twice.reject.json`, `litmus-packages/asm-code/label-unused.reject.json`, `litmus-packages/asm-code/label-without-its-jump.reject.json` |
| `asm.label.facts` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/counts-and-jumps.accept.json`, `litmus-packages/asm-code/fact-of-a-jump-above-a-loop.accept.json`, `litmus-packages/asm-code/interpreter.accept.json`, `litmus-packages/asm-code/jump-back-from-the-middle.accept.json`, `litmus-packages/asm-code/jump-ends-an-alias.accept.json`, `litmus-packages/asm-code/jump-gives-a-fact.accept.json`, `litmus-packages/asm-code/jumps-to-one-point.accept.json`, `litmus-packages/asm-code/label-after-a-write.accept.json`, `litmus-packages/asm-code/label-asks-for-set.accept.json`, `litmus-packages/asm-code/label-carries-a-kept-fact.accept.json`, `litmus-packages/asm-code/label-carries-a-register.accept.json`, `litmus-packages/asm-code/label-entered-in-the-middle.accept.json`, `litmus-packages/asm-code/label-keeps-what-no-path-changes.accept.json`, `litmus-packages/asm-code/label-with-stack-data.accept.json`, `litmus-packages/asm-code/leave-two-loops.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/two-branches.accept.json`, `litmus-packages/asm-code/bound-lost-at-a-label.reject.json`, `litmus-packages/asm-code/call-changes-a-register.reject.json`, `litmus-packages/asm-code/cfg-name-after-a-label.reject.json`, `litmus-packages/asm-code/jump-fact-at-the-label.reject.json`, `litmus-packages/asm-code/label-does-not-ask-for-set.reject.json`, `litmus-packages/asm-code/label-knows-only-its-needs.reject.json`, `litmus-packages/asm-code/label-with-a-stale-kept-fact.reject.json`, `litmus-packages/asm-code/label-with-stack-data-on-one-path.reject.json`, `litmus-packages/asm-code/label-wrong-step.reject.json`, `litmus-packages/asm-code/scratch-across-rounds.reject.json`, `litmus-packages/asm-code/store-in-a-loop-changes-the-slice.reject.json`, `litmus-packages/asm-code/table-promises-too-little.reject.json`, `litmus-packages/asm-code/value-lost-before-a-label.reject.json`, `litmus-packages/asm-code/write-back-changes-the-base.reject.json`, `litmus-packages/asm-code/written-on-one-path.reject.json` |
| `asm.label.table` | `litmus-packages/asm-code/interpreter.accept.json`, `litmus-packages/asm-code/table-says-which.accept.json`, `litmus-packages/asm-code/table-index-past-the-end.reject.json`, `litmus-packages/asm-code/table-promises-too-little.reject.json`, `litmus-packages/asm-code/table-wrong-place.reject.json` |
| `asm.label.align` | `litmus-packages/asm-code/aligned-loop.accept.json`, `litmus-packages/asm-code/aligned-to-three.reject.json` |
| `asm.exact` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/carry-chain.accept.json`, `litmus-packages/asm-code/carry-lost.reject.json` |
| `asm.instr` | `litmus-packages/asm-code/carry-as-a-bool.accept.json`, `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/read-wider.accept.json`, `litmus-packages/asm-code/bytes-above-are-unknown.reject.json`, `litmus-packages/asm-code/own-instruction.reject.json`, `litmus-packages/asm-code/unaligned.reject.json`, `litmus-packages/asm-code/undefined-flag.reject.json` |
| `syntax.lex.names` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/inline-as-a-name.accept.json`, `litmus-packages/asm-code/asm-as-a-name.reject.json` |
| `syntax.lex.contextual` | `litmus-packages/asm-code/label-entered-in-the-middle.accept.json` |
| `syntax.fn` | `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/trait-member.reject.json` |
| `syntax.stmt` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/label-entered-in-the-middle.accept.json` |
| `cfg.helpers` | `litmus-packages/asm-code/arch-selected.accept.json`, `litmus-packages/asm-code/cfg-before-a-jump.accept.json`, `litmus-packages/asm-code/cfg-chain-without-a-last-else.accept.json`, `litmus-packages/asm-code/cfg-early-return.accept.json`, `litmus-packages/asm-code/cfg-if-in-asm-code.accept.json`, `litmus-packages/asm-code/cfg-not-in-front.accept.json`, `litmus-packages/asm-code/cfg-selected-write.accept.json`, `litmus-packages/asm-code/cfg-two-in-a-test.accept.json`, `litmus-packages/asm-code/feature-tested.accept.json`, `litmus-packages/asm-code/input-by-cfg.accept.json`, `litmus-packages/asm-code/arch-without-a-version.reject.json`, `litmus-packages/asm-code/cfg-chain-that-selects-nothing.reject.json`, `litmus-packages/asm-code/cfg-code-after-an-early-return.reject.json`, `litmus-packages/asm-code/cfg-early-return.reject.json`, `litmus-packages/asm-code/cfg-in-a-larger-test.reject.json`, `litmus-packages/asm-code/cfg-named-test.reject.json`, `litmus-packages/asm-code/cfg-nested-function-after-a-return.reject.json` |
| `cfg.placement` | `litmus-packages/asm-code/cfg-in-a-constant.accept.json`, `litmus-packages/asm-code/label-under-cfg.accept.json`, `litmus-packages/asm-code/cfg-if-in-a-constant.reject.json`, `litmus-packages/asm-code/cfg-in-a-contract.reject.json`, `litmus-packages/asm-code/cfg-in-a-proof-field.reject.json`, `litmus-packages/asm-code/cfg-in-a-selected-guarantee.reject.json` |
| `const.expr` | `litmus-packages/asm-code/cfg-in-a-constant.accept.json`, `litmus-packages/asm-code/cfg-if-in-a-constant.reject.json` |
| `syntax.attr` | `litmus-packages/asm-code/aligned-loop.accept.json`, `litmus-packages/asm-code/aligned-to-three.reject.json`, `litmus-packages/asm-code/own-instruction.reject.json` |
| `builtin.syntax` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json` |
| `syntax.expr.builtin` | `litmus-packages/asm-code/aligned-buffer.accept.json`, `litmus-packages/asm-code/operand-passed-on.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-of-a-value.reject.json`, `litmus-packages/asm-code/operand-outside-asm.reject.json` |
| `values.modes.call-site` | `litmus-packages/asm-code/load-through-a-grant.accept.json`, `litmus-packages/asm-code/marked-memory-operand.reject.json` |
| `values.modes.meaning` | `litmus-packages/asm-code/address-of-a-part-of-a-tuple.accept.json`, `litmus-packages/asm-code/address-of-the-place-lent.accept.json`, `litmus-packages/asm-code/address-through-an-accessor.reject.json` |
| `values.alias.exclusive` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/jump-ends-an-alias.accept.json` |
| `values.local` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json`, `litmus-packages/asm-code/local-without-a-value.accept.json`, `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json` |
| `logic.capture` | `litmus-packages/asm-code/address-of-a-lent-place.accept.json` |
| `values.open.borrowed` | `litmus-packages/asm-code/local-without-a-value.accept.json` |
| `core.check.element` | `litmus-packages/asm-code/stack-data-by-ranges.accept.json`, `litmus-packages/asm-code/stack-data-unwritten.reject.json` |
| `heap.grant` | `litmus-packages/asm-code/fill-a-new-cell.accept.json` |
| `values.open.join` | `litmus-packages/asm-code/label-with-stack-data.accept.json`, `litmus-packages/asm-code/label-with-stack-data-on-one-path.reject.json` |
| `ops.union` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/read-before-a-write.reject.json` |
| `values.drop.union` | `litmus-packages/asm-code/block-in-expression.accept.json` |
| `values.exclusive` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/input-changed-inside.reject.json`, `litmus-packages/asm-code/same-register-twice.reject.json` |
| `values.exclusive.extent` | `litmus-packages/asm-code/block-in-expression.accept.json`, `litmus-packages/asm-code/class-parameter.accept.json`, `litmus-packages/asm-code/input-changed-inside.reject.json` |
| `fn.contract.only` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.entries` | `litmus-packages/asm-code/alias-of-a-fixed-register.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.find` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/flags-one-by-one.accept.json`, `litmus-packages/asm-code/fixed-register-missing.reject.json` |
| `fn.contract.explicit` | `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `fn.contract.explicit.named` | `litmus-packages/asm-code/instruction-names-its-fact.accept.json`, `litmus-packages/asm-code/register-in-a-proof-list.reject.json` |
| `fn.pointer.from` | `litmus-packages/asm-code/asm-fn-as-a-value.reject.json` |
| `logic.hole.fact` | `litmus-packages/asm-code/feature-of-the-build.accept.json`, `litmus-packages/asm-code/feature-unproved.reject.json` |
| `logic.hole.goal` | `litmus-packages/asm-code/proof-inside.accept.json` |
| `logic.hole.linear.facts` | `litmus-packages/asm-code/alignment-of-a-part.accept.json`, `litmus-packages/asm-code/array-of-any-length.accept.json`, `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json`, `litmus-packages/asm-code/length-from-an-address.accept.json`, `litmus-packages/asm-code/signed-in-and-out.accept.json`, `litmus-packages/asm-code/slice-with-elements-is-aligned.accept.json`, `litmus-packages/asm-code/step-below-a-buffer.accept.json`, `litmus-packages/asm-code/stores-into-one-slice.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/equal-values-two-addresses.reject.json`, `litmus-packages/asm-code/guarded-address-gives-no-fact.reject.json` |
| `logic.hole.linear.method` | `litmus-packages/asm-code/big-number-add.accept.json` |
| `ops.no-reinterpret` | `litmus-packages/asm-code/bytes-as-a-number.accept.json`, `litmus-packages/asm-code/number-into-a-bool.reject.json` |
| `types.ptr` | `litmus-packages/asm-code/pointer-from-memory.accept.json`, `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json` |
| `mem.model` | `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/number-as-pointer.reject.json` |
| `mach.value` | `litmus-packages/asm-code/field-of-any-layout-is-aligned.accept.json` |
| `mem.no-local-ptr` | `litmus-packages/asm-code/sum-of-a-slice.accept.json`, `litmus-packages/asm-code/address-as-pointer.reject.json` |
| `mod.std.trusted` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/own-instruction.reject.json` |
| `trust.base` | `litmus-packages/asm-code/fixed-registers-found.accept.json`, `litmus-packages/asm-code/own-instruction.reject.json` |
| `ops.reachable` | `litmus-packages/asm-code/cfg-early-return.accept.json`, `litmus-packages/asm-code/cfg-early-return.reject.json`, `litmus-packages/asm-code/code-after-a-jump.reject.json`, `litmus-packages/asm-code/label-reached-only-from-itself.reject.json`, `litmus-packages/asm-code/never-reached.reject.json` |
| `fn.erase` | `litmus-packages/asm-code/erased-function-with-asm.reject.json` |

A rule from another chapter lists the cases for its revision here, and keeps its own. Some revisions
go one way and need one side. Asm code only allows more than `syntax.stmt`, `syntax.lex.contextual`,
`values.alias.exclusive`, `logic.capture`, `values.open.borrowed`, `values.drop.union` and
`heap.grant`. `logic.hole.goal`, `logic.hole.linear.method` and `mach.value` only prove more, and
`fn.pointer.from` and `fn.erase` only refuse more. The rules of chapters 97 and 111
that change are not on the main branch yet, so they have no rows. Every case is for an x86-64 build
with the features every such CPU has, unless its source selects another. A package case cannot
choose a target, so the forms that only aarch64 has, `.post`, `.pre` and operands of neighbouring
places, have none.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The registers' types are ordinary unions and structs of `foundation::arch`. Outside logical code they stand only in signatures of `asm fn`s, and a value of one is never stored. An `asm fn` is an item with visibility and generics, not a value, and not a trait member. A block has an ordinary type. |
| Contracts, logic and proofs | Asm code is proved by ordinary means. `needs` finds a register by which one it is. `p.ptr()` is a pointer that goes with the name of a place and may stand in any proof or contract, but not of a parameter of a logic function, which is a value. `operand!(p)` says how an operand is written, and stands only in asm code and in signatures of `asm fn`s. |
| Ownership and permissions | Registers borrow as local variables do. Memory is reached only through a borrow or a permission. Values that are not plain cannot enter a register. Where a signature has `.ptr()` of a parameter, a variable or a part of one is lent to it by a pointer and never as a copy. |
| Erasure and runtime behavior | Logical code, rights, and the choice between `Set` and `Unset` erase. The rest is emitted as written. |
| Modules, compilation and caching | A body is checked once, at its declaration, and so is the code after each label. As with a generic function, the copies of an `asm fn` and the code that has it `inline` are compiled again when its body changes, and nothing is checked again. Checking depends on the target's architecture and features. `foundation` and `std` are prebuilt for one target today and need a prebuilt copy for each target first. |
| Configuration | `if cfg!(..)` leaves out the branch that is not selected, in all code (RFC 0006 has both checked), and `cfg!` is an error in a signature (RFC 0050 refuses only `cfg` there). When it is built, the case `litmus-packages/code-organization/cfg-helpers.reject.json` is accepted, and moves. |
| Constants | None. A constant's initializer calls no function (`const.expr`). An RFC that allows calls there has to refuse those that reach asm code. |
| C interoperability | None. A C call stands between two blocks. A block may stand in an exported function. |
| Diagnostics | A failed proof that a register is `Set` names the write, call or path that left it `Unset`. A read of too many bits names both counts. A proof that names a flag after a later instruction changed it reads the new flag, which is an easy mistake, so a failed proof about a flag names the instruction that wrote it last. A failed proof at a jump names the label and the jump, and a fact that is not known after a label names the way in that changed it. |
| Labels (RFC 0097, proposed) | Asm code spells its labels in the same way. They name places and not loops or blocks, and `break` and `continue` do not exist there. An `asm` block is not left by a label outside it. |
| Fixed layouts and transmute (RFC 0111, proposed) | `asm.reg.read` and `asm.mem.right` use its classes and `transmute.value`. |
| The hints RFC (PR 366, to be numbered 0096) | No hint stands in asm code or before an `asm fn`: a hint is a preference, and here every instruction and its place is fixed. Hints stay useful for ordinary code. |
| Machine model (RFC 0082) | It is sequential, so instructions that order memory between threads, atomic ones and non-temporal stores wait for a model with threads. |
| Trust model and Lean model | Three new trusted rows and a wider `trusted.backend`, above. The core gains asm blocks with register places, which are ordinary places of ordinary types, the checks of `asm.operand.order`, and labels: a group of blocks that jump to each other, each checked against its own contract, with what `asm.label.facts` carries over from the point that dominates it. A loop is the only way back to earlier code in the core today. The Lean model comes first. A spike (PR 439) proved, for a small machine and an earlier form of this design, that asm code changes nothing it was not lent and that registers may be chosen late. |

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
- **Every call of an `asm fn` expanded.** Earlier versions of this RFC had that. It is one rule
  less, and makes code that shares large helpers several times longer.
- **A plain call that expands, and a word for the call instruction.** Most helpers in shipped code
  are macros, so it would save writing. But code size would then grow without a word in the source.
- **The word on the declaration, `inline asm fn`.** Whether to pay for a copy depends on the place
  of the call: a hot loop or a rare path.
- **The compiler decides.** That is right for ordinary code. Asm code says exactly what runs.
- **Any code in a block, with the compiler choosing registers for the ordinary lines.** A small edit
  to such a line can change the flags or the registers around it. It can be added later.
- **A register whose type follows the last write.** The first version of this RFC had `Rax<T>`, with
  `T` changed by each write. It needs a kind of place that no other code has, with rules of its own
  for reads, joins and results. The union needs none of them, for one kept fact about the registers
  that a loop carries.
- **A variant for each kind of content**, such as `U64`, `I64`, `F64` and `Address`. An instruction
  such as `add` works for all of them, so it would need a contract for each, and one function in
  nine would need steps between them that emit nothing. An address needs no variant to be safe,
  since `.mem` and `.ptr` ask for a proof about the number.
- **Registers as fields of a struct `cpu`.** The prefix only avoids clashes of names, which an
  error does too.
- **`let a: Rax<u64> = x;`**, where a register is declared as a variable. It needs a rule against
  two variables in one register, which places give for free.
- **A separate name for each width**, `eax` beside `rax`. Two names for one place need a
  rule about which pairs overlap.
- **A type for each kind of operand**, such as "register or constant". The owner turned it down.
  `operand!` says the same in the contract, for every restriction that hardware has.
- **Inputs by `&`.** One in five x86-64 instructions reads a register that it writes, which would be
  a borrow error.
- **`if` and loops in asm code, with fixed jumps.** Earlier versions had them, beside labels. They
  mark loops for the reader. But `if below() { .. }` runs `jae`, the opposite of what it says, and a
  table had to define the jumps of each form. Labels are needed anyway, for loops that are entered
  in the middle and for interpreters, so there were two ways to write most code. They kept what was
  known before a branch, which labels now do too (`asm.label.facts`).
- **Instructions and register types without an import.** A shipped routine uses 10 to 30
  instructions, and a list of them stands at the top of each file. In return `add` in asm code means
  what it means elsewhere in the file, and asm code needs no rule of its own for names. The owner
  chose the import.
- **Labels with contracts in ordinary code.** Their arguments would be run-time values there, since
  no register holds them. That is a function that never returns to where it was called, and
  functions have contracts already. So ordinary code keeps `break` and `continue`, and a guaranteed
  [tail call](../../issues/call-qualifiers.md) may come later.
- **Parameters for labels**, `'test(a: Nat, c: Nat) needs(..)`, given at each jump. Earlier versions
  had them. A logical variable that the code assigns does the same.
- **A table with a contract of its own**, checked once instead of at each jump. It is a second kind
  of thing with `needs`. The cost without it is under "Known limits".
- **`#[out_of_line]` on rare code.** It moves code away from where it is written.
- **Labels without a contract**, where the checker works out what holds at a label from all jumps to
  it. That takes rounds until nothing changes, and an error would show far from its cause.
- **A name that selects, `asm x86_64 { .. } else asm aarch64 { .. }`.** It would be a second way to
  say what `cfg` says, for asm code alone. The name is there for the reader, and is checked.
- **A feature test in the form of the block**, such as `asm x86_64 + avx2 { .. }`. Either it tests
  by itself, and then a loop around it tests in every round without showing it, or it only repeats
  what the instructions ask for.
- **No name, `asm { .. }`.** The build determines the architecture, so the compiler does not need
  it. But a reader would have to find the `cfg` around the code, which may be in another file.
- **`cfg!` as it is, with `#[cfg]` on each block.** It needs no change of a rule. The version for
  all other architectures then has to list those that it is not for.
- **A new form for selection, as Rust's
  [`cfg_select!`](https://doc.rust-lang.org/std/macro.cfg_select.html).** It keeps `if cfg!(..)` as
  it is in Rust, and is one more way to select code.
- **`rax.set(x)` at the top of a block**, as earlier versions had. The first lines between the
  braces were then no instructions, and needed a rule that nothing comes before them.
- **Inputs in parentheses, `asm x86_64 (rax = x) { .. }`.** It looks like a call. Brackets are what
  the capture lists of closures have in RFC 0091 (draft).
- **No inputs, only `mov(&mut rax, x)`.** The instruction loads `x` from memory. In a small function
  that clang compiled, a multiplication of two parameters, this added two stores and two loads.
  An input lets the compiler use a value where it already is.
- **A struct around the union**, with the union private. Today's search does not see through it that
  a register is `Set`, and proofs would name one more layer.
- **A head on a block that states what it proves.** A proof in the block's value does this already.
- **No name for the frame pointer.** The backend would be simpler, and 15% of the scanned
  x86-64 functions would need another register.
- **Letting an author say "any free register".** An `asm fn` can, with `Gpr`. In a block it would
  help when a program is changed. It can be added without changing these rules.
- **Reads that drop bits without a word**, as the CPU does. `cmp32(rdi, 16)` would then compare
  the low half of a length, which is a well-known kind of bug in C.
- **The instructions in `std`, or a second path to them through `std`.** `std` depends on
  `foundation`, and code there could then not use them. Two paths to one item would be two ways to
  write it.
- **`addr!(p)`, a form for the address of a place as a number.** Earlier versions had it. It is
  `p.ptr().addr()`, so it was a second way to write one thing.
- **`aligned!(xs, 32)`, a form that `_` sees through.** It saves the line that opens `aligned`, and
  is one more thing built in. The owner prefers an ordinary function of the library.
- **`aligned(xs, 32)` as a logic fn.** Its parameter would be the value of `xs`, which has no
  address. So `aligned` takes the pointer.
- **Stores with `=`, `y = rax.get();`**, as earlier versions had. The compiler would choose an
  instruction, may need a register for it, and has to spare the flags. The owner asked for asm code
  in which nothing runs that is not written as asm.

## Prior art

- **[Rust inline assembly](https://doc.rust-lang.org/reference/inline-assembly.html)** and
  [GCC's](https://gcc.gnu.org/onlinedocs/gcc/Extended-Asm.html): a block of text with lists of
  inputs, outputs and clobbers that the compiler believes. We take the placement of a block in a
  function, and derive the lists from contracts.
- **[Jasmin](https://github.com/jasmin-lang/jasmin)**: one variable is one register, loops and
  functions are structured, and compilation keeps the instructions. It is a separate language,
  with proofs in EasyCrypt.
- **[Typed assembly language](https://www.cs.cornell.edu/talc/papers.html)**: a label states what
  registers hold where it is entered, and each jump is checked against that. This is the source of
  `asm.label.facts`, with contracts for its types.
- **[Vale](https://www.microsoft.com/en-us/research/publication/vale-verifying-high-performance-cryptographic-assembly-code/)**:
  verified assembly with contracts on instructions, written in Dafny and F\*. It shows that ordinary
  proof search handles such code, and what its size costs.
- **[Arm's machine-readable architecture](https://alastairreid.github.io/ARM-v8a-xml-release)**
  and [Sail](https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf): formal instruction
  semantics to generate contracts from.

## Unresolved questions

None is open. The owner's answers, and the defaults that hold unless the owner objects, are on
[asm-code](../../issues/asm-code.md).

Implementation, each step a PR of its own after acceptance:

1. The Lean model: register places, operands, expansion, and labels. 2. One prebuilt `foundation`
and `std` for each target, and `foundation::arch` with its register types. 3. Parser, resolution and
types, with their reference models. 4. Core and elaboration, and the proof search work named above.
The search work helps ordinary code too and can come first. 5. The LLVM backend. A block whose
registers are all named is one opaque inline assembly statement, with the lists taken from the
checked code, so no assembler of our own is needed. Plain operands do for most blocks. A block that
names the frame pointer, as 15% of the scanned x86-64 functions do, or nearly every register, has to
bring its own frame: LLVM addresses its operands through the frame pointer even after the block has
changed it, without a warning, and the program crashes. We saw that with clang 18. A version that
saves the frame pointer, copies its inputs to a small frame of its own and addresses it from the
stack pointer passed 28 combinations of frames and registers at three settings. That frame lies
below the 128 bytes that the platform lets a function use without moving the stack pointer. Labels
and tables need a new name in each copy, the lists have to be compared with what LLVM accepted, and
the assembled bytes with the source: LLVM cut an address constant that was too large without a word,
and swaps the operands of instructions such as `vaddps` for a shorter encoding, which changes which
NaN comes out. Writing `{vex3}` before them stops that. All three backends give an empty slice the
address 0 today, and the slots of locals too small an alignment, which `trusted.addresses` rules
out. Then the C backend in the same way. The development backend has no assembler and may use LLVM
for functions with asm code. A function whose asm code has a call is built without the red zone, and
so is every function that it is inlined into: LLVM's inliner forgets the attribute. With a red zone
clang kept a local below the stack pointer, and the call overwrote it. The function also has to keep
the stack pointer aligned at the call, which clang did not do in one without calls of its own. 6.
Instructions in order of use. On x86-64 the first 300 mnemonics cover 71% of the scanned functions,
on aarch64 the first 200 cover 83%.

Verification: the cases above once they parse, the Lean and Rust checkers compared on random asm
code, every instruction's contract run against hardware, the shipped routines above compiled and
compared with their shipped instructions, and `xtask bench` for blocks of 25 to 400
instructions.

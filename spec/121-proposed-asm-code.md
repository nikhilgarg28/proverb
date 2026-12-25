# 121. Proposed: asm code (RFC 0121)

**Every rule in this chapter is from [RFC 0121](../design/rfcs/0121-asm-code.md), which the owner
accepted on 2026-12-25. None is implemented yet.** It uses the bytes of a value from chapter 111
(RFC 0111, not accepted yet), the labels of chapter 97 (RFC 0097, not accepted yet) and the memory
rights of [chapter 82](82-proposed-machine-model.md). The revisions at the end say what changes in
other chapters when this is built. What may be added later is on [asm-code](../issues/asm-code.md).

*Asm code* is the inside of an `asm` block and the body of an `asm fn`. An
*instruction* is an `asm fn` that `foundation::arch` declares for one machine
instruction.

## Syntax

r[syntax.asm]
`asm` is a keyword. After it stand the name of an architecture (`asm.arch`) and a block or `fn`:

```
asm-block   = `asm` name inputs? `{` asm-item* expr? `}`
inputs      = `[` (name `=` expr),* `]`
asm-item    = attr* lifetime `:` needs? | statement
asm-call    = `inline`? call
label-table = `let` name `=` `[` lifetime,* `]` `;`
function    = (`trusted` string)? (`logic` | `extern` | `asm` name)? `fn` ..
```

The body of an `asm fn` has the same items. A lifetime alone is also an expression in the arguments
of an `asm-call`, for a parameter of type `Label` (`asm.jump`). An `asm` block is an expression
wherever an `if` is one, and needs no `;` as a statement. It runs, so it is an error in logical
code. An `asm fn` is declared where a function is, but not in a trait or an `impl`.

## What asm code contains

r[asm.code]
*Asm code* is what stands between the braces of an `asm` block, and the body of an `asm fn`. The
parts of it that run are these and no others:

- a call of an `asm fn`, `f(..)` or `inline f(..)`, as a statement or as `let () # (h) = f(..);`,
  which names what it proves (`fn.contract.explicit`). A jump is such a call (`asm.jump`);
- in an `asm fn`, `return;` (`asm.fn.call`, `asm.fn.expand`);
- in an `asm` block, its value (`asm.block`).

A declaration of stack data (`asm.stack`), and `let a = &p;` and `let a = &mut p;` for a register
`p`, which name it (`values.alias`), emit nothing. Nor does a label (`asm.label`). A table of labels
(`asm.label.table`) puts nothing among the instructions.

So every instruction that asm code runs is one that the program writes, jumps included. The compiler
adds only the frame and the `ret` of a copy (`asm.fn.call`), and the padding that `#[align(N)]` asks
for. The inputs of a block, in brackets before it, are ordinary code that runs first (`asm.input`).
In asm code any other code that would run is an error that names the construct: an operator, a store
with `=`, a call of another function, an `if` but for the one below, an `else`, a `match`, a `loop`,
a `while`, a `for`, a `break`, a `continue`, a block in braces, a `using`, a `?`, a closure, an
`asm` block in asm code. So asm code drops and allocates nothing, and calls no ordinary function.

An `if` whose test is made of `cfg!`s alone is selected by `cfg.helpers`. In asm code the statements
of the branch that it selects then stand in its place, or nothing does, and no path goes round them,
so nothing after a selected `return;` or `jmp` is reached without a label. What they declare is in
scope in the braces only. The `if` emits nothing itself. It has no label in its braces. A label may
have a `#[cfg]` instead.

No optimization hint (the hints RFC, PR 366) may stand in asm code, since a hint is a preference and
here every instruction and its place is fixed.

r[asm.proof]
Logical code may stand in asm code wherever it may stand in a function's body:
logical `let`s and kept bindings, proofs and proof steps such as `prove`, and calls of
logic fns and of erased functions (`fn.erase`). It emits nothing. A register named in
logical code is the union that it is there (`logic.capture`), as a place's name is its
value.

## The architecture

r[asm.arch]
`foundation`, the crate below `std` (RFC 0082), has all that asm code is made of, so `std` uses asm
code as any package does. `foundation::arch` has one module for each architecture that asm code can
be written for: `x86_64`, and `aarch64` for little-endian targets. It declares the registers and
their types, the instructions, and the logic fns that their contracts use. Its general registers are
8 bytes wide, as `usize` is. The module exists only in a build for that architecture whose `usize`
has 8 bytes.

The name after `asm` is that of one of these modules, and says which architecture the code is for.
It selects nothing. In a build for another architecture the code is an error, reported at the name,
and nothing in it is checked further. `cfg` leaves such code out as it does any other:
`#[cfg(target_arch = "x86_64")]` on an `asm fn`, a module or a block, or an `if` whose test is
`cfg!(..)`, which leaves out the branch that is not selected (`cfg.helpers`). Code after such an
`if` is not left out, so the versions for several architectures stand in its branches. A build for
one of these architectures whose `usize` has 4 bytes has no such module, and the error says that.

```
if cfg!(target_arch = "x86_64") {
    asm x86_64 [rax = x] { add(&mut rax, 1); rax.get() }
} else if cfg!(target_arch = "aarch64") {
    asm aarch64 [x0 = x] { add(&mut x0, x0, 1); x0.get() }
} else {
    next_plain(x)
}
```

The items of such a module are imported as any others, by a `use` or with a path, and so are the
register types: `use foundation::arch::x86_64::{Gpr, add, mov};`. A file with code for several
architectures has a `use` for each, under its `#[cfg]`. What does not depend on the architecture,
`Mem`, `Address`, `Label`, `Operand` with the logic fns over it, and `num`, is declared in
`foundation::arch`, and each of the modules re-exports it. Only the registers, and `Set` and
`Unset`, need no import in asm code (`asm.reg`). The error for a name that is not in scope there
says which module has it.

```
fn f(x: u64) -> u64 {
    asm x86_64 [rax = x] { add(&mut rax, 1); rax.get() }  // reject: `add` is not in scope
}
```

The other examples of this chapter leave out their `use`.

r[asm.arch.has]
`Has(F)`, in each architecture's module, is the proposition that the CPU which runs the program has
the feature `F` and that the operating system supports it. It is the same during the whole run. An
instruction that not every CPU of its architecture has lists `@Has(F)` in its `needs`. So does one
that names a register which not every CPU has, such as `xmm16` or `k1`. There are two ways to prove
it:

- the functions `has_f()` of the module test it at run time, such as `fn has_avx2() -> (r: bool)
  gives(@(r ==> Has(Avx2)))`. The first call of any of them in a run asks the CPU and the operating
  system about every feature and keeps the answers. Each call after it reads the kept answer.
  Threads that ask at the same time find the same answers;
- where `cfg(target_feature = "f")` holds, `Has(F)` is a known fact everywhere
  (`logic.hole.fact`), and `has_f()` is `true` without a test.

With `Has(F)`, `Has(G)` is known too for each feature `G` that `F` includes. A `has_f()` is an
ordinary function that runs, so asm code cannot call it: the test stands before the asm code, or a
caller makes it and passes the proof on, as for any other `needs`. The compiler tests nothing by
itself, and picks no version.

```
fn sum(xs: &[u32]) -> (r: u32) {
    if cfg!(target_arch = "x86_64") && foundation::arch::x86_64::has_avx2() {
        sum_avx2(&xs)                           // `sum_avx2` needs(@Has(Avx2)) for its asm code
    } else {
        sum_plain(&xs)
    }
}
```

## Registers

r[asm.reg]
Each architecture's module declares its registers as ordinary types:

```
#[derive(Copy)] pub union Gpr<R: General> { Unset, Set(u64) }       // rax to r15, x0 to x30
#[derive(Copy)] pub union Vector<R: Wide> { Unset, Set([u8; 64]) }  // [u8; 16] on aarch64
#[derive(Copy)] pub union Mask<R: Opmask> { Unset, Set(u64) }       // k0 to k7 of AVX-512
#[derive(Copy)] pub union Flag<R: Status> { Unset, Set(bool) }
pub struct Flags { pub carry: Carry, pub zero: Zero, .. }

pub type Rax = Gpr<names::Rax>;                                     // and so on for each
pub type Carry = Flag<names::Carry>;
```

The members of `names` are empty structs, one for each register, so each register has a type of its
own. `General`, `Wide`, `Opmask` and `Status` are the traits of those structs. The four unions and
`Flags` are the *register types*. `foundation::arch` declares them and their methods, the reads
(`asm.reg.read`), as any package declares a type. The language adds only what this section says.

`Set(x)` says that the register holds the bits `x`, and `Unset` that the program may not count on
what it holds. Neither exists at run time (`types.union`). In asm code and in the signature of an
`asm fn`, `Set` and `Unset` alone, in an expression or a pattern, are always the variants of a
register or of a `Mem` (`asm.operand.memory`).

In an `asm` block each register is a place with its own name: `rax` of type `Rax`, `xmm0`, `x0`, and
the flags as fields of one place, `flags.carry`. The ordinary rules for local variables hold for
them. When a block starts, one that is an input has that value (`asm.input`), and nothing is known
of any other. When it ends they are gone. A register has one name, whatever part of it an
instruction uses: `eax` and `al` are parts of `rax`, and `ymm0` is `xmm0`.

In an `asm fn` a register is named only as the signature names it. The name of a register that the
signature lacks is an error that says so.

In asm code the name of a register stands for nothing else, except after a dot. Where a variable, a
parameter or an item in scope has the name too, a use of it is an error that asks to rename the
other. Asm code declares such a name only for a parameter or an alias that is this register.

A register that asm code may not use has no name: the stack pointer, the program counter, segment
and control registers, and any register that the platform reserves, such as `x18` on aarch64.

r[asm.reg.only]
The compiler has to know at each point which register is meant. So a place of a register type that
exists at run time is a register of an `asm` block, a part of `flags`, a parameter of an `asm fn`,
or an alias of one of these. Nothing else that exists at run time has a type that holds a register
type outside a logical part of it, and no type argument of a function that runs holds one so,
written or inferred, with associated types put in. In logical code a register type is a type like
any other.

```
let saved = rax;              // reject: this would need an instruction that nobody wrote
let mut saved: u64;
mov_mem(&mut saved, rax);     // accept: a store to the stack
```

r[asm.reg.read]
These read a register `r` and emit nothing:

| Read | Is |
|---|---|
| `r.get()` | all that `r` holds: a `u64`, a `bool` for a flag, all bytes for a vector register |
| `r.read<T>()` | the `T` in its lowest bytes, lowest first |
| `r.u32()`, `r.i64()`, `r.f64()`, .. | `r.read<T>()` for the primitive type `T` of that name |
| `r.ptr(p)` | the pointer `p`, a logical value of type `Snap<Ptr<T>>` or `Snap<Option<Ptr<T>>>` |

`T` is an integer, `bool` or `char` for a general or a mask register, and a float, or an array of
integers or floats, for a vector register, of at most the register's size. A read that runs needs
`r` to be `Set`. One as a `bool` needs `r.u8() <= 1`, and one as a `char` that `r.u32()` is one.
`r.ptr(p)` is for a general register and needs `r === Set(p.addr())`, so it gives back a pointer
that the program can already name. Nothing else makes a pointer of a number.

The value is what `transmute` gives for the bytes (`transmute.value`). With `x` the number that `r`
holds, `r.u64()` and `r.usize()` evaluate to `x`, and another unsigned read of `b` bits to
`x % 2^b`. A read as a `T` of bytes that are those of a `T` evaluates to that `T`.

For a `Mem<T>` `m`, `m.get()` in logical code is the `T` that it holds.

The reads stand

- as an input of an instruction (`asm.operand`), except `ptr`;
- where a value leaves asm code (`asm.block`);
- in logical code, except `ptr`. There a read of an `Unset` register, and one as a `bool` or a
  `char` that is none, is a value that nothing is known of.

```
mov32(&mut rax, 7);           // the upper half is 0 now: rax === Set(7)
add(&mut rcx, rax);           // accept: reads all 8 bytes
mov32(&mut rdx, rcx);         // reject: nothing proves that this number fits in a u32
mov32(&mut rdx, rcx.u32());   // accept: its low half
add(&mut rcx, r9);            // reject: nothing proves that r9 is `Set`
```

r[asm.reg.facts]
What a register holds is a value of an ordinary type, so facts about it follow the ordinary rules. A
write is a new version of the place (`logic.version`), and a fact about `rax` outlives a write to
`rcx`. Where paths meet, at a label, `asm.label.facts` says what is known. So what one path proves
about a register that it writes ends there, that the register is `Set` included, unless the label
asks for it:

```
    jne('one);
    mov(&mut rax, 1);
'one: needs(@(matches!(rax, Set(_))))           // each way here proves it
    rax.get()                                   // reject without the `needs`
```

`r === Set(e)`, for a register or a `Mem` `r` that holds a number and any number `e`, says that `r`
is `Set` and that `r.get()` is `e`. It takes no proof that `e` is in range. As a fact it is a known
value (`logic.hole.goal`), with which `r.get()` evaluates to `e`, and a hole proves it as a goal by
proving `matches!(r, Set(_))` and `r.get() === e`.

`linear` has these facts about reads:

- `r.get()`, and `e` in a fact `r === Set(e)`, is in the range of the type that `Set` holds there;
- `num(b) <= 1`, for each `num(b)` in a fact or a goal.

Asm code often has one value that stands for the bytes of another: in a read of a register, a memory
operand for a place of another type, or a `transmute` in an input. Then, where the bytes are those
of a value of both types, these are known:

- between unsigned integers of one width, such as `usize` and `u64`, the number is the same;
- between a signed `s` and an unsigned `x` of `b` bits, `s` is in the range of its type and
  `x === s + h * 2^b` for some `h` that is 0 or 1. `r.i32()` stands for the bytes of `r.u32()`, and
  so for the other signed reads;
- a `bool` that stands for a byte `x` is `decide!(x === 1)`, and a byte that stands for a `bool` `v`
  is `num(v)`: 1 for `true` and 0 for `false`;
- between a `char` and a `u32`, the number is the character's code.

## Moves

r[asm.input]
The *inputs* of an `asm` block stand in brackets before its `{`. Each names a register of the
architecture and gives it a value:

```
asm x86_64 [rax = a / 2 + b / 2, rsi = xs.ptr(), rcx = xs.len() as u64] {
    ..
}
```

The values are ordinary code of the surrounding function. They run in the order written, before the
block starts, each as `let v = e;` does for a name `v` that nothing else has. What that makes known
of `v` is known in the block and after it. In `e` no register has a name, so `rax` is a variable
there, if anything.

- For a general register `r`, `e` is a `u64`, and the block starts with `r === Set(v)`. Or `e` has a
  pointer type (`asm.mem.address`), and it starts with `r === Set(v.addr())`. A type that nothing
  fixes is `u64`.
- For a vector register `r`, `e` is an `f32` or an `f64`. Then `r` is `Set`, `r.read<T>()` is `v`,
  and nothing is known of the bytes above it. `xmm16` to `xmm31` need `Has(Avx512f)`.

Any other type is an error that names a conversion or an instruction, and so are a flag, a mask
register, and a register named twice. An `asm fn` has no inputs: its registers come from its caller.

The compiler puts the inputs in place before the block's first instruction and chooses how
(`asm.exact`): often a value is there already.

In asm code instructions move values: `mov(&mut rax, x);` loads a frame place, `mov_mem(&mut x,
rax);` stores to one, and `mov(&mut rax, rcx);` copies a register. `x = rax.get();` and `rax = rcx;`
are errors that name them. A *frame place* is a local variable or a by-value parameter of the
function that contains the block, stack data (`asm.stack`), or a field, or an element at a constant
index, of one of these. An `asm fn` has only its own stack data. A value that is larger than a
register, and one behind a reference or an index that is not constant, goes in and out through a
memory operand of an instruction.

```
asm x86_64 [rax = a, rdx = b] {
    add(&mut rax, c);           // from here on, each line is one instruction
    adc(&mut rdx, d);
    mov(&mut rcx, e);           // a value that is needed later: a load
    (rax.get(), rdx.get())      // the value
}
```

r[asm.stack]
`let mut s: T;` in asm code, where `T` is plain, has bytes and is not a borrow, declares stack data:
room in the frame of the function that contains the asm code, or of a copy of an `asm fn`
(`asm.fn.call`), aligned for `T`. It emits nothing and gives no value, so one after `=` is an error.
An instruction writes it, such as `mov_mem(&mut s, rax)`.

Stack data is read only where it has been written, as any local. The fields of a struct, and the
elements of an array at constant indices, count one by one, and a range with constant ends counts as
its elements. An element at another index, a part of one, and a range with other ends may be written
at any time. That does not count as writing the array. What counted as written still does, but
nothing is known of its values any more, unless the whole array counts as written: then it is a
value like any other, and may be read at any index.

## Blocks

r[asm.block]
The value of an `asm` block is what follows its last statement: nothing, a read of a general
register, one of at most 16 bytes of a vector register, stack data, a logical value or a proof, or a
tuple of these.

Asm code uses the surrounding function's locals and parameters under the
ordinary rules for borrowing and assignment: plain frame places as operands,
and any place, plain or not, lent as the right to memory (`asm.mem.right`).

Control leaves a block only at its end, with its value. A `return`, a `?` and a jump out of it are
errors. A block whose end no path reaches has no value there and the type `!`.

To the code around it, a block changes the registers and flags that it or the functions it calls
take by `&mut`, that an address in them writes back, or that are its inputs, the places it lends by
`&mut`, what its logical code assigns, takes by `&mut` or moves out, and nothing else.

r[asm.block.facts]
What is known at a block's end about its value, and about things that the block does not change, is
known outside, as for any block. Where such a fact names a register or a flag, it stands for what
that held. A fact that names a variable or memory that the block changed ends with the block. A
block passes such a fact on as a proof in its value, whose type may name variables that the block
has set by its end:

```
let mut low: u64;
let mut high: u64;
let h: @(low + high * 18446744073709551616 === a * b) = asm x86_64 {
    ..
    mov_mem(&mut low, rax);
    mov_mem(&mut high, rdx);
    _
};
```

## `asm fn`

r[asm.fn]
An `asm fn` is called only from asm code. It is not a value, and has no address. Its
parameters are

| Parameter | Is |
|---|---|
| `&mut R`, `&R` for a register type `R` | registers |
| `&mut Mem<T>`, `&Mem<T>` | a place in memory (`asm.operand.memory`) |
| `&U`, `&mut U` for another type `U` | the right to memory, as in `asm.mem.right`, which has no form at run time |
| a logical type | a logical value |

and, for an instruction only,

| Parameter | Is |
|---|---|
| `R` for a register type `R` | registers that it reads before it writes |
| `T` for a type that a register can be read as | an input (`asm.operand`) |
| `Address` | an address (`asm.mem.address`) |
| `Label` | where it jumps to (`asm.jump`) |

It may have type, const and logical parameters. `Gpr<D>` with a type parameter `D: General` is any
general register, chosen by each call. In the type of a parameter the name of a register union
alone, as in `&mut Gpr`, stands for this, with a type parameter of its own. An `asm fn` has no
result, unless it is a jump (`asm.jump`).

A register or a `Mem` that a signature takes by `&` or by value, in parentheses or in `needs`, is
`Set`: the call proves it and the body knows it. One taken by `&mut` may be `Unset`, so a function
that reads it first asks for `matches!(d, Set(_))`.

The body is asm code. It is checked once, against the signature. A module's spec may leave it out,
as that of any function (`mod.spec.items`). In the body, two registers taken by parameters are
different if one of the two is taken by `&mut`, and otherwise may be the same.

```
asm x86_64 fn mul_add(acc: &mut Gpr, hi: &mut Gpr, t: &mut Gpr, b: &Gpr)
    needs(a: &Rdx, f: &mut Flags, @Has(Bmi2), @(matches!(acc, Set(_))))
    gives(@(matches!(final!(acc), Set(_))), @(matches!(final!(hi), Set(_))))
{
    mulx(&mut hi, &mut t, b);
    add(&mut acc, t);
}
```

`t` is a scratch register: `gives` says nothing of it, so the caller cannot read it. The same holds
for the flags.

r[asm.fn.needs]
An entry of a register type, or of `&` or `&mut` of one, in the `needs` of an `asm fn` is a register
that the call does not write out. It is found by its type, as every entry is (`fn.contract.find`),
among

- the aliases of registers in scope, where the last one that names the register is used;
- the registers of an `asm` block, or the parameters of an `asm fn`;
- for a flag, the fields of a `Flags` among these.

Register types need not be `Fungible` for this: there is one register of each, so a call cannot find
a wrong one. If there is none, the error says which register the signature lacks. The register must
be free for the entry's mode, as if it were passed in parentheses. A list after `#` passes over
these entries.

```
let a = &mut rax;
mul(rcx);                   // accept: reads and changes `a`, and changes rdx and the flags
let d = &rdx;
mul(rcx);                   // reject: `mul` changes rdx, which `d` holds by `&`
```

r[asm.fn.call]
In asm code a call `f(..)` of an `asm fn` that has a body is one call instruction, `call` or `bl`.
It goes to a copy of the body. The caller knows of it what the signature says, and the same of
`inline f(..)` (`asm.fn.expand`), so no proof depends on which of the two a call is, but for `x30`
below. An `asm fn` may reach itself by such calls.

The compiler makes one copy for each choice of type and const arguments, of registers, and of the
addresses of `Mem` arguments, as it makes one of a generic function for each choice of types. The
copy uses the registers that the call names. The call moves nothing and saves nothing.

The stack data of a copy lies in a frame of its own. The compiler makes room for it before the first
instruction, and touches each page of it in order, so that a stack that is full stops the program as
it does elsewhere. The copy returns by giving the room back, and `ret`. None of this changes a flag
or a register that asm code can name. The stack pointer is aligned at each call for what the copies
behind it need.

A `return;` in the body does this in its place, and so does the body's end where a path reaches it.

A frame place of the caller lies elsewhere for the copy. So a `Mem` argument whose address has one
as its base, or is one, is an error that names both ways out: `inline`, or its address in a
register.

On aarch64 the instruction writes the return address into `x30`. So a call there takes `x30` as if
the function called listed an entry `&mut X30` in its `needs`: an `asm fn` that makes such a call
lists it too, and after the call nothing is known of `x30`. If the function called does list
`&mut X30`, it is the same entry, and its copy keeps the return address in its frame. The call is
an error where a condition of its signature is about that entry, or the entry is `&X30`. The
compiler places copies so that the linker needs no code of its own between a call and a copy, which
could change `x16` and `x17`.

```
asm x86_64 [rdi = s.ptr()] {
    fill(rdi.mem(&mut s), &rcx);       // accept: a call
    fill(&mut s, &rcx);                // reject: `s` is in the frame of this function
    inline fill(&mut s, &rcx);         // accept: the body stands here
}
```

r[asm.fn.expand]
`inline f(..)`, for an `asm fn` `f` that has a body, stands for the body: its instructions are
placed where the call is, with the call's registers and places in place of the parameters. There is
no call instruction and no frame, and the stack data of `f` is in the frame around the call. A
`return;` in the body is one jump instruction, `jmp` or `b`, to the end of the expansion. `inline`
is about this one call. The calls in the body of `f` are what they are there.

`inline` is a word of asm code only, and stands only before a call. Something else that is called
`inline` cannot be named in asm code, and the error asks to rename it. An instruction is
itself in any case, so `inline` before one is an error. An `asm fn` takes no hint on inlining, since
each call says it.

An `asm fn` whose body has an `inline` call of itself is an error. One that would expand to itself
through others has no code, so a program that calls it is refused when its code is made.

A call that satisfies the signature fails when the copy or the expansion is made only where it could
not be known at the declaration: a place or a static too far off, or a jump too long, for the
instruction (`asm.exact`), an address with a const parameter in it (`asm.mem.address`), and a `Mem`
parameter that the body hands to a call, where it is a frame place or its address starts at one. The
error names the call and the instruction.

## Operands

r[asm.operand]
An input of type `T` of an instruction is written as one of

- a read of a register, such as `rcx.u32()`;
- a register alone, by any of its names. For a vector register, and where `T` is an integer as large
  as the register, it stands for `.read<T>()`. For a smaller unsigned `T` it does too, and takes a
  proof that the register's number is less than 2 to the power of the bits of `T`. For any other `T`
  it is an error;
- a frame place that has a value, or a `Mem` parameter that is `Set`: `y`, `s[0]`. The instruction
  reads it in memory;
- a memory operand, `a.mem(&p)` (`asm.mem.right`);
- a constant expression of type `T`. For an unsigned `T` of `b` bits, `-n` with
  a literal `n` from 1 to `2^b` is one too, and is the number `2^b - n`.

A place in memory has the size of `T`, and its bytes are read as a `T` under the conditions of
`asm.mem.right`. In the contract the parameter is the value read. An input emits nothing by itself.

r[asm.operand.memory]
An instruction that writes to memory takes the place as a `&mut Mem<T>`. `Mem` is a union as the
registers are:

```
#[derive(Copy)] pub union Mem<T: Copy> { Unset, Set(T) }
```

The argument is `a.mem(&mut p)`, a frame place `&mut s[0]`, or a parameter of this type. It is
`Set(v)` where the place has a value that may be read as a `T` (`asm.mem.right`), with `v` that
`T`. Otherwise nothing is known of it. These may be lent without a value:

- a frame place, and an element or a range of stack data;
- the whole cell of a `Grant` at fraction 1 whose slot is `Uninit`, as `a.mem(&mut g)`.

After the call the program has to prove `matches!(final!(d), Set(_))`. Then the place has the value
whose bytes are those that `final!(d)` holds, under the condition of `asm.mem.right` for a write,
and a slot is `Init` of it. Without that proof a frame place has no value, a slot that was `Uninit`
stays so, and for any other place it is an error. A parameter that is passed on is `final!(d)` of
the inner call then, whatever is known of it.

A `&mut Mem<u64>` for a place of a pointer type names the pointer that the place holds after the
call, as a read of a register does: `a.mem(&mut p).ptr(snap!(q))`, where `final!(d) ===
Set(q.addr())` is what has to be proved. A frame place of such a type is written at its address in a
register, or gets a block's value.

A `&Mem<T>` is a place that is only read, for an `asm fn` with a body or an instruction that reads
more than a register holds, and for `jmp_mem` (`asm.label.table`). Its argument is `a.mem(&p)`,
`&s[0]`, or a parameter `m` that is a `Mem`, as `&m`.

An instruction with a form for a register and one for memory is two functions, `add` and `add_mem`.

r[asm.operand.form]
`operand!(s)`, for a register, an input or a `Mem` `s`, in asm code and in the signature of an `asm
fn`, says how it stands in the instruction. It is a logical value of the enum
`foundation::arch::Operand`:

| Value | For |
|---|---|
| `Register(n)` | the register of number `n` in its class |
| `Memory(a)` | a place in memory at the address `a` |
| `Constant(c)` | a constant whose value is `c` |

Where an instruction cannot encode every operand that its types allow, or faults on some, its
`needs` says so, with a logic fn of `foundation::arch` over these values:

- `imm32(operand!(s))`: a constant `s` is a 32-bit number after sign extension to 64 bits. Only
  instructions on 8 bytes ask for it;
- `no_constant(operand!(s))` and `no_memory(operand!(s))`;
- `low16(operand!(d))`: a register `d` is one of the first 16, as the older vector encodings need;
- `mem_aligned(operand!(s), 16)`: in memory, the address of `s` is a multiple of 16;
- `consecutive(operand!(a), operand!(b))`: `b` is the register after `a`;
- `adjacent(operand!(a), operand!(b), 4)`: both are in memory, and `b` is 4 bytes after `a`. An
  instruction that loads or stores two neighbours, such as `ldp`, takes them as two operands, and
  its text has the address of the first.

They are proved as any proposition, mostly by evaluating them. `operand!(s)` goes with the name `s`,
as an address does (`asm.mem.address`), and is no function of the value: two operands with one value
have forms of their own. For a parameter that is a `Mem` it is `Memory(a)` for some `a`.

```
add(&mut rax, 0x1_0000_0000);       // reject: `imm32` is false
```

r[asm.operand.order]
An instruction computes its addresses and reads its inputs before it writes. A read of a `Copy`
value ends with its expression (`values.exclusive.extent`), so an input, an address and a register
taken by value may name a register that the instruction writes: `add(&mut rax, rax)` and
`mov(&mut rdi, rdi.at(8).mem(&n))` are accepted. The base of an address that is written back
(`asm.mem.address`) is held by `&mut` for the whole instruction, so nothing else in it names it.

An `asm fn` with a body takes registers by `&` and `&mut` only, since its body may read them at any
point. Passing it one register both ways is an ordinary borrow error. The registers in the address
of a `Mem` argument are held by `&` for such a call.

The registers and places taken by `&mut` in one call, implied ones included, are
different (`values.exclusive`).

## Memory

r[asm.mem.address]
A place in memory has an address, which is fixed for as long as the variable or the loan lasts.
`p.ptr()`, for a place `p` with an address that is a slice or an array or has bytes, is a `Ptr` to
it, of the element type for a slice or an array, with no permission. Its address is
`p.ptr().addr()`. It goes with a name and is no function of the value there, so `a === b` says
nothing about `a.ptr()` and `b.ptr()`. It does not use `p`, which may be lent, moved out, or without
a value. A method `ptr` of its type comes first, as one named `addr` does below.

The *pointer types* are `Ptr<T>` and `Option<Ptr<T>>`. `q.addr()`, for a value `q` of one, is its
bits as a `u64`: the address, and 0 for `None`. Both `p.ptr()` and `q.addr()` stand in all logical
code. At run time they stand in the inputs of an `asm` block only (`asm.input`), outside closures.

`p` is one of these names, if it exists at run time, or a part of one:

- a local variable, a by-value parameter, stack data or a static;
- a parameter taken by `&` or `&mut` that is in memory, or an alias of a place in memory. One whose
  type is a tuple may be a tuple of places that lie apart (`values.place.tuple`), so it is no such
  name. Its components are, each for itself, and so on inwards.

A part is reached by fields, and by elements and ranges of arrays and slices. An index or a range
owes its bounds, as in `asm.mem.right`. Every other name is a value and has no address, so
`.ptr()` of it is an error: a result, a logical variable, a parameter of a logic fn, a register.

An alias of such a name or a part of one has the address of that place. So does a parameter that
such a place is lent for, if the signature has `.ptr()` of the parameter or of a part:
the call then passes a pointer to the place, never a copy. To alias or to lend a tuple is to do so
with each component. Any other alias or parameter has an address of its own, a new number for each
binding and each call, and may be a copy (`values.modes.meaning`). So it is for what an accessor
lends, a constant, a temporary, a tuple of places lent for a type parameter, what a pattern finds in
an enum, and what a closure captures.

In the signature of a function or of a closure type, results and proof parameters included, `p` is a
parameter taken by `&` or `&mut`, a static, or a part of one.

`p.ptr().addr()` evaluates to the address of its name plus the way to the part:

- `i * size_of<T>()` for the element `i`, or a range from `i`, of a slice or an array of `T`;
- the offset of a field of a struct or a tuple: what `offset_of!` evaluates to where that is defined
  (`layout.offset`), and otherwise a number that depends on nothing but the type and the field.

`linear` has these facts, and no others, about each address and offset that then stands anywhere in
the goal or a reached fact:

- for the address `x` of a name of `n` bytes, or of what is lent or aliased without a name, `0 < x`
  and `x + n + 4096 <= 2^64`. Where `linear` proves the goal `0 < n` there without any fact of this
  sentence, also `4096 <= x` and `x % a === 0`, with `a` the alignment of its type;
- for an offset `k` that is no numeral, of a field of `m` bytes in a type of `n` bytes, `k + m <= n`
  and `k % a === 0`, with `a` the alignment of the field's type.

In these facts a slice or an array of `T` has its length times `size_of<T>()` bytes and, where
`linear` proves that number above 0, the alignment of `T`. A `str` has its length in bytes. A
`Mem<T>` has the bytes of a `T` and no alignment: a function that needs one asks for
`mem_aligned(operand!(m), a)`. Whether `p` has bytes is counted in the same way, and takes a proof
where it depends on a parameter of the function.

The 4096 bytes at each end of memory let a pointer step past an end without wrapping round.

A logic fn takes a value, so it can ask for a pointer but not for the address of a parameter.
`foundation::mem` has one for alignment, which `std::mem` re-exports, and slices have a method that
tests it at run time, on every target:

```
logic fn aligned<T>(p: Ptr<T>, n: Nat) -> Prop { p.addr() % n === 0 }

fn is_aligned(&self, n: usize) -> (r: bool)
    needs(@(0 < n))
    gives(@(r ==> aligned(self.ptr(), n)), @(aligned(self.ptr(), n) ==> r))
```

`aligned` is opened as any logic fn is, by a written `unfold!` (`logic.unfold.open`).

```
fn fold(xs: &[u8]) -> u64
    needs(h: @aligned(xs.ptr(), 32), @(xs.len() === 32));       // the caller has an aligned buffer

if xs.len() == 32 && xs.is_aligned(32) { return fold(&xs); }    // or by `align` on a type
```

An *address* is written as

- a base: a general register, or the name of a static or of a frame place. On aarch64 a frame place
  is one only for an instruction that takes an `Address`;
- then at most one `.index(r, k)`, which adds `r * k` for a general register `r` and a constant `k`.
  On x86-64 a static takes none;
- then at most one `.at(n)`, which adds a constant `n`, which may be negative.

A register in an address has to be `Set` and stands for its number. The name of a place `p` stands
for `p.ptr().addr()`. The sum is computed modulo 2^64, and `.at(-n)` adds `2^64 - n`. On aarch64,
`.post(n)`, `.post(r)` and `.pre(n)` on a base also write the new address back into the base
register, which is then `Set` to it. The access is at the old address for `.post`, and at the new
one for `.pre`. Only an instruction may be given such an operand.

An address that the instruction cannot encode, such as a scale that the architecture lacks or a
constant out of its range, is an error where it is written. In a call of an `asm fn` with a body
on aarch64, where the ranges differ between instructions, an operand's address is a base alone.

An instruction that uses an address without a right to the memory there, such as `lea`, takes it as
a parameter of type `Address`, which is this sum in its contract. On aarch64 these are
`add_address`, one `add`, for a frame place, and `adrp` and then `add_lo12`, which give the two
halves, for a static. An address in a register is a
number like any other. It becomes a pointer again only by `r.ptr(p)` (`asm.reg.read`).

r[asm.mem.right]
`a.mem(&p)` and `a.mem(&mut p)` are the memory at the address `a`, which is the place `p`: behind a
borrow, in a frame place or in a static. The address alone gives no right to it. `&p` or `&mut p` is
an ordinary borrow for the call, and it is what allows the read or the write. The operand carries
that mode, so it takes no mark of its own. An index or a range in `p` is a logical expression, whose
bounds are proved as in logical code, and `p` contains no call but `g.get` below.

A memory operand for a `T` needs two proofs, which `_` finds or `#` gives:

- `a === p.ptr().addr()`;
- `p` has the size of `T`. For a range that is its length times the element's size, and the range
  then counts as an array.

A read takes the bytes of `p` as a `T`. A write leaves in `p` the value that has the bytes of the
`T`. A `q` of a pointer type is read as the `u64` `q.addr()`, and written as `asm.operand.memory`
says. Where the types are the same, or both are integers, there is nothing to prove. What is known
of the number then says `asm.reg.facts`. Otherwise each is under the condition of `transmute.value`,
and for a write the call's own `gives` may prove it. Every read needs `p` to have a value.
`a.mem(&p)` is an input or a `&Mem<T>`, and `a.mem(&mut p)` a `&mut Mem<T>` (`asm.operand.memory`).

A permission to memory stands for the place it leads to: for a `Grant<T, l, f>`, `a.mem(&g)` and
`a.mem(&mut g)` are the cell that `g.get` and `g.get_mut` lend, under what these need
(`heap.grant`), with `a === l.addr()`. The one call that `p` may contain is `g.get(q)` or
`g.get_mut(q)`, for a part of the cell: `a.mem(&g.get(q).next)`. There `q` is a logical value of
type `Ptr<T>`, so an `asm fn` can have it as a parameter of type `Snap<Ptr<T>>`. In asm code what it
lends has the address `q.loc().addr()`, also as an argument of an `asm fn`.

`l.addr()`, a logic fn of `foundation::mem`, is the address of the cell at a location `l`. It is a
function of `l`, so equal locations have equal addresses. `l.elem<T>(i).addr()` evaluates to
`l.addr() + i * size_of<T>()`, and `q.addr()` for a `Ptr` `q` is `q.loc().addr()`, which is above 0.
The facts of `asm.mem.address` hold for the cell of a `Grant` in scope, at the type of the `Grant`,
also where the location is written as the `q.loc()` of its `get`, and for no other location. An
operand with neither a borrow nor a permission does not exist.

```
mov(&mut rax, rdi.index(rcx, 8).mem(&xs[i]));   // mov rax, [rdi+rcx*8]
mov(&mut rax, rdi.mem());                       // reject: no right to that memory
```

## Jumps and labels

r[asm.jump]
Asm code runs in the order written, but for its jumps, calls and returns. A *jump* is an instruction
with a parameter of type `Label` or `&Mem<Label>` and a result that says whether it jumps:

```
#[instruction("jne {to}")]
trusted "Intel SDM, Jcc" asm x86_64 fn jne(to: Label) -> (taken: bool)
    needs(z: Zero, @(matches!(z, Set(_))))
    gives(@(taken === !z.get()));

#[instruction("loop {to}")]
trusted "Intel SDM, LOOP" asm x86_64 fn loop_(to: Label) -> (taken: bool)
    needs(c: &mut Rcx, @(matches!(c, Set(_))))
    gives(@(final!(c) === Set((c.get() + 18446744073709551615) % 18446744073709551616)),
          @(taken === (0 < final!(c).get())));
```

The argument is a label of the same block or body, `jne('next);`, or, for `br` and `jmp_mem`, an
element of a table (`asm.label.table`). The call is a statement, and its result is used in no other
way. On the way into the label its `gives` is known with `true` for `taken`, so the label's `needs`
may be proved with it, and at the next statement with `false`. What the next statement knows is
named as after any call, `let () # (h) = jne('next);`. What the instruction writes is written on
both ways.

A jump that always jumps, as `jmp` and `b` do, has the result `!`. No path goes on after it, and the
next statement is an error unless a label stands before it (`ops.reachable`).

So a jump is one instruction, the one that is written, also where it goes to the line that follows.
`Label` is the type of such a parameter and of a table's elements, and of nothing else that exists
at run time. Only an instruction has a parameter of it: an `asm fn` with a body does not jump into
the code that calls it.

```
    cmp(rdi, rsi);
    jae('done);
    prove!(rdi.get() < rsi.get());              // `jae` did not jump
```

r[asm.label]
A *label*, `'next:`, names the place where it stands. It may have a contract, `'next: needs(..)`, a
list of propositions that is a signature for `unfold!` (`logic.unfold.scope`). It emits nothing.
Control goes on into it from the line above, where that line can finish, and arrives by the jumps
that name it. Each of these is a *way in*.

The labels of a block, or of the body of an `asm fn`, are distinct. They are in scope in all of it,
before and after, and nowhere else: a block does not see the labels around it. A label that no path
from the start reaches is an error (`ops.reachable`), and so is one that nothing names. A jump that
`cfg` leaves out names nothing, so a label that only such a jump names has the same `#[cfg]`.

That a program ends is not proved, as it is not for a loop.

r[asm.label.facts]
Each way into a label proves the label's `needs`, for the registers, places and logical variables as
they are then, and with what the jump says where it jumps. It does so with `_`. A list after `#` at
a jump holds the entries of the instruction's own `needs`, and may go on with those of the label, as
in `jne('next) # (_, h)`. The line above a label and a jump through a table use `_` alone. The code
after the label is checked once, whatever the number of ways in.

The *branch point* of a label is the last point that every path from the start to the label passes
before it arrives, wherever that point stands in the text: the start of the block or body, after a
jump and before what it says of `taken`, on the line that follows a jump, with what it says there,
or after another statement or another label. For the top of a loop it is the end of the line above,
and for code that jumps skip it is the first of these jumps. The code after a label knows

- the label's `needs`;
- what is known at the branch point, except about what is changed on a path from there to the label.
  These are the paths that do not come back to the branch point. One may pass the label itself, as a
  round of a loop does;
- its kept bindings, below.

A path changes what a call on it takes by `&mut`, whatever is called, `needs` entries and `x30`
(`asm.fn.call`) included, a base register that an address writes back (`asm.mem.address`), what it
lends for writing, and what logical code on it assigns, takes by `&mut` or moves out. Fields, and
elements of an array at constant indices, count one by one. Any other change of an element or a
range changes the whole array or slice, but not its length or its address. A changed thing has a new
value at the label, of which nothing else is known. A fact about a value that a place held, such as
`a0` after `let a0 = snap!(acc);`, is not about the place, and stays.

The names in scope after a label, and in its `needs`, are those of the branch point that are
declared outside the asm code, or in it outside the braces of an `if`. Every alias and loan that was
made after it ends at the way in, and what is known of an alias is known of its register.

A kept binding, a proof or a permission, that a path from the branch point to the label assigns is
treated as at the top of a loop (`logic.kept.loop`, `logic.kept.deed`): each way in proves its
template for the things as they are then, and it is known so after the label. So what many labels
ask for can be said once:

```
    let mut i: Nat = 0;
    let mut at: @(rdi === Set(xs.ptr().addr() + 8 * i)) = _;
'next: needs(@(i < xs.len()), @(matches!(rax, Set(_))), @(matches!(rcx, Set(_))),
             @(rcx.get() + i === xs.len()))
    add(&mut rax, rdi.mem(&xs[i]));             // knows `at` and the `needs`
    lea(&mut rdi, rdi.at(8));
    dec(&mut rcx);
    i = i + 1;
    at = _;
    jne('next);                                 // proves `at` and the `needs` for the new `i`
```

A place that has a value at the branch point has one after the label, and each way in has to leave
it one. Any other has none after the label, unless every path from the branch point writes it and
leaves it one, as `asm.stack` counts (`values.open.join`). A permission that a path moves out and
does not assign again is gone after the label. If it is `!Discard`, a way in that still has it is an
error. One made after the branch point goes out of scope at the way in, which is an error if it is
`!Discard` (`perm.linear`). A place that the block opens for a dependent field
(`values.open.dependent`) has to be whole at each way in.

An error about something that is not known after a label names the jump or the line whose path
changes it.

r[asm.label.table]
`let ops = ['add, 'sub, 'stop];` in asm code declares a *table* of labels of the same block or body.
It emits nothing there. `ops` is a place in memory that the program cannot write, as a static is, of
the type `[Label; 3]`. A `Label` has 8 bytes, and is read as a `u64`, `l.addr()`: the address of the
first instruction after the label. A table may be named before the labels in it, and in no value,
input or call but these:

```
    lea(&mut r8, ops);                          // x86-64: the table's address
    jmp_mem(r8.index(rdi, 8).mem(&ops[k]));     // goes where the entry says

    adrp(&mut x9, ops);                         // aarch64
    add_lo12(&mut x9, ops);
    ldr(&mut x9, x9.index(x1, 8).mem(&ops[k]));
    br(x9, ops[k]);                             // asks for x9 === Set(ops[k].addr())
```

`k` is logical, and has to be less than the length of the table (`asm.mem.right`). An element of a
table is an operand of `ldr` and `jmp_mem`, or the logical second argument of `br`, and of nothing
else. Such a jump is a way into each label of the table. Into the one at place `j` it knows that `k
=== j`. It always jumps.

Where `cfg(target_feature = "ibt")` holds on x86-64, or `"bti"` on aarch64, such a jump has to
arrive at a landing instruction, `endbr64()` or `bti_j()`. The program writes it, as the first
statement that runs after each label in a table, and a table with a label that lacks it is an error
there. It changes nothing.

r[asm.label.align]
`#[align(N)]` before a label makes the address of the first instruction after it a multiple of `N`,
a power of two from 2 to 128. The compiler puts instructions without effect before it. They run
where control goes on into the label from the line above, and not on a jump there.

## What is guaranteed

r[asm.exact]
From the first instruction of a block to its last, the machine code has the instructions that the
block and its expansions name, with their operands and in their order, one call instruction for each
call that is not `inline` (`asm.fn.call`), one jump for each `return` of an expansion
(`asm.fn.expand`), and the padding of `asm.label.align`. The compiler adds no other, and replaces,
merges, reorders and drops none. The assembler may choose among the encodings of one instruction
that have the same operands in the same places. Where the machine has no encoding for what is
written, as for a frame place too far from the stack pointer or a jump too long, the program is
refused and the error names the instruction.

The same holds of a copy from its first instruction to its last, but for its `ret`s and the
instructions for its frame that `asm.fn.call` describes.

Before the first and after the last instruction of a block the compiler places what the
surrounding code needs: the block's inputs and its value, saved registers, the frame, and state that
an instruction set asks to be reset before other code runs, such as `vzeroupper`.

Whenever execution reaches a block, the block runs, once, and in the order the
program has among blocks, calls of foreign functions and aborts. This holds too
where its value is not used.

r[asm.instr]
An instruction is a trusted declaration of `foundation::arch` with an `#[instruction(..)]`
attribute, which gives its text for the assembler:

```
#[instruction("adc {d}, {s}")]
trusted "Intel SDM, ADC" asm x86_64 fn adc(d: &mut Gpr, s: u64)
    needs(c: &mut Carry, z: &mut Zero, g: &mut Sign, o: &mut Overflow,
          p: &mut Parity,
          @(matches!(d, Set(_))), @(matches!(c, Set(_))), @imm32(operand!(s)))
    gives(@(matches!(final!(d), Set(_))), @(matches!(final!(c), Set(_))), ..,
          @(final!(d).get() + num(final!(c).get()) * 18446744073709551616
            === d.get() + s + num(c.get())),
          @(final!(z).get() ==> final!(d).get() === 0),
          @(!final!(z).get() ==> 0 < final!(d).get()), ..);
```

(`num(b)`, of `foundation::arch`, is 1 for `true` and 0 for `false`.)

- The signature names every register, flag and place in memory that the instruction reads, and every
  one that it writes and another declared instruction reads. It names each flag singly.
- It asks that what the instruction reads is `Set`. Keeping some bytes of a register is no reading:
  `mov8` takes any register, and says that the bytes above are kept where it was `Set`.
- It says what is known afterwards. Of a flag that the manual calls undefined that is nothing. Of a
  flag, or where the result depends on one, it says what follows from `true` and what from `false`.
- It holds for every operand that the signature allows, one register as input and as destination
  included, on every CPU that has the features it needs, and rules out every fault.

One function is one operation of one width: `mov` reads and writes 8 bytes, `mov32` 4 and sets the
bytes above them to 0, `mov8` one, and `mov_mem` stores 8. A load, store or move of a vector
register has the type that it moves as a type parameter, which the call writes: `movdqu<[u32; 4]>`.
A function's name is the manual's mnemonic, with a suffix where one mnemonic is several functions,
and with `_` where the mnemonic is a Proverb word (`str_`). An idiom such as `zero` for `xor r, r`
is named for what it does. Of the names that a manual has for one jump, such as `je` and `jz`, each
is a function.

No instruction is declared that

- changes the stack pointer, or a mode that the program relies on, such as the direction flag or the
  rounding mode;
- reads something that other instructions change and no register stands for, such as the adjust
  flag;
- jumps other than as `asm.jump` says, calls, returns, or enters the operating system. A call of an
  ordinary function stands between two blocks;
- uses thread or segment registers, or needs a privilege;
- orders memory between threads, or stores outside that order, as non-temporal stores do.

`#[instruction(..)]` outside `foundation::arch` is an error.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.names`: `asm` joins the keywords, and `inline` in asm code. `syntax.lex.contextual`:
  `needs` is a word after a label in asm code too. `syntax.fn`: the productions of `syntax.asm`.
  `syntax.stmt`: `block-like` gains `asm-block`, and in asm code an `asm-item` may stand where a
  statement does.
- `cfg.helpers`, in all code: "An `if` expression in a body whose test is `cfg!(p)`, or a chain of
  `&&` that begins with it, is selected before names are looked up, as by `#[cfg]`. Where `p` is
  false, it is its `else`, as a block, or `()`. Where `p` is true and is the whole test, an `if`
  with an `else` is its first branch, as a block, and so is one that is itself the `else` of another
  such `if`. Any other one stays and is checked as any `if`. So code after an `if cfg!(p) { return
  a; }` is reached, and is checked in every build. In asm code `asm.code` says what such an `if` is
  instead. `!cfg!(p)` counts as `cfg!(not(p))`. `cfg!`s that directly follow the first in such a
  chain count as parts of `p`. Parentheses change nothing. An `if` with a named test, `if h:
  cfg!(p)`, is not selected, and in any other place that `cfg.placement` allows, as in the test of a
  `while`, `cfg!` is a Boolean. No warning says that a name is unused whose spelling occurs in a
  branch left out in this way." The sentences that `cfg!` removes no source, and that both branches
  of an `if` are checked, go. `cfg.selection`: such an `if` is one of the forms that are selected.
- `cfg.placement`, in all code: "`cfg!`, as the source has it before any `if` is selected, is an
  error in a declaration's own types, parameters, bounds, `needs` and `gives`, and in the conditions
  of a `prop`. In the contents of a body, outside the signature of a declaration nested there, and
  in the value of a `const` or a `static` it is a Boolean like another, but for `cfg.helpers`. A
  label in asm code (`asm.label`) may have a `#[cfg]`." `const.expr` gains `cfg!`, and still has no
  `if`: two constants, each with its `#[cfg]`, give one name two values. So the text of a signature
  says the same in every configuration, as far as the declarations that it names do.
- `syntax.lex.label` of chapter 97: in asm code a label also stands before any item, among the
  arguments of a call, and in a table. There it stands before no loop and no block.
- `syntax.attr`: `#[instruction(..)]`, and `#[align(N)]` before a label in asm code, join the
  table.
- `builtin.syntax` and `syntax.expr.builtin`: `operand!`, of one register or operand, joins the
  forms. It stands only in asm code and in the signature of an `asm fn`.
- `mod.names.lookup`: in asm code the names of the registers, and there and in the signature of an
  `asm fn` `Set` and `Unset`, mean what `asm.reg` says.
- `values.modes.call-site`: a memory operand takes no mark (`asm.mem.right`).
- `values.modes.meaning`: "Whether a pointer or a copy is passed is not observable, except where the
  signature has `.ptr()` of the parameter or of a part of it: a place with a name is then passed by
  a pointer (`asm.mem.address`)."
- `values.alias.exclusive`, `values.local` and `logic.capture`: `p.ptr()` does not use `p`, which
  may be lent, moved out or without a value.
- `values.local`, `values.open.borrowed` and `core.check.element`: a frame place without a value may
  be lent to a `&mut Mem<T>` (`asm.operand.memory`). `heap.grant`: so may the cell of an `Uninit`
  slot, which is then `Init`.
- `values.open.join`: the paths that meet at a label in asm code are its ways in. Stack data may be
  filled element by element (`asm.stack`).
- `ops.union` and `values.drop.union`: "A value of a union type that is `Copy` drops as nothing, so
  assigning to a place of such a type needs nothing known of it."
- `values.exclusive` and `values.exclusive.extent`: what a call of an `asm fn` holds, and for
  how long, is as `asm.operand.order` says.
- `fn.contract.only`, `fn.contract.entries`, `fn.contract.find`, `fn.contract.explicit` and
  `fn.contract.explicit.named`: the entries of `asm.fn.needs`, registers and flags, join the
  permissions in the `needs` of an `asm fn`. They are found by type too, in the places that
  `asm.fn.needs` lists, and a list after `#` leaves them out.
- `fn.pointer.from`: an `asm fn` has no address.
- `logic.hole.fact`: `Has(F)` is known where the build's target has `F`. `logic.hole.goal`: the
  table gains the goal `r === Set(e)` for a register or a `Mem` (`asm.reg.facts`).
  `logic.hole.linear.facts`: the facts of addresses and offsets (`asm.mem.address`), those of reads
  and of numbers that stand for others (`asm.reg.facts`), that the length of a slice is one number
  in every version of it (`types.slice`), and its limits rise from 64 to 96 facts and atoms.
  `logic.hole.linear.method`: from 256 to 4096 inequalities.
- `ops.no-reinterpret`: the reads of `asm.reg.read` and the loads and stores of `asm.mem.right`
  join what may.
- `types.ptr`, `mem.model`, and `bytes.class` of chapter 111, on pointers and integers: "In asm code
  `q.addr()` is the address in a pointer, as a number. A number becomes a pointer only there, and
  only the pointer that the program names and proves it to be (`asm.reg.read`)."
- `transmute.view` of chapter 111: its reason that no proof speaks of the address of a borrow
  goes.
- `mach.value`: "No proof sees the order or the offsets" gains "but that a field is aligned for its
  type and lies within the value (`asm.mem.address`)".
- `mem.no-local-ptr`: "`p.ptr()` is a pointer without a permission (`asm.mem.address`)."
- `mod.std.trusted` and `trust.base`: a function of `foundation` may be a trusted declaration as one
  of `std` may. The instructions of `foundation::arch`, its `has_f()` functions, `is_aligned` on a
  target without asm code, and the facts that `asm.mem.address` states about every address join what
  is trusted.
- `ops.reachable`: in asm code a statement that no path reaches, by jumps and from line to line, is
  an error, and a label is what makes one reached after a jump that always jumps.
- `fn.erase`: the body of an erased function has no `asm` block, and an `asm fn` is never erased.
- the optimization hints RFC: no hint stands in asm code or before an `asm fn`.

# 121. Proposed: asm code (RFC 0121)

**Every rule in this chapter is proposed by [RFC 0121](../design/rfcs/0121-asm-code.md), which
awaits the owner. None is accepted or implemented.** It uses the bytes of a value from chapter 111
(RFC 0111, proposed), the labels of chapter 97 (RFC 0097, draft) and the memory rights of [chapter
82](82-proposed-machine-model.md). The revisions at the end say what changes in other chapters. The
open choices are on [asm-code](../issues/asm-code.md).

*Asm code* is the inside of an `asm` block and the body of an `asm fn`. An
*instruction* is an `asm fn` that `std::arch` declares for one machine
instruction.

## Syntax

r[syntax.asm]
`asm` is a keyword. After it stand the name of an architecture (`asm.arch`) and a block or `fn`:

```
asm-block   = `asm` name `{` statement* expr? part* `}`
part        = attr* lifetime parameters? needs? block
            | lifetime `[` name `]` parameters? needs? `=` `[` target,* `]` `;`
asm-call    = `inline`? call
jump        = `jump` lifetime (`[` expr `]`)? args? hints? (`using` expr)? `;`
target      = lifetime args? hints?
function    = (`trusted` string)? (`logic` | `extern` | `asm` name)? `fn` ..
```

Here `parameters` and `args` are lists in parentheses, and `hints` is a list after `#`
(`syntax.expr.call`). The body of an `asm fn` may have parts too. An `asm` block is an expression
wherever an `if` is one, and needs no `;` as a statement. It runs, so it is an error in logical
code. An `asm fn` is declared where a function is, but not in a trait or an `impl`. `jump` is a
keyword in asm code only.

## What asm code contains

r[asm.code]
The parts of asm code that run are these and no others:

- at the top of an `asm` block, its inputs: `rax.set(x);` (`asm.move`);
- a call of an `asm fn`, `f(..)` or `inline f(..)`, as a statement or as `let () # (h) = f(..);`,
  which names what it proves (`fn.contract.explicit`);
- `if` with a condition for its test (`asm.cond`), and `loop`, with `break`, `continue`, blocks
  `{ .. }`, and labels on loops and on blocks (`asm.flow`);
- `jump`, and the parts that it goes to (`asm.label`);
- in an `asm fn`, `return;`, which goes to the end of its body;
- in an `asm` block, its value (`asm.block`).

A declaration of stack data (`asm.stack`), and `let a = &p;` and `let a = &mut p;` for a register
`p`, which name it (`values.alias`), emit nothing.

So every instruction after the inputs is one that the program writes. Any other code that would run
is an error that names the construct: an operator, a `set` further down, a store with `=`, an `else`
of an `if` on a condition, a `while`, a call of another function, a `match`, a `for`, a `using`, a
`?`, a closure, an `asm` block in asm code. So asm code drops and allocates nothing, and calls no
ordinary function.


r[asm.proof]
Logical code may stand in asm code wherever it may stand in a function's body:
logical `let`s and kept bindings, proofs and proof steps such as `prove`, and calls of
logic fns and of erased functions (`fn.erase`). It emits nothing. A register named in
logical code is the union that it is there (`logic.capture`), as a place's name is its
value. `gives` and kept bindings of a loop mean what they do in ordinary code.

## The architecture

r[asm.arch]
`std::arch` has one module for each architecture that asm code can be written for: `x86_64`, and
`aarch64` for little-endian targets. It declares the registers and their types, the instructions,
and the logic fns that their contracts use. Its general registers are 8 bytes wide, as `usize` is.
The module exists only in a build for that architecture whose `usize` has 8 bytes.

The name after `asm` is that of one of these modules, and says which architecture the code is for.
It selects nothing. In a build for another architecture the code is an error, reported at the name,
and nothing in it is checked further. `cfg` leaves such code out as it does any other:
`#[cfg(target_arch = "x86_64")]` on an `asm fn`, a module or a block, or an `if` whose test is
`cfg!(..)`, which leaves out the branch that is not selected (`cfg.helpers`). Code after such an
`if` is not left out, so the versions for several architectures stand in its branches. A build for
one of these architectures whose `usize` has 4 bytes has no such module, and the error says that.

```
if cfg!(target_arch = "x86_64") {
    asm x86_64 { rax.set(x); add(&mut rax, 1); rax.get() }
} else if cfg!(target_arch = "aarch64") {
    asm aarch64 { x0.set(x); add(&mut x0, x0, 1); x0.get() }
} else {
    next_plain(x)
}
```

The items of such a module are imported as any others, by a `use` or with a path, and so are the
register types: `use std::arch::x86_64::{Gpr, add, mov};`. A file with code for several
architectures has a `use` for each, under its `#[cfg]`. What does not depend on the architecture,
`Mem`, `Address`, `Operand` with the logic fns over it, and `num`, is declared in `std::arch`, and
each of the modules re-exports it. Only the registers, and `Set` and `Unset`, need no import in asm
code (`asm.reg`). The error for a name that is not in scope there says which module has it.

```
fn f(x: u64) -> u64 {
    asm x86_64 { rax.set(x); add(&mut rax, 1); rax.get() }  // reject: `add` is not in scope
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
    if cfg!(target_arch = "x86_64") && std::arch::x86_64::has_avx2() {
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
`Flags` are the *register types*. `std` declares them and their methods, `set` (`asm.move`) and the
reads (`asm.reg.read`), as it declares any type. Calls of `set` have the forms that `asm.move`
gives. Else the language adds only what this section says.

`Set(x)` says that the register holds the bits `x`, and `Unset` that the program may not count on
what it holds. Neither exists at run time (`types.union`). In asm code and in the signature of an
`asm fn`, `Set` and `Unset` alone, in an expression or a pattern, are always the variants of a
register or of a `Mem` (`asm.operand.memory`).

In an `asm` block each register is a place with its own name: `rax` of type `Rax`, `xmm0`,
`x0`, and the flags as fields of one place, `flags.carry`. The ordinary rules for local variables
hold for them. When a block starts each has a value of its type of which nothing is known, and when
it ends they are gone. A register has one name, whatever part of it an instruction uses: `eax` and
`al` are parts of `rax`, and `ymm0` is `xmm0`.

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
`rcx`. Joins, loops and their exits are those of `elab.join`, `logic.kept.loop` and
`logic.facts.loop-exit`. So what a branch or a round proves about a register that it writes ends
with it, that the register is `Set` included, unless a kept binding carries it:

```
let mut regs: @(rdi === Set(at) && matches!(rax, Set(_))) = _;
if equal() { mov(&mut rax, 1); regs = _; }
rax.get()                                       // reject without `regs`
```

`r === Set(e)`, for a register or a `Mem` `r` that holds a number and any number `e`, says that `r`
is `Set` and that `r.get()` is `e`. It takes no proof that `e` is in range. As a fact it is a known
value (`logic.hole.goal`), with which `r.get()` evaluates to `e`, and a hole proves it as a goal by
proving `matches!(r, Set(_))` and `r.get() === e`.

`linear` has these facts about reads:

- `r.get()`, and `e` in a fact `r === Set(e)`, is in the range of the type that `Set` holds there;
- `num(b) <= 1`, for each `num(b)` in a fact or a goal.

Asm code often has one value that stands for the bytes of another: in a read of a register, a memory
operand for a place of another type, or a `transmute` in an input. Then, where the bytes are those of
a value of both types, these are known:

- between unsigned integers of one width, such as `usize` and `u64`, the number is the same;
- between a signed `s` and an unsigned `x` of `b` bits, `s` is in the range of its type and
  `x === s + h * 2^b` for some `h` that is 0 or 1. `r.i32()` stands for the bytes of `r.u32()`, and
  so for the other signed reads;
- a `bool` that stands for a byte `x` is `decide!(x === 1)`, and a byte that stands for a `bool` `v`
  is `num(v)`: 1 for `true` and 0 for `false`;
- between a `char` and a `u32`, the number is the character's code.

## Moves

r[asm.move]
A *frame place* is a local variable or a by-value parameter of the function that contains the block,
stack data (`asm.stack`), or a field, or an element at a constant index, of one of these. An `asm
fn` has only its own stack data.

The *inputs* of an `asm` block are calls of `set` at its top. Only other inputs and what emits
nothing come before one, and it stands in no loop, labelled block or part, and in no `if` but one on
`cfg!`. An `asm fn` has none: its registers come from its caller.

`r.set(e);` puts a number into a general register `r`, by any of its names. Then `r === Set(e)`.
`e` is one of

- a constant expression of type `u64`;
- `x`, `x as u64` or `x.transmute()` for a frame place `x` of at most 8 bytes, where the conversion
  is one that proves its own value or whose proof is given as elsewhere, and any chain of these;
- `x.addr()` for a frame place `x` of a pointer type, and `p.ptr().addr()`, the address of a place
  `p` (`asm.mem.address`), whose indices are constant;
- `s.len() as u64` for a slice `s`.

`v.set(x);` puts a frame place `x` of type `f32` or `f64`, or a constant of one of these types, into
a vector register. Then `v` is `Set`, `v.read<T>()` is `x`, and nothing is known of the bytes above
it. On x86-64 it needs `low16(operand!(v))`, or `Has(Avx512f)`.

An input changes no other register and no flag. The compiler puts all of them in place before the
block's first instruction and chooses how (`asm.exact`): often a value is there already. After that,
instructions move values: `mov(&mut rax, x);` loads a frame place, `mov_mem(&mut x, rax);` stores to
one, and `mov(&mut rax, rcx);` copies a register. A `set` further down, `x = rax.get();` and `rax =
rcx;` are errors that name them. A larger value, and one behind a reference or an index that is not
constant, goes in and out through a memory operand of an instruction.

```
asm x86_64 {
    rax.set(a);                 // inputs
    rdx.set(b);
    add(&mut rax, c);           // from here on, each line is one instruction
    adc(&mut rdx, d);
    rcx.set(e);                 // reject: an instruction came first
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
ordinary rules for borrowing and assignment: plain frame places as inputs and as operands,
and any place, plain or not, lent as the right to memory (`asm.mem.right`).

Control leaves a block only with its value. A `return` or `?` in it, and a
`break` or `continue` of a loop outside it, are errors.

To the code around it, a block changes the registers and flags that it or the functions it
calls take by `&mut` or that are its inputs, the places it lends by `&mut`, and
nothing else.

r[asm.block.facts]
What is known at a block's end about its value, and about things that the block does not change, is
known outside, as for any block. With parts, a block may end in several places (`asm.label`), and
what is known is what holds at each, about the value that each gives. Where such a fact names a
register or a flag, it stands for what that held. A fact that names a variable or memory that the
block changed ends with the block. A block passes such a fact on as a proof in its value, whose type
may name variables that the block has set by its end:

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

It may have type, const and logical parameters. `Gpr<D>` with a type parameter `D: General` is any
general register, chosen by each call. In the type of a parameter the name of a register union
alone, as in `&mut Gpr`, stands for this, with a type parameter of its own. An `asm fn` has no
result, unless it is a condition (`asm.cond`).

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

Where `asm.flow` makes a jump of a `return`, it goes to the end of the copy. The copy returns there,
if such a jump or a path through the body arrives. Any other `return` returns in its place.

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
asm x86_64 {
    rdi.set(s.ptr().addr());
    fill(rdi.mem(&mut s), &rcx);       // accept: a call
    fill(&mut s, &rcx);                // reject: `s` is in the frame of this function
    inline fill(&mut s, &rcx);         // accept: the body stands here
}
```

r[asm.fn.expand]
`inline f(..)`, for an `asm fn` `f` that has a body, stands for the body: its instructions are placed
where the call is, with the call's registers and places in place of the parameters. There is no call
instruction and no frame, and the stack data of `f` is in the frame around the call. `inline` is
about this one call. The calls in the body of `f` are what they are there.

`inline` is a word of asm code only, and stands only before a call. Something else that is called
`inline` or `jump` cannot be named in asm code, and the error asks to rename it. An instruction is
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
more than a register holds. Its argument is `a.mem(&p)`, `&s[0]`, or a parameter `m` that is a
`Mem`, as `&m`.

An instruction with a form for a register and one for memory is two functions, `add` and `add_mem`.

r[asm.operand.form]
`operand!(s)`, for a register, an input or a `Mem` `s`, in asm code and in the signature of an `asm
fn`, says how it stands in the instruction. It is a logical value of the enum `std::arch::Operand`:

| Value | For |
|---|---|
| `Register(n)` | the register of number `n` in its class |
| `Memory(a)` | a place in memory at the address `a` |
| `Constant(c)` | a constant whose value is `c` |

Where an instruction cannot encode every operand that its types allow, or faults on some, its
`needs` says so, with a logic fn of `std::arch` over these values:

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
code. At run time they stand in the inputs of an `asm` block only (`asm.move`).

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
`std::mem` has one for alignment, and slices have a method that tests it at run time, on every
target:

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

A register in an address has to be `Set` and stands for its number. The sum is computed modulo 2^64,
and `.at(-n)` adds `2^64 - n`. On aarch64, `.post(n)`, `.post(r)` and `.pre(n)` on a base also write
the new address back into the base register, which is then `Set` to it. The access is at the old
address for `.post`, and at the new one for `.pre`. Only an instruction may be given such an
operand.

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

## Conditions and control flow

r[asm.cond]
A *condition* is an instruction declared with a result, `-> (b: bool)`: a
conditional jump, which reads flags or a register, and whose opposite the architecture has too. It
stands only as the whole test of an `if`, or there after one `!`. In the branch its `gives` is known
with `true` in place of `b`, or `false` after a `!`, and past the `if` where the branch does not
arrive the other of the two. `if h: c()` names that proof.
An `if` on `cfg!` is selected by `cfg.helpers`. What stays of its test is no condition and emits
nothing: where `p` holds, `if cfg!(p) { A }` emits only `A`, and its paths are those of an `if`.
It may have an `else`, which emits nothing either. After `cfg!(p) &&` a condition stands as the
whole test.

```
cmp(rdi, rsi);
if below() { mov(&mut rax, 1); }            // jae past the mov
```

r[asm.flow]
Control flow in asm code is one jump for each condition, `break`, `continue`, `return` and `jump`
that the program writes, and no other. The code stands in the order it is written. What emits
nothing does not count in these forms: logical code, a name for a register, a declaration, and plain
braces. A call of an `asm fn` always counts, even one that emits nothing. Where several rows fit,
the last one does:

| Written | Becomes |
|---|---|
| `if c { A }` | a jump past `A` if not `c`; `A` |
| `if c { break; }`, and the same with `continue`, a label, `return`, or a jump to one part | a jump there if `c` |
| `break;`, `continue;`, with a label or without, and `return;` | a jump there |
| `'l: { A }` | `A`, in which `break 'l` is a jump to its end |
| `loop { A }`, where no path reaches the end of `A` | `A` |
| `loop { A if c { B } }`, where no path reaches the end of `B` or starts the loop's next round | `A`; a jump to the top if not `c`; `B` |

Any other loop is an error, because a jump back to its top is not written. The error asks for
`continue;` at the end. `else` and `while` need a jump too that no word of theirs stands for, so an
`if` on a condition has no `else`, and there is no `while`. The errors name these forms, which give
the same code:

```
'done: {                        // if below() { A } else { B }
    if below() {
        A
        break 'done;
    }
    B
}

loop {                          // while below() { A }
    if !below() { break; }
    A
    continue;
}
```

A jump that is never reached, and one to the instruction that comes next, are left
out, until there is none. A statement that no path reaches is an error, as elsewhere
(`ops.reachable`).

A label on a block gives forward jumps to one point. The block has no value, `continue` does not
name it, and a `break` without a label is not about it. Its end is a join of the paths there, as
after an `if`, so what a path has proved since the block began needs a kept binding. The rules of
chapter 97 on a loop's label and on `break` (`ops.loop.label`, `.distinct`, `.unused`, `.break`)
hold for it too.

r[asm.label]
After its statements an `asm` block, and the body of an `asm fn`, may have *parts*, each with a
label and a contract of its own:

```
asm x86_64 {
    rax.set(0);
    rcx.set(n);
    jump 'test(0, n);

    'top(a: Nat, c: Nat)
        needs(@(rax === Set(a)), @(rcx === Set(c)), @(0 < c), @(a + 2 * c + 2 === 2 * n))
    {
        add(&mut rax, 2);
        jump 'test(a + 2, c);
    }

    'test(a: Nat, c: Nat)
        needs(@(rax === Set(a)), @(rcx === Set(c)), @(0 < c), @(a + 2 * c === 2 * n))
    {
        dec(&mut rcx);
        if not_equal() { jump 'top(a, c - 1); }
        rax.get()
    }
}
```

The parameters of a part are logical values and not permissions. Its `needs` holds propositions, and
is a signature for `unfold!` (`logic.unfold.scope`). Neither emits anything. A permission reaches a
part under the name that it has outside the part (`asm.label.check`). The labels of a block are
distinct from each other and from those of its loops and blocks. They are in scope in the whole
block and nowhere else. A part that no path from the start of the block reaches, by jumps and
tables, is an error (`ops.reachable`). A jump in code that `cfg` leaves out is no path, so a part
that only such code reaches has the same `#[cfg]`.

`jump 'l(e, ..);` goes to the part `'l`. It proves the `needs` of `'l` for these arguments, as a
call does, with `_` or a list after `#`. No path goes on after it. It may stand in an `if`, a loop
or a labelled block, and leaves it. Every alias and loan that the block made after its opening
(`asm.label.check`) ends first, and what is known of an alias is known of its register.

In a block with parts, each path through the statements ends in a jump or in the block's value, and
so does each path through a part. All values have one type. A block without a value has `()` there,
and an `asm fn` has `return;`. Only at the end of the last part neither is needed. So the end of any
other part, or of the statements, is an error, and is never taken for a way into the part that
follows. A block that no path ends has the type `!`.

r[asm.label.check]
The *opening* of a block with parts is its statements before the first that contains a `jump`. A
part is checked once, on its own, whatever jumps to it. In scope are its parameters, the names in
scope at the block, and those that the opening declares outside braces. These are known at a part's
start, and nothing else:

- its `needs`;
- what is known at the end of the opening about things that nothing after the opening changes, in
  the rest of the statements or in any part, and about values that places held, such as `a0` after
  `let a0 = snap!(acc);`. A write to a part of a place, or by another name for it, changes it;
- its kept bindings, below.

So a register that the opening sets and nothing changes later keeps its facts in every part. A jump
through a table changes its scratch register.

A kept binding in scope at the parts, a proof or a permission, is treated as at the top of a loop
(`logic.kept.loop`, `logic.kept.deed`). Where something after the opening assigns it, each jump to a
part proves its template for the things as they are then, and it is known so at each part's start. A
jump is an error where it does not hold. One that nothing after the opening assigns is known at a
part only as above, where nothing changes what its type names. So what all parts have in common can
be said once, and what only some have in common stands in their `needs`:

```
let mut regs: @(matches!(rcx, Set(_)) && matches!(rax, Set(_))) = _;
jump 'next;

'next {                                         // knows `regs`
    add(&mut rax, rdi);
    dec(&mut rcx);
    regs = _;                                   // without this the parts do not know `regs`
    if not_equal() { jump 'next; }
    rax.get()
}
```

The state of each place at the start of a part is the join of its states at all jumps there, those
through tables included (`values.open.join`). A place that the block opens for a dependent field
(`values.open.dependent`) has to be whole at a jump.

That a program ends is not proved, as for a loop.

r[asm.label.code]
The parts stand in the order written, after the code of the statements. A `jump` is one jump
instruction. It is none where its part is the code that comes next. Where a path ends with the
block's value, the moves that take the value out stand there, and then a jump to the block's end
where that does not come next.

r[asm.label.table]
A part may be a *table* of parts that have code:

```
'op[i](pc: Nat) needs(@(rsi === Set(pc)), ..) = ['add(pc), 'sub(pc), 'stop(pc)];
```

`jump 'op[r](e, ..) using t;` goes to the part at the place in the table that the general register
`r` holds. `t` is a general register other than `r`, which the jump takes by `&mut`. Nothing is
known of what it holds afterwards. The jump proves that `r` is `Set` and that its number is less
than the length of the table. After the change of `t` it proves the rest: that each argument, read
before the change, has its parameter's type, the `needs` of the table for this number and these
arguments, and the kept bindings.

The table is checked once: for each place `k`, the `needs` of the part there, for the arguments
written, are proved from what is known at the start of the table (`asm.label.check`) with `k` for
`i`. A table stands for no code. A jump through it is these instructions, with the addresses of the
parts in memory that the program cannot write:

| x86-64 | aarch64 |
|---|---|
| `lea t, [table]`; `jmp [t+r*8]` | `adrp t, table`; `add t, t, :lo12:table`; `ldr t, [t, r, lsl 3]`; `br t` |

`if c { jump 'op[r](..) using t; }` is a jump past these if not `c`, and then these. Where the
target asks for it, a part in a table starts with a landing instruction, such as `endbr64` or `bti
j`.

r[asm.flow.align]
`#[align(N)]` before a `loop` in asm code makes the address of its top a multiple of
`N`, a power of two from 2 to 128. The compiler puts instructions without effect before the top.
They run where the loop is entered and not between its rounds.

r[asm.flow.out-of-line]
`#[out_of_line]` before an `if` on a condition `c` in asm code places its body behind the code of
the function, or of the copy (`asm.fn.call`), that contains the asm code, with a jump there if `c`.
It takes the place of the rows of `asm.flow` for this `if`. No path may reach the end of the body:
the jump back is written, as `break 'on;` in `'on: { #[out_of_line] if c { A break 'on; } }`.
Several such bodies stand in the order of their `if`s, and one inside another after it. No
optimization hint (the hints RFC, PR 366) may stand in asm code, since a hint is a preference and
here every place is fixed.

## What is guaranteed

r[asm.exact]
From the first instruction of a block to its last, the machine code has the instructions that the
block and its expansions name, with their operands and in their order, one call instruction for each
call that is not `inline` (`asm.fn.call`), the jumps and places of
`asm.flow`, `asm.flow.out-of-line`, `asm.label.code` and `asm.label.table`, and the padding of
`asm.flow.align`. The compiler adds no other,
and replaces, merges, reorders and drops none. The assembler may choose among the encodings of one
instruction that have the same operands in the same places. Where the machine has no encoding for
what is written, as for a frame place too far from the stack pointer or a jump too long, the program
is refused and the error names the instruction.

The same holds of a copy from its first instruction to its last, but for its `ret`s and the
instructions for its frame that `asm.fn.call` describes.

Before the first and after the last instruction of a block the compiler places what the
surrounding code needs: the block's inputs and its value, saved registers, the frame, and state that
an instruction set asks to be reset before other code runs, such as `vzeroupper`.

Whenever execution reaches a block, the block runs, once, and in the order the
program has among blocks, calls of foreign functions and aborts. This holds too
where its value is not used.

r[asm.instr]
An instruction is a trusted declaration of `std::arch` with an `#[instruction(..)]`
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

(`num(b)`, of `std::arch`, is 1 for `true` and 0 for `false`.)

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
and with `_` where the mnemonic is a Proverb word (`str_`). A condition, and an idiom such as `zero`
for `xor r, r`, is named for what it does. The attribute of a condition gives two texts, the jump
and its opposite.

No instruction is declared that

- changes the stack pointer, or a mode that the program relies on, such as the direction flag or the
  rounding mode;
- reads something that other instructions change and no register stands for, such as the adjust
  flag;
- jumps other than as a condition, calls, returns, or enters the operating system. A call of an
  ordinary function stands between two blocks;
- uses thread or segment registers, or needs a privilege;
- orders memory between threads, or stores outside that order, as non-temporal stores do.

`#[instruction(..)]` outside `std::arch` is an error.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.names`: `asm` joins the keywords, and `jump` and `inline` in asm code.
  `syntax.lex.contextual`: `needs` is a word after a part's label and parameters too. `syntax.fn`:
  the productions of `syntax.asm`. `syntax.stmt`: `block-like` gains `asm-block`, and in asm code a
  statement may be a `jump`.
- `cfg.helpers`, in all code: "An `if` expression in a body whose test is `cfg!(p)`, or a chain of
  `&&` that begins with it, is selected before names are looked up, as by `#[cfg]`. Where `p` is
  false, it is its `else`, as a block, or `()`. Where `p` is true and is the whole test, an `if`
  with an `else` is its first branch, as a block, and so is one that is itself the `else` of
  another such `if`. Any other one stays and is checked as any `if`. So code after an `if cfg!(p) {
  return a; }` is reached, and is checked in every build. `!cfg!(p)` counts as `cfg!(not(p))`.
  `cfg!`s that directly follow the first in such a chain count as parts of `p`. Parentheses change
  nothing. An `if` with a named test, `if h: cfg!(p)`, is not selected, and in any other place that
  `cfg.placement` allows, as in the test of a `while`, `cfg!` is a Boolean. No warning says that a
  name is unused whose spelling occurs in a branch left out in this way." The sentences that
  `cfg!` removes no source, and that both branches of an `if` are checked, go. `cfg.selection`: such
  an `if` is one of the forms that are selected.
- `cfg.placement`, in all code: "`cfg!`, as the source has it before any `if` is selected, is an
  error in a declaration's own types, parameters, bounds, `needs` and `gives`, and in the conditions
  of a `prop`. In the contents of a body, outside the signature of a declaration nested there, and
  in the value of a `const` or a `static` it is a Boolean like another, but for `cfg.helpers`. A part
  of asm code (`asm.label`) may have a `#[cfg]`." `const.expr` gains `cfg!`, and still has no `if`:
  two constants, each with its `#[cfg]`, give one name two values. So the text of a signature says
  the same in every configuration, as far as the declarations that it names do.
- `syntax.loop.label` and the `ops.loop.label` rules of chapter 97: in all code a label may stand
  before a plain block too, which `break 'l` leaves. The block has no value then, and `continue`
  does not name it. In asm code that is a jump (`asm.flow`), and an `asm` block does not see the
  labels around it.
- `syntax.attr`: `#[instruction(..)]`, `#[align(N)]` before a loop, and `#[out_of_line]` join the
  table.
- `builtin.syntax` and `syntax.expr.builtin`: `operand!`, of one register or operand, joins the
  forms. It stands only in asm code and in the signature of an `asm fn`.
- `mod.names.lookup`: in asm code the names of the registers, and there and in the signature of an
  `asm fn` `Set` and `Unset`, mean what `asm.reg` says.
- `values.modes.call-site`: a memory operand takes no mark (`asm.mem.right`).
- `values.modes.meaning`: "Whether a pointer or a copy is passed is not observable, except where the
  signature has `.ptr()` of the parameter or of a part of it: a place with a name is then passed by
  a pointer (`asm.mem.address`)."
- `values.alias.exclusive`, `values.local` and `logic.capture`: `p.ptr()` does not use `p`, which may
  be lent, moved out or without a value.
- `values.local`, `values.open.borrowed` and `core.check.element`: a frame place without a value may
  be lent to a `&mut Mem<T>` (`asm.operand.memory`). `heap.grant`: so may the cell of an `Uninit`
  slot, which is then `Init`.
- `values.open.join`: the paths that meet at a part are all jumps to it. Stack data may be filled
  element by element (`asm.stack`).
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
  in every version of it (`types.slice`), and its limits rise from 32 to 96 facts and 96 atoms.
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
- `mod.std.trusted` and `trust.base`: the instructions of `std::arch`, its `has_f()` functions,
  `is_aligned` on a target without asm code, and the facts that `asm.mem.address` states about every
  address join what is trusted.
- `ops.reachable`: a `jump` joins the statements that cannot finish.
- `fn.erase`: the body of an erased function has no `asm` block, and an `asm fn` is never erased.
- the optimization hints RFC: no hint stands in asm code or before an `asm fn`.

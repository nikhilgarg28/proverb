# 167. Proposed: tiles (RFC 0167)

**Every rule in this chapter is a proposal of [RFC 0167](../design/rfcs/0167-tiles.md). It binds nothing until the
owner accepts that RFC, and none of it is implemented.** It uses `Has(F)` from
[chapter 121](121-proposed-asm-code.md) and constants of traits from [chapter 138](138-proposed-constants.md). The
revisions at the end say what changes in other chapters.

A *vector* is an ordinary array of numbers, such as `[u8; 32]`, and a *mask* is an ordinary `[bool; 32]`. There is no
vector type. A *tile* is the array that a `tile` block makes. A *lane* is one element of it, and also the run of the
block's body that computes that element.

## The block

r[syntax.tile]
`tile` is a keyword. After it stand the block's indexes, what each lane gives, and the block:

```
tile-block = `tile` `[` tile-index (`,` tile-index)? `,`? `]` lane-gives? block
tile-index = name `<` const-arg
lane-gives = `->` `(` name `:` type `)` `gives` `(` (proposition-entry),* `)`
```

`const-arg` is what an array length may be ([types.arg.const](138-proposed-constants.md)). A `tile` block is an
expression wherever an `if` is one, and needs no `;` as a statement. It runs, so it is an error in logical code, and
it is no constant expression.

```
let sum = tile [k < 8] { a[k].wrapping_add(b[k]) };           // [u32; 8]
let turned = tile [i < 8, j < 8] { m[j][i] };                 // [[u32; 8]; 8]
```

r[tile.value]
`tile [k < N] { e }` is an array `[T; N]`, where `T` is the type of `e`. Element `k` is the value of `e` for that `k`.
`tile [i < M, j < N] { e }` is a `[[T; N]; M]`, and element `j` of element `i` is the value of `e` for `i` and `j`.

A tile means the plain loop that computes its elements one by one and puts them into the array. No program can tell
in which order they are computed, or whether some are computed at the same time.

The array exists once all its lanes have ended. No lane can name it or the value of another lane.

r[tile.index]
In the body each index is a `usize` that the body cannot assign, and `k < N` is known of it. The body is checked once,
for indexes of which nothing else is known. It is checked in the same way where `N` is 0.

r[tile.facts]
The code around a tile knows of its elements what `lane-gives` states. `-> (r: T) gives(@(P))` names a lane's value
`r`. Each lane proves `P` at its end, as the end of a function proves its `gives`. After the block
`forall |k: Nat| k < N ==> P` is known, with element `k` of the array in place of `r`. With two indexes it is
`forall |i: Nat| i < M ==> forall |j: Nat| j < N ==> P`. `gives` may have several entries.

`P` may name the indexes, and what is in scope before the block. Nothing else that a lane finds out is known after the
block, also not the value of a simple `e`.

```
let low = tile [k < 32] -> (r: u8) gives(@(r < 16)) { xs[i + k] % 16 };
let d = digits[low[3] as usize];                              // accept: `digits` is a `[u8; 16]`
```

## The body

r[tile.body]
The body of a tile is ordinary code made of these forms:

- literals, names, blocks, `let` and `let mut` with a plain name, and assignment to a local of the body;
- reads of the variables around the block, as `tile.read` allows. The body uses them directly, without a list;
- operators and `as` on lane types. The right operand of `/` and `%` on integers is a constant expression, which may
  name const parameters;
- `if`, and `match` on a number or a `bool`;
- `xs.len()` of a slice or an array;
- calls of `#[tile]` functions (`tile.fn`);
- logical code, proofs, and calls of erased functions.

A value in the body, other than a logical one or a proof, has a *lane type* (`lanes.type`) or is `()`. Any other form
is an error that names it: a loop, a `return`, a `break`, a `continue` or a `?` that leaves the block, a closure, an
`asm` block, a `using`, another `tile`, a borrow with `&mut`, a write to a variable outside, and a move out of one.

So a lane allocates nothing, waits for nothing and never aborts, and no permission is in reach inside.

r[tile.read]
Along the last index of the block, called `k` here, a value is

- *even* if it is the same in every lane: an expression that names neither `k` nor a local of the body that is not
  even. The parameters of a `#[tile]` function are not even;
- *fixed* if it is made of the block's indexes, literals, constants and const parameters alone, so that the compiler
  knows it for each lane.

A local of the body that has only the value of its `let` counts as that value.

A place that the body reads through indexes has one of these forms:

- every index is even. All lanes read one element;
- every index is even but the last one, no field follows that one, and it is a sum or difference of even numbers and
  one `p`, or `p` alone, where `p` is `k`, `k` times 2, 3 or 4, or `k` divided by a constant. The lanes read elements
  that lie close together;
- every index is fixed, and the place is part of an array, not of a slice;
- the last index is anything, no field follows it, and it is an index into an array whose type alone says that it has
  at most 16 elements. The indexes before it are even.

An `as usize` changes nothing here. Any other read is an error that says that each lane would read its own place in
memory, and names `lanes::gather`.

r[tile.reach]
A read is *partial* if only some lanes may reach it: it stands in a branch of an `if` or a `match`, or in the right
operand of `&&` or `||`, and the test is not even. A partial read is an error, but for one of an array at fixed
indexes or in an array of at most 16 elements, as in `tile.read`. The error says that a vector load reads for all
lanes, and proposes a `let` before the test or `lanes::load_part`.

```
tile [k < 32] { let c = xs[i + k]; if c >= 97 { c - 32 } else { c } }        // accept
tile [k < 32] { if k > 0 { a[k - 1] } else { 0 } }                            // accept: `a` is a `[u8; 32]`
tile [k < 32] { if i + k < xs.len() { xs[i + k] } else { 0 } }                // reject: tile.reach
```

r[tile.fn]
`#[tile]` before a function that runs lets a tile call it. Its parameters and its result have lane types, but for
logical ones and proofs, and are passed by value. Its `needs` and `gives` list propositions only. Its body has the
forms of `tile.body` and calls no function that leads back to itself. It is checked where it is written, so an error
in it is reported there and not at a call.

It is an ordinary function otherwise, and any code may call it. A tile, and a `#[tile]` function, call only functions
that have the attribute, also within one package. The error for one without it proposes to add it.

On a trait's method the attribute asks the same of every implementation, whose method has the attribute too. So a tile
may call the method on a type parameter.

A trusted declaration of `foundation` may have the attribute. std gives it to the methods of the integers that compute
without aborting: those that wrap or saturate, `min`, `max`, `abs_diff`, the rotations and the bit counts.

## What the compiler makes of it

r[tile.code]
Every build accepts the same tiles, whatever its backend, its target and its optimization.

An optimizing build for an architecture with vector registers turns each operation of the body into operations on
whole registers. An `if` whose test is not even becomes a choice between the values of its branches. A
tile that is larger than a register is computed in pieces of one register or a few, all lanes of a piece together.
Where the CPU has no instruction for an operation, the compiler uses several, and a report that the build can write
lists the place and the operation. That a tile is accepted never depends on this.

Any other build may compute the lanes one after another.

r[fn.features]
A function whose `needs` has the entry `@Has(F)`, where `F` is a feature of the build's architecture in this instance,
is compiled for CPUs that have `F` and the features that `F` includes. So is a closure that lists that fact. The
compiler uses an instruction that not every CPU of the target has only in such a function, in asm code, and where
`cfg(target_feature = "f")` holds. It moves no such instruction to a place where the fact is not proved.

How a function is called doesn't depend on its features.

```
fn sum_avx2(xs: &[u32]) -> u32 needs(@Has(Avx2)) { .. }       // compiled for AVX2
fn sum(xs: &[u32]) -> u32 { sum_avx2(&xs) }                   // reject: nothing proves `Has(Avx2)`
```

## The library

r[lanes.type]
`foundation::lanes::Lane` is a trait without members. The integer types of up to 64 bits, `usize`, `isize`, `bool`
and, once they are built, the float types of [RFC 0060](../design/rfcs/0060-floats.md) implement it. No other type
does, and a program cannot add one. A *lane type* is one that implements it, so generic code uses `T: Lane`.
`Number: Lane` is implemented by the same types but `bool`.

r[lanes.width]
`std::lanes` has a trait that gives the number of lanes that one register holds with a feature:

```
trait Vectors<T: Lane> {
    const LANES: usize;
    logic fn some() -> @(0 < Self::LANES && Self::LANES <= 256);
}
```

Each feature type for which the registers get wider implements it, as `Avx2` does with 32 lanes of `u8`. So does
`Baseline`, which stands for what every CPU of the target has. `Has(Baseline)` is known everywhere. `std::lanes`
exports the `Has` of the build's architecture, so a function that is generic over `F` names no architecture.

`for_cpu!(F => e)` is a chain of `if`s: for each feature type that std lists for the architecture, widest first, it
tests the CPU and is `e` with that type in place of `F`, and at the end it is `e` with `Baseline`. Every branch proves
what `e` needs and gives, as in an `if` that the program writes. On an architecture without such a list it is the last
one alone.

```
fn find<F: Vectors<u8>>(xs: &[u8], b: u8) -> usize needs(@Has(F)) { .. }

fn find_fast(xs: &[u8], b: u8) -> usize {
    for_cpu!(F => find<F>(&xs, b))
}
```

r[lanes.fn]
What needs several lanes at once is an ordinary function of `std::lanes`, called outside a tile. The first ones are:

| Function | Value |
|---|---|
| `any(m)`, `all(m)`, `count(m)` | Whether some lane of the mask is true, whether every one is, how many are |
| `first(m)`, `last(m)` | `Some(k)` of the first or last true lane, or `None` |
| `sum(v)`, `min(v)`, `max(v)` | Over all lanes, which are numbers. The sum of integers wraps |
| `interleave(a, b)`, `split(v)` | `a[0], b[0], a[1], b[1], ..`, and back |
| `gather(xs, idx)` | `xs[idx[k]]` in lane `k`. It needs a proof that every index is in bounds |
| `store(xs, i, v)` | Writes `v` to the slice `xs` from `i` on, and nothing else |
| `load_part(xs, i, d)` | `xs[i + k]` where that exists, and `d` in the other lanes |

Each has a body in Proverb that is checked against its contract. An optimizing build may use instructions chosen for
the function in place of its body. That these give what the body gives is trusted (`trusted.lanes`). A sum of floats
adds in the order of its body, which depends on `N` alone and not on the CPU.

## The core

r[core.tile.syntax]

```
s ::= tile p[k < n; h] -> (r: T; P..) { s }; s      fill the array place p, one element per lane; P.. as gives
    | yield o using (t..)                           end a lane with the value o; t.. prove P..
```

A tile with two indexes is written as a tile whose body fills a row with another and yields it.

r[core.tile.check]
At `tile p[k < n; h] -> (r: T; P..) { s1 }; s2`, `p` is a moved-out place of type `[T; n]`, and `T` is `Copy`. `s1` is
checked once with a fresh `k: usize`, `h: k < n`, and every place around it readable and otherwise untouched: `s1`
assigns, takes from, holds by `&mut` and ends no place that it did not declare, and the permissions of the context
are not in scope. Each path of `s1` ends in `yield` or `absurd`, not in a jump, `return` or `abort` that leaves it.
At `yield o using (t..)`, `o` has the type `T` and `t..` prove `P..` with `o` for `r` and `k` for the index.

After it `p` is whole, at a fresh logical variable `a`, and for each `P` the fact
`forall k: Nat, k < n -> P[get a k / r]` is in `L`. All else is as before the statement.

The core does not check `tile.read` and `tile.reach`, and nor does it need to: they decide what code is fast, not what
is safe. A backend that cannot turn a core tile into vector instructions computes its lanes one after another.

## Revised rules

Accepting the RFC changes these rules in their own chapters:

- `syntax.lex.names`: `tile` joins the keywords. It is also the name of the attribute.
- `syntax.stmt`: `block-like` gains `tile-block`.
- `syntax.attr`: `#[tile]`, before a function or a method, joins the table.
- `logic.hole.fact`: `Has(Baseline)` is known everywhere.
- `core.syntax.statements`: the statements of `core.tile.syntax` join the list.
- `asm.code`: a `tile` block joins the code that is an error in asm code.
- `trust.base`: `trusted.lanes` joins what is trusted.

# 24. Proposed: sequences, named logical constants and `Vec` (RFC 0020)

**Every rule in this chapter is proposed by
[RFC 0020](../design/rfcs/0020-sequences-constants-vec.md). None is
accepted and none is implemented.** If the RFC is accepted, the rules on
sequences and logical constants move to chapter 5, the rule on `Vec` to
chapter 9, and the revisions at the end of this chapter apply. The rule on
`Vec` depends on RFC 0003.

## Sequences

r[logic.seq]
`Seq<A>`, for a logical type `A`, is declared by the source of
`std::logical`. Its values are the finite sequences of values of `A`. It is
a logical struct whose one field is private, so outside that module a
sequence is used only through the functions and lemmas below. Each function
is a pure `logic fn` with a body, and each lemma is a `logic fn` whose proof
the library gives. None is trusted.

| Function | Result | Meaning |
|---|---|---|
| `Seq::empty()` | `Seq<A>` | The sequence of no elements |
| `s.push(x)` | `Seq<A>` | `s` followed by `x` |
| `s.pop()` | `Seq<A>` | `s` without its last element; empty where `s` is empty |
| `s.len()` | `Nat` | The number of elements |
| `s[i]` | `A` | Element `i`. Needs a proof of `i < s.len()` |
| `s.update(i, x)` | `Seq<A>` | `s` with element `i` replaced; `s` itself where `i >= s.len()` |
| `s.take(n)` | `Seq<A>` | The first `n` elements; `s` itself where `n >= s.len()` |
| `s.skip(n)` | `Seq<A>` | What is left after the first `n`; empty where `n >= s.len()` |
| `s.concat(t)` | `Seq<A>` | `s` followed by `t` |

| Lemma | States |
|---|---|
| `Seq::empty_len()` | `Seq<A>::empty().len() === 0` |
| `Seq::push_len(s, x)` | `s.push(x).len() === s.len() + 1` |
| `Seq::push_last(s, x)` | `s.push(x).len() === s.len() + 1 && s.push(x)[s.len()] === x` |
| `Seq::push_old(s, x, i, h)` | `s.push(x).len() === s.len() + 1 && s.push(x)[i] === s[i]`, given `h: @(i < s.len())` |
| `Seq::pop_len(s, h)` | `s.pop().len() + 1 === s.len()`, given `h: @(s.len() > 0)` |
| `Seq::pop_push(s, i, h)` | `s.pop().push(s[i]) === s`, given `h: @(i + 1 === s.len())` |
| `Seq::push_pop(s, x)` | `s.push(x).pop() === s` |
| `Seq::update_len(s, i, x)` | `s.update(i, x).len() === s.len()` |
| `Seq::update_past(s, i, x, h)` | `s.update(i, x) === s`, given `h: @(i >= s.len())` |
| `Seq::update_same(s, i, x, h)` | `s.update(i, x).len() === s.len() && s.update(i, x)[i] === x`, given `h: @(i < s.len())` |
| `Seq::update_other(s, i, j, x, h, ne)` | `s.update(i, x).len() === s.len() && s.update(i, x)[j] === s[j]`, given `h: @(j < s.len())` and `ne: @(i !== j)` |
| `Seq::take_len(s, n, h)` | `s.take(n).len() === n`, given `h: @(n <= s.len())` |
| `Seq::take_at(s, n, i, h)` | `s.take(n).len() === n && s.take(n)[i] === s[i]`, given `h: @(i < n && n <= s.len())` |
| `Seq::take_past(s, n, h)` | `s.take(n) === s`, given `h: @(n >= s.len())` |
| `Seq::skip_len(s, n, h)` | `s.skip(n).len() + n === s.len()`, given `h: @(n <= s.len())` |
| `Seq::skip_at(s, n, i, h)` | `s.skip(n).len() + n === s.len() && s.skip(n)[i] === s[n + i]`, given `h: @(n + i < s.len())` |
| `Seq::skip_past(s, n, h)` | `s.skip(n) === Seq::empty()`, given `h: @(n >= s.len())` |
| `Seq::concat_len(s, t)` | `s.concat(t).len() === s.len() + t.len()` |
| `Seq::concat_left(s, t, i, h)` | `s.concat(t).len() === s.len() + t.len() && s.concat(t)[i] === s[i]`, given `h: @(i < s.len())` |
| `Seq::concat_right(s, t, i, h)` | `s.concat(t).len() === s.len() + t.len() && s.concat(t)[s.len() + i] === t[i]`, given `h: @(i < t.len())` |
| `Seq::ext(s, t, len, each)` | `s === t`, given `len: @(s.len() === t.len())` and `each: @(forall \|i: Nat\| i < s.len() ==> s[i] === t[i])` |

```
logic fn grows(s: Seq<Int>, x: Int) -> @(s.push(x).len() === s.len() + 1) {
    Seq::push_len(s, x)                                    // accept: a lemma of the library
}
logic fn peek(s: Seq<Int>) -> Nat { s.rep.len() }          // reject: the field is private
```

r[logic.seq.index]
`s[i]` in logical code is `Seq::at(s, i, h)` with `h` a proof of
`i < s.len()`. Written `s[i]`, the proof is a hole at the position of the
index. The facts at that position are those of the enclosing code, proof
parameters included, and in addition: on the right of `p ==> q` or
`p && q`, `p`; on the right of `p || q`, `!p`; in an arm of a logical
`match`, the arm's constructor equation; in a `gives` entry, the `needs`
entries and the earlier `gives` entries. The left of a connective receives
nothing from its right. The body of a quantifier adds nothing about its
bound variables. An index whose bound is not found is an error.

```
logic fn all_zero(s: Seq<Int>) -> Prop {
    forall |i: Nat| i < s.len() ==> s[i] === 0             // accept: the antecedent bounds i
}
logic fn zero_at(s: Seq<Int>, i: Nat) -> Prop { i < s.len() && s[i] === 0 }   // accept
logic fn at_zero(s: Seq<Int>, i: Nat) -> Prop { s[i] === 0 && i < s.len() }   // reject: the bound comes too late
logic fn third_is_zero(s: Seq<Int>) -> Prop { s[2] === 0 }                    // reject: nothing bounds 2
```

## Named logical constants

r[logic.const]
`logic const NAME: T = term;` is an item that names a value of the logical
type `T`. `term` is a pure logical term: it may call pure logic fns and
name logical constants, and no constant's term reaches the constant itself.
The value is required. The constant is a pure logical term and may appear
wherever one may.

```
logic const ORIGIN: Int = 0;                               // accept
logic const WIDTH: u32 = 3u32;                             // reject: `u32` is not a logical type
logic const SOME: Int;                                     // reject: no value
```

r[logic.const.arg]
A logical constant of an opaque type may be written as a logical type
argument ([types.param.logical](02-types.md)). Two logical type arguments
that are constants are equal exactly when they name the same declaration.
No proof is sought to compare them, and a proof that the two constants are
equal terms does not make the types equal.

```
logic const A: AllocId = ..;
logic const B: AllocId = ..;
fn keep(v: Vec<A, u8>) -> Vec<A, u8> { v }                 // accept
fn swap(v: Vec<A, u8>) -> Vec<B, u8> { v }                 // reject: `A` and `B` are different constants
```

r[logic.const.opaque]
A logical constant is known by its type and not by its value. For
[chapter 22](22-logical-unfolding.md) it is a free pure logic fn of no
arguments: `unfold!(NAME)` proves `NAME === term`, and may be written where
`logic.unfold.helpers` allows that function to be opened.

## `Vec`

r[mem.vec.model]
`Vec<a, T>` implements `Model`, and its model is `Seq<ModelOf<T>>`: element
`i` is the model of the value in cell `i` of its initialized range. The
contract of each method is stated over that model, with `m` for
`model(self)` on entry and `m'` for `model(final(self))`. No method aborts:
one that may allocate returns a `Result`, and `push` returns the value it
was given when it fails.

| Method | Needs | Gives |
|---|---|---|
| `Vec::new() -> (v: Self)` | | `model(v) === Seq::empty()` |
| `len(&self) -> (n: usize)` | | `n === m.len()` |
| `is_empty(&self) -> (r: bool)` | | `r <==> m.len() === 0` |
| `capacity(&self) -> (n: usize)` | | `n === Self::cap(self)`, `n >= m.len()` |
| `get(&self, i: usize) -> (e: &T)` | `i < m.len()` | `model(e) === m[i]` |
| `get_mut(&mut self, i: usize) -> (e: &mut T)` | `i < m.len()` | `model(e) === m[i]`, `m' === m.update(i, model(final(e)))` |
| `push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> (r: Result<(), T>)` | `&A::Needs` | `Ok(_)`: `m' === m.push(model(x))`. `Err(y)`: `m' === m` and `snap(y) === snap(x)` |
| `pop(&mut self) -> (r: Option<T>)` | | `Some(x)`: `m' === m.pop()` and `m'.push(model(x)) === m`. `None`: `m.len() === 0` and `m' === m` |
| `reserve<A: Allocator<a>>(&mut self, alloc: &mut A, extra: usize) -> (r: Result<(), ()>)` | `&A::Needs` | `m' === m`; `Ok(_)`: `Self::cap(final(self)) >= m.len() + extra` |
| `clear(&mut self)`, where `T: Discard` | | `m' === Seq::empty()` |
| `deinit<A: Allocator<a>>(self, alloc: &mut A)` | `m.len() === 0` | |

```
fn first<a: AllocId>(v: &Vec<a, u32>) -> (r: u32)
    needs(@(model(v).len() > 0))
    gives(@(r === model(v)[0]))
{
    let e = &v.get(0usize);                                // accept: 0 < model(v).len() is a fact
    e
}
```

## Revisions to existing rules

| Rule | Revision |
|---|---|
| `mod.std.builtin` | `Seq` leaves the list of names declared by the specification and not by source. The snapshot of an array or slice ([types.logical.snapshot](02-types.md)) is the `Seq` that `std::logical` declares |
| `types.param.logical` | "A named constant" is a logical constant of `logic.const` |
| `logic.unfold.application` | The operand of `unfold!` may also be the name of a logical constant |
| `mem.containers` | The container is named `Vec<a, T>` (RFC 0003), and its methods have the contracts of `mem.vec.model` |

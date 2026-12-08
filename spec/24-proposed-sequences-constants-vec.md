# 24. Proposed: sequences, named logical constants and `Vec` (RFC 0020)

**Every rule in this chapter is proposed by
[RFC 0020](../design/rfcs/0020-sequences-constants-vec.md). None is
accepted and none is implemented.** If the RFC is accepted, the rules on
sequences and logical constants move to chapter 5, those on `Vec` to
chapter 9, and the revision at the end of this chapter applies. The rules
on `Vec` depend on RFC 0003.

## Sequences

r[logic.seq]
`Seq<A>`, for a logical type `A`, is declared by the source of
`std::logical`. Its values are the finite sequences of values of `A`. Its
representation is private to that module: outside it a sequence is not
matched on and no constructor of it is named. Each of its functions is a
pure `logic fn` with a body and each of its lemmas is a `logic fn` whose
proof the library gives; none is trusted. The functions are `empty`,
`push`, `len`, `at`, `update`, `take`, `skip` and `concat`, with the
meanings [RFC 0020](../design/rfcs/0020-sequences-constants-vec.md#sequences)
tabulates.

```
logic fn grows(s: Seq<Int>, x: Int) -> @(s.push(x).len() === s.len() + 1) {
    Seq::push_len(s, x)                                    // accept: a lemma of the library
}
```

r[logic.seq.index]
`s[i]` in logical code is `Seq::at(s, i, h)` with `h` a proof of
`i < s.len()`. Written `s[i]`, the proof is a hole at the position of the
index. The facts at that position are those of the enclosing code and, in
addition: on the right of `p ==> q` or `p && q`, `p`; on the right of
`p || q`, `!p`; in an arm of a logical `match`, the arm's constructor
equation; in a `gives` entry, the `needs` entries and the earlier `gives`
entries. The body of a quantifier adds nothing about its bound variables.
An index whose bound is not found is an error.

```
logic fn same_head(s: Seq<Int>, t: Seq<Int>, n: @(s.len() > 0 && t === s))
    -> @(s[0] === s[0]) { _ }                              // accept: 0 < s.len() is a fact

logic fn all_zero(s: Seq<Int>) -> Prop {
    forall |i: Nat| i < s.len() ==> s[i] === 0             // accept: the antecedent bounds i
}

logic fn third_is_zero(s: Seq<Int>) -> Prop { s[2] === 0 } // reject: logic.seq.index
```

r[logic.seq.total]
`update`, `take` and `skip` are total. `s.update(i, x)` is `s` where
`i >= s.len()`. `s.take(n)` is `s` where `n >= s.len()`. `s.skip(n)` is
empty where `n >= s.len()`.

## Named logical constants

r[logic.const]
`logic const NAME: T = term;` is an item that names a value of the logical
type `T`. `term` is a pure logical term: it may call pure logic fns and
name logical constants, and no constant's term reaches the constant itself.
The value is required. The constant is a term of the logic. It may appear
wherever a pure logical term may, and it does not appear in a runtime
expression; it has no storage.

```
logic const ORIGIN: Int = 0;                               // accept
logic const WIDTH: u32 = 3u32;                             // reject: `u32` is not a logical type
logic const SOME: Int;                                     // reject: no value
fn f() -> u32 { let x = ORIGIN; 0u32 }                     // reject: a logical constant at run time
```

r[logic.const.arg]
A logical constant of an opaque type may be written as a logical type
argument ([types.param.logical](02-types.md)). Two logical type arguments
that are constants are equal exactly when they name the same declaration.
No proof is sought to compare them.

```
logic const A: AllocId = ..;
logic const B: AllocId = ..;
fn keep(v: Vec<A, u8>) -> Vec<A, u8> { v }                 // accept
fn swap(v: Vec<A, u8>) -> Vec<B, u8> { v }                 // reject: `A` and `B` are different constants
```

r[logic.const.opaque]
Outside the module that declares it, a logical constant is known by its
type alone. Inside that module `unfold!(NAME)` proves `NAME === term`,
under the rules of [chapter 22](22-logical-unfolding.md) for a free logic
fn.

## `Vec`

r[mem.vec.model]
`Vec<a, T>` implements `Model` where `T` does, and its model is
`Seq<ModelOf<T>>`: element `i` is the model of the value in cell `i` of its
initialized range, and the model's length is the vector's length. The
contract of each method of `Vec` is stated over that model, as
[RFC 0020](../design/rfcs/0020-sequences-constants-vec.md#vec) tabulates.

```
fn last_pushed<a: AllocId, A: Allocator<a>>(v: &mut Vec<a, u32>, alloc: &mut A) -> u32
    needs(&A::Needs)
{
    match v.push(alloc, 7u32) {
        Ok(_) => *v.get(v.len() - 1),                      // accept: the model is the old one with 7 pushed
        Err(x) => x,
    }
}
```

r[mem.vec.failure]
No method of `Vec` aborts. A method that may allocate returns a `Result`,
and `push` returns the value it was given when it fails, equal to its
argument, leaving the vector unchanged.

## Revisions to existing rules

| Rule | Revision |
|---|---|
| `mod.std.builtin` | `Seq` leaves the list of names declared by the specification and not by source. The snapshot of an array or slice ([types.logical.snapshot](02-types.md)) is the `Seq` that `std::logical` declares |
| `types.param.logical` | "A named constant" is a logical constant of `logic.const` |
| `mem.containers` | The container is named `Vec<a, T>` (RFC 0003), and its methods have the contracts of `mem.vec.model` |

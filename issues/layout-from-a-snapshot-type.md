# A type's layout is looked up by its snapshot type

- **Kind:** soundness
- **Status:** open
- **Blocks:** merging the build of the Heap, `Box` and `Vec`
- **Rules:** `mach.value`, `mach.value.size`

## What is accepted

`mach.value` makes a type's layout a function of its snapshot type:
"Runtime types with the same snapshot type have the same layout." That is
false. `Snap<u32>` and `u32` both have the snapshot type of `u32`, but a
`Snap` has no bytes.

The build of RFC 0082 on a branch follows the rule, and accepts this
program:

```proverb
use foundation::logical::Snap;
use foundation::mem::size_of;

fn main() -> u32 {
    let ghost = size_of<Snap<u32>>();
    let real = size_of<u32>();
    let same: @(ghost === real) = _;
    if ghost == real { 7 } else { 9 }
}
```

It exits with 9, so `same` is a proof of a false statement, from which
anything can be proved.

The same false equation is proved for types that hold a `Snap`:

- `(u32, Snap<u32>)` and `(u32, u32)`;
- `P<Snap<u32>>` and `P<u32>`, for a struct `P<T>` with a field of type `T`;
- in a generic function that compares `size_of<T>()` with
  `size_of<Snap<T>>()`, for every `T`.

## Impact

The size of a cell decides how much memory an allocation needs and where
the next element of a run is, so the Heap's books rest on it. Nothing on
the main branch is affected: its library has no `size_of`.

## What an answer must do

- Make the equation unprovable in the four programs above, each of which
  becomes a rejected example of `mach.value`.
- Keep what is true: a cell's layout does not depend on the value in it,
  and `layout_size<T>()` can be used in proofs for a generic `T`.
- Say whether distinct types whose layout is the same on a target, such as
  `usize` and `u64`, can be proved to have the same size.

One candidate looks the layout up by the type itself, and gives each
generic parameter a hidden logical value that says which type it is.
Another keeps the rule and forbids `Snap` inside types that exist at run
time, which would reject types the library already returns.

## Log

### 2026-12-23, review of RFC 0107
Found by a reviewer of RFC 0107 and reproduced on the build's branch. The
rule is from RFC 0082, and RFC 0107 does not depend on how it is answered.

### 2026-12-23, the owner's answer
Proofs compute the size and alignment of every type without type
parameters, and a type parameter's layout is a logical value of its own.
Distinct types have provably equal sizes where their sizes are equal, so
`usize` and `u64` do on a 64-bit target.
[RFC 0112](../design/rfcs/0112-sizes-known-to-proofs.md) has the rule and
the rejected examples. This issue closes when it is accepted.

# RFC 0222: An array of one variant, for types that are not `Copy`

- **Status:** accepted
- **Issue:** issues/repeated-variants.md
- **Supersedes:** none

## Summary

`[None; N]` and `[Slot::Uninit; N]` are accepted for every element type and every
length. Today `[e; N]` needs an `e` whose type is `Copy`. The exception is for a
variant without fields: each element is made new, so nothing is copied. The core
gets one more form of array value, which both checkers check once, whatever the
length is. Proof search also learns that an element of `[v; N]` is `v`, for an index
and an `N` that are not known. Accepting this RFC authorizes both in the compiler and
in the Lean model.

RFC 0216 already promises `[Slot::Uninit; N]` (`partial.slot.repeat`). This RFC says
how the core does it, and does the same for enums. Nothing of it is built. What
today's compiler does was measured and is under Motivation.

## Motivation

```proverb-loose
fn empty<T, const N: usize>() -> [Option<T>; N] {
    [None; N]
}

fn unfilled<T, const N: usize>() -> [Slot<T>; N] {
    [Slot::Uninit; N]
}
```

A hash table, a queue of fixed size and any other container with its elements in
an array start like this. Both functions are refused with P0225, "a repeated value
must be Copy", and so is `[None; 4]` of a type that is not `Copy`. There is no other
way to write either function for an `N` that is a parameter. A table that is a
`static mut` and starts empty is refused in the same way.

A container also has to prove its invariant about these elements, for each index. That
fails today, also where the element is `Copy`:

```proverb-loose
fn at<const N: usize>(i: usize, h: @(i < N)) {
    let a: [u32; N] = [0; N];
    prove!(a[i] === 0);          // refused, P0312
}
```

For a literal length the compiler could write out each element. A build of RFC 0216
does that for `Slot::Uninit`: 4,096 elements take 0.3 seconds to check and 65,536
take 40.

## Design

`[e; N]` where `e` is written as a variant without fields is accepted for every
type. It means the same as the variant written `N` times. What `e` is written as counts
after names are resolved: `Self::Empty`, a type alias, parentheses around it, and
`Q::A()` for a variant declared `A()` are all the variant.

| Program | Verdict |
|---|---|
| `[None; N]`, `[Slot::Uninit; N]`, for any type and any `N` | accepted |
| `static mut TABLE: [Cell; 1024] = [Cell::Empty; 1024];` | accepted |
| `[Some(3u32); N]`, whose type is `Copy` | accepted, as today |
| `[x; 1]`, for any type, also with a constant whose value is 1 | accepted, as today: `x` is moved into the one element |
| `[Some(name); 2]`, where `name` is not `Copy` | refused: `Option<Name>` is not `Copy` |
| `let x: Option<Name> = None; [x; 2]` | refused: `x` is a value that exists, and it would be copied |
| `[Gate::Open(p); 2]`, where `p` is a permission | refused: a permission that is erased is still one permission |

The rule looks at how `e` is written, and not at what it is known to hold. So it
needs no proof, and a change elsewhere can't make it stop working.

In a static or a constant the same rule holds. A use of a constant whose value is such
an array is that array (RFC 0210), so it is made new at each use.

### What proofs know of the elements

In proofs the array is `replicate(N, V)`, as `[v; N]` is for a `Copy` element. Today
`_` finds `a[i] === v` only where both `i` and `N` are numbers. With this RFC it
finds it for each `i` in bounds and for any `N`, and for each `v`, not only for
variants. That covers `forall |i: usize| i < N ==> a[i] === None`, from which a
container starts its invariant.

The fact is a theorem, proved once by induction on `N` in the Lean model and exported
with the other list lemmas. The kernel checks its proof as it checks theirs, so nothing
new is trusted, and the core rules do not change for it. Search uses the theorem where
it meets an element of a repeated list.

This part was tried on today's compiler. The programs above are accepted, a wrong value is
refused, and a proof takes as long for 262,144 elements as for 300. The time to check
other programs did not change measurably: 5.83 and 5.86 seconds for a sixth of the
test programs, and the same within 4% for five programs with many array proofs.

After a write at an index that is not known, such as `a[j] = 9`, the elements are those of
a written list. Finding `a[i] === v` for `i != j` then needs a case split, which this
RFC does not add.

### What runs

At run time an array of a union's variant without fields writes nothing. An array of
an enum's variant writes what marks the variant for each element, which backends do
with one loop or one `memset`.

### Why it is sound

A value whose type is not `Copy` must not come to exist twice, since it may own
something. A variant without fields owns nothing and is made from nothing: a program
can already write it as often as it likes. The core form has no operand, so there is
no value that it could copy. The variants that could carry something, also an erased
proof or permission, have a field, and the form refuses them.

An array of a type that must be used up, such as `[Option<Pass>; N]`, is under the
same rules as one whose elements were written out: it can't be dropped. An enum with its own
`Drop` runs it once for each element, and each element was made.

## Rules

| Rule | Examples |
|---|---|
| `types.array.repeat` | `litmus/types-array/repeat-once.accept.prvb`, `litmus/types-array/repeat-variant-in-static.accept.prvb`, `litmus/types-array/repeat-none-linear.accept.prvb`, `litmus/types-array/repeat-variant-with-drop.accept.prvb`, `litmus/types-array/repeat-none-linear-dropped.reject.prvb`, `litmus/types-array/repeat-none-any-type.accept.prvb`, `litmus/types-array/repeat-union-variant.accept.prvb`, `litmus/types-array/repeat-variant-with-a-value.reject.prvb`, `litmus/types-array/repeat-variable-that-is-none.reject.prvb`, `litmus/types-array/repeat-variant-with-a-permission.reject.prvb` |
| `logic.index.list.repeated` | `litmus/types-array/repeated-element-any-index.accept.prvb`, `litmus/types-array/repeated-element-other-value.reject.prvb` |
| `core.check.array.variant` | `litmus/types-array/repeat-none-linear.accept.prvb`, `litmus/types-array/repeat-variant-with-drop.accept.prvb`, `litmus/types-array/repeat-variant-in-static.accept.prvb`, `litmus/types-array/repeat-none-linear-dropped.reject.prvb`, `litmus/types-array/repeat-none-any-type.accept.prvb`, `litmus/types-array/repeat-union-variant.accept.prvb`, `litmus/types-array/repeat-variant-with-a-value.reject.prvb`, `litmus/types-array/repeat-variant-with-a-permission.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `[e; N]` is accepted for more element types |
| Contracts, logic and proofs | The value is `replicate(N, V)`, which exists. `_` proves `a[i] === v` for `[v; N]` at any index in bounds |
| Ownership and permissions | None: no value is used twice |
| Erasure and runtime behavior | One array value instead of `N` elements. For a union it writes nothing |
| Modules, compilation and caching | The core format has one more array value |
| C interoperability | None |
| Diagnostics | None: a repeated value that is refused is P0225, as today |
| Trust model and Lean model | The core checker and the Lean model each get one rule. The list theorem is checked by the kernel. No new row in the trust model |

## Alternatives

- **A builder that calls a constructor for each element.** It also covers
  `[T::uninit(); N]`, which RFC 0216 promises and this RFC does not. The rule is
  larger, since it has to say what such calls may do. `[T::uninit(); N]` can come
  later, also as a loop in std.
- **Write out each element.** The core does not change. It can't work where `N` is
  a parameter, and large arrays take long to check.
- **For unions only,** as RFC 0216 needs. The rule for enums is the same one, and
  `[None; N]` is the more common program.
- **Any constant expression,** as Rust has with `[const { None }; N]`. Which
  constants own nothing would then have to be decided. It can be added later.

## Prior art

Rust accepts `[None; N]` for a type that is not `Copy` only through a constant:
`[const { None }; N]`, which evaluates the constant for each element. C leaves an
array without an initializer unwritten, and does not say so in its type.

## Unresolved questions

A variant inside another value, such as `[[None; 4]; 8]` or `[(None, None); 8]`, is
not covered. It can be added in the same way when a program needs it, and blocks
nothing. The same goes for a struct without fields, `[Unit {}; 2]`, whose type is not
`Copy`.

An enum that is itself a permission, `#[derive(Phantom)] enum P { A }`, is under the core
rule, and `[P::A; n]` is an array with nothing in it at run time. The compiler has no
arrays of such types yet, also not written out, and this RFC does not add them.

The build is a pull request of its own: the Lean model with accepted and rejected
programs first, then the core checker, elaboration and erasure. The examples above
run in CI, and the generated code for `[Slot::Uninit; N]` is checked to write
nothing.

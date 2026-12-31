# RFC 0222: An array of one variant, for types that are not `Copy`

- **Status:** draft
- **Issue:** issues/repeated-variants.md
- **Supersedes:** none

## Summary

`[None; N]` and `[Slot::Uninit; N]` are accepted for every element type and every
length. Today `[e; N]` needs an `e` whose type is `Copy`. The exception is for a
variant without fields: each element is made new, so nothing is copied. The core
gets one more form of array value, which both checkers check once, whatever the
length is. Accepting this RFC authorizes that form in the compiler and in the Lean
model.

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
an array start like this. Both functions are refused with P0907, an error of the
core checker that users should never see. `[None; 4]` of a type that is not `Copy`
is refused in the same way, and there is no other way to write either function for
an `N` that is a parameter.

For a literal length the compiler could write out each element. A build of RFC 0216
does that for `Slot::Uninit`: 4,096 elements take 0.3 seconds to check and 65,536
take 40.

## Design

`[e; N]` where `e` is written as a variant without fields is accepted for every
type. It means the same as the variant written `N` times.

| Program | Verdict |
|---|---|
| `[None; N]`, `[Slot::Uninit; N]`, for any type and any `N` | accepted |
| `[Some(3u32); N]`, whose type is `Copy` | accepted, as today |
| `[Some(name); 2]`, where `name` is not `Copy` | refused: `Option<Name>` is not `Copy` |
| `let x: Option<Name> = None; [x; 2]` | refused: `x` is a value that exists, and it would be copied |
| `[Gate::Open(p); 2]`, where `p` is a permission | refused: a permission that is erased is still one permission |

The rule looks at how `e` is written, and not at what it is known to hold. So it
needs no proof, and a change elsewhere can't make it stop working.

In proofs the array is `replicate(N, V)`, as it is for a `Copy` element. So
`a[i] === None` holds for each `i` in bounds, and the cost of such a proof does not
grow with `N`.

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
same rules as one whose elements were written out.

## Rules

| Rule | Examples |
|---|---|
| `types.array.repeat` | `litmus/types-array/repeat-none-any-type.accept.prvb`, `litmus/types-array/repeat-union-variant.accept.prvb`, `litmus/types-array/repeat-variant-with-a-value.reject.prvb`, `litmus/types-array/repeat-variable-that-is-none.reject.prvb`, `litmus/types-array/repeat-variant-with-a-permission.reject.prvb` |
| `core.check.array.variant` | `litmus/types-array/repeat-none-any-type.accept.prvb`, `litmus/types-array/repeat-union-variant.accept.prvb`, `litmus/types-array/repeat-variant-with-a-value.reject.prvb`, `litmus/types-array/repeat-variant-with-a-permission.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `[e; N]` is accepted for more element types |
| Contracts, logic and proofs | None: the value is `replicate(N, V)`, which exists |
| Ownership and permissions | None: no value is used twice |
| Erasure and runtime behavior | One array value instead of `N` elements. For a union it writes nothing |
| Modules, compilation and caching | The core format has one more array value |
| C interoperability | None |
| Diagnostics | A repeated value that is not `Copy` is an ordinary error, P0310, and no longer P0907 |
| Trust model and Lean model | The core checker and the Lean model each get one rule. No new row in the trust model |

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
nothing.

The build is a pull request of its own: the Lean model with accepted and rejected
programs first, then the core checker, elaboration and erasure. The examples above
run in CI, and the generated code for `[Slot::Uninit; N]` is checked to write
nothing.

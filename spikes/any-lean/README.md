# Spike: a Lean model of trait values (RFC 0012)

## Question

Do the typing rules proposed in [RFC 0012](../../design/rfcs/0012-trait-values.md)
and [spec/23-trait-values.md](../../spec/23-trait-values.md) do what they
claim? In particular:

1. Construction, destructuring and the escape check: does a well-typed program
   run without getting stuck, and does a hidden type never leave its scope?
2. `gen.any.prebuilt`: is a witness that passes the rule at a generic declaration
   still a valid witness after every instantiation the closed class `Prebuilt`
   admits? And is every dictionary a trait value needs then either a constant or
   one another trait value already refers to?
3. `gen.any.keys`: does a trait value only ever depend on `using` keys its type
   mentions, including when a destructured type is hidden again or upcast?
4. `gen.any.layout` / `gen.any.layout.marker`: when every `LayoutIndependent`
   marker is checked against its declaration's fields, is the size of the body
   independent of the hidden type?

## What was tried

A standalone Lake package on Lean 4.36.0 with no dependencies. It does not
import or change `lean/`, and nothing depends on it. Build with
`lake build` in this directory.

| File | Models | Main results |
|---|---|---|
| `AnyLean/Exist.lean` | A small calculus: `nat`, `bool`, `Ptr`, one-binder `any`, `Show`. Locally nameless body; destructured types are skolems `sk i`. Type-passing evaluator. | `sound`: a well-typed expression evaluates to a value of its type, with skolems substituted by the types the run supplies. `closed_program_runs`. `escape_rejected`: `let Any::<T>(x) = d; x` has no type. |
| `AnyLean/Gen.lean` | Types the generic checker sees: parameters, destructured types, keys, `Ptr`, `Pair`. | How `HasP` / `HasS` / `HasK` behave under instantiation. |
| `AnyLean/Prebuilt.lean` | The witness rule and the closed class, checked at instantiation. | `witness_subst`, `prebuilt_subst`, `keys_subst` (the keys check at a generic declaration survives instantiation), `mono_witness` (fully instantiated, every witness is an exact destructured type or needs only constant dictionaries). |
| `AnyLean/Keys.lean` | Runtime trait values as (static type, hidden type), with the invariant *the hidden type's keys ⊆ the static type's keys*. | `construct_inv` (construction and re-hiding preserve the invariant), `block_end` (when `using k` ends, a value whose type does not mention `k` does not depend on it), `upcast_dropping_key_rejected`. |
| `AnyLean/Layout.lean` | Declarations with fields, `Ptr`, erased fields and markers. Sizes computed with fuel. | `size_indep`, `body_layout_independent`, `marker_sound`. `Vec`, `Handle` and a `Wrap<T> { v: Vec<T> }` check; a false marker on `Inline<T> { x: T }` is rejected. |

Every counterexample to an earlier draft that the reviews found is a theorem here:

- `old_class_breaks_witness`: with an open marker class, `fn wrap<T: Prebuilt>(x: Pair<T>)`
  called with a destructured `T` produces the witness `Pair<T>`. Its
  dictionary would have to be built at run time. This is the case `generic-pair-around-hidden.reject`.
- `keyed_argument_breaks_keys`: a class that admits keys lets `fn hide<T: Show>(x: T)`
  pass the keys check at the declaration and fail it at `T = Keep<k>`. This is the case `generic-wrapper-hides-key.reject`.
- `old_rule_loses_key`: the first draft treated an exact destructured type as
  having no dependencies, so upcasting `AnyBoth<Needs = Alive(k)>` to `AnyShow`
  hid a value that depends on `k`. This is the case `upcast-drops-key.reject`.
- In `Layout.lean`, an unchecked marker on `Inline<T>` lets one trait value type
  hold values of 1 word and of 3 words.

There is no `sorry`. The axioms used are `propext`, `Quot.sound` and, in
`Layout.lean`, `Classical.choice`.

## Answer

Yes, for the parts modelled. The four rules hold in the forms now in the spec.
The model found no new problem. It confirms the three fixes made after review:
the closed `Prebuilt` class, keys taken from the source type on a re-hide, and
the checked marker. Each of the earlier forms is refuted by a concrete counterexample.

## Limits

These parts are not modelled. A result above says nothing about them.

- **Not modelled:**
  - permissions, holds and `Held` (decision 13 is still open);
  - snapshots, models and facts (`gen.any.model`, the fact part of `gen.any.scope`);
  - logical binders, `using` blocks as scopes, and linearity.
- **Simplified:**
  - The calculus has one binder per trait value, one trait (`Show`) and no
    associated types.
  - `Gen.lean` has no trait value type inside generic types. Its key set stands
    in for the whole type.
  - Declarations in `Layout.lean` take exactly two parameters.
- **Not proved:**
  - Compilation strategies (dictionaries vs specialization) are only reflected as
    the constant-dictionary property of `mono_witness`. Agreement between the
    two compilations is not proved.
  - The models are separate. No theorem joins `Exist`'s evaluator to `Keys` or `Layout`.

If these rules are accepted, the core parts belong in the `lean/` corpus. They
would be rewritten there under a task, not imported from here.

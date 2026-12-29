# How should Proverb express the size requirements of a generic place?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner decision on 2026-12-29, RFC 0191
- **Blocks:** generalizing the borrow-only decision beyond trait views
- **Rules:** `types.static`, `types.slice`, `types.param.type`, `core.ctx.unsized`

## Question

The owner [allowed borrow-only trait arguments](../design/decisions/borrow-only-trait-arguments.md)
and kept by-value generics sized. Should the general rule infer that a
parameter can name an unsized place from its uses, or should a declaration
state that explicitly?

A slice has a fixed extent for the duration of a loan. A mode such as
`&[T]` identifies an existing place. Nothing owns a new slice value.
The existing conversion traits use `AsRef<[T]>` and `AsMut<[T]>` in this
way. `Borrow<[T]>` also observes the contents in logic. This is the
exception needed to the general restriction in
[chapter 52](../spec/52-proposed-static-data.md).

## Options

1. Determine the requirement from use. A borrow or a model observation
   needs no fixed layout. A consuming parameter, owned result or stored
   field requires a sized argument. This makes the public bound depend
   on the uses the declaration permits, including supertraits.
2. State the requirement in the interface. Keep ordinary parameters
   sized by default and allow an explicit opt-out for place parameters.
   Check every member against the declared capability. This makes the
   guarantee visible to callers and preserves separate checking.

The second option is recommended. Either choice requires checking
transitive uses, including passing the argument to a generic function
that moves or replaces its value. A mutable borrow alone must never
authorize exchanging differently sized slices. A consuming mode for
a dynamically sized place would separately need move, storage,
destruction and partial-consumption rules.

## Log

### 2026-12-27

The owner confirmed the borrow-only case and asked whether the same
principle could explain the distinction between lending and consuming
a slice. The spelling and generalization remain open. RFC 0176 governs
the extent of a live loan independently of that choice.

### 2026-12-29

The owner chose explicit `?Sized` with sized defaults for parameters,
`Self` and associated types. A generic default could exchange two slice
descriptors and contradict the caller's fixed-length guarantee. The
[review of #949](https://github.com/nikhilgarg28/proverb/pull/949#issuecomment-8185217162)
shows the counterexample. [RFC 0191](../design/rfcs/0191-unsized-places.md)
records the change. Implementation tracking remains in #948.

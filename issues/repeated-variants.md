# An array of one variant, for types that are not `Copy`

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0222, accepted 2026-12-31
- **Blocks:** `[Slot::Uninit; N]` for an `N` that is a parameter (RFC 0216), `[None; N]`
- **Rules:** `types.array.repeat`, `logic.index.list.repeated`, `core.check.array.variant`

## Question

Should `[V; N]`, where `V` is a variant without fields of an enum or a union, be
accepted for types that are not `Copy`, as
[RFC 0222](../design/rfcs/0222-repeated-variants.md) says?

## Options

1. Yes, with one new form of array value in the core (recommended). It is checked
   once, whatever `N` is.
2. Add a builder that calls a constructor for each element. It covers
   `[T::uninit(); N]` too, but the rule is larger.
3. Keep today's rule. RFC 0216 then has to promise less.

## Log

### 2026-12-31, project thread on `Partible` and partial values

Asked for unions, with the three options above. Nikhil agreed to the recommended
one, and asked for the same on `Option`: "Your two questions on slots make sense. I
think we do similar on option too?". The text of the RFC is not accepted yet.

### 2026-12-31, first review

An independent review found the core rule sound, and four gaps in the text: `[x; 1]`
was left out, a proof about an element at an index that is not known fails today,
statics were not mentioned, and an error code was out of date. The text now covers
all four. The proof at any index was tried on the compiler and is part of the
RFC (`logic.index.list.repeated`).

### 2026-12-31, accepted

A second look by the same reviewer found nothing left to change. Nikhil accepted the
RFC ("yep", to "Do you accept RFC 0222, so that I can build both parts?").

### 2026-12-31, review of the build

`[Self::Empty; N]`, and `[S::Uninit; N]` where `S` is a type alias, are accepted by
the RFC but still P0300. A variant named in either way can't be used as a value
anywhere yet. When that works, `is_fieldless_variant` in the type checker, and
`fieldlessVariant` in the Lean model, must learn both forms.

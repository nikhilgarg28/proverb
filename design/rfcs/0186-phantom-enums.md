# RFC 0186: Tags of Phantom enums

- **Status:** accepted
- **Issue:** issues/phantom-enum-tag.md
- **Supersedes:** none

## Summary

The owner confirmed the enum portion of provisional D127 on 2026-12-29.
[Chapter 80](../../spec/80-proposed-permissions-as-structs.md) sets the
derive conditions. [Chapter 82](../../spec/82-proposed-machine-model.md)
applies the zero-byte layout before calculating any runtime tag.

## Motivation

`enum Bit { Off, On }` has no fields. A match can still return different
integers for its two variants. If both variants have the same erased
representation, no runtime test can implement that match.

## Design

A runtime enum that requests `Phantom` qualifies exactly when it has at
most one variant, all its fields are Phantom and it has no explicit
representation. An empty enum has no value. A match on an inhabited
one-variant Phantom enum already knows the variant. Both layouts have
size zero and alignment one, with no tag.

An unmarked runtime enum keeps its ordinary layout. Logical types,
including logical enums, remain Phantom by the logical-type rule. This
decision concerns representation. Ownership, construction and cleanup
remain subject to the ordinary checks.

## Rules

| Rule | Examples |
|---|---|
| `types.class.phantom` | `litmus/perm-struct/phantom-enum-empty.accept.prvb`, `litmus/perm-struct/phantom-enum-one.accept.prvb`, `litmus/perm-struct/phantom-enum-two.reject.prvb`, `litmus/perm-struct/phantom-enum-repr.reject.prvb`, `litmus/perm-struct/phantom-enum-payload.reject.prvb` |
| `types.enum` | `litmus/perm-struct/phantom-enum-one.accept.prvb`, `litmus/perm-struct/phantom-enum-two.reject.prvb` |
| `mach.value.size` | `litmus/perm-struct/phantom-enum-empty.accept.prvb`, `litmus/perm-struct/phantom-enum-repr.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Check variant count, fields and explicit representation together at the declaration. |
| Contracts, logic and proofs | Logical enums keep all their variants in proofs. |
| Ownership and permissions | Linear obligations survive tag erasure. |
| Erasure and runtime behavior | No bytes, alignment one and no discriminant read. |
| Modules, compilation and caching | Use the same declaration facts for imported types. |
| C interoperability | No explicit representation may be discarded. Extern eligibility remains a separate check. |
| Diagnostics | A failed derive is a runtime part error, P0264. |
| Trust model and Lean model | No new trust. The representation decision must agree with classification. |

## Alternatives

Keeping a tag on every runtime enum would forbid an unambiguous single
variant. Considering only the fields would erase the distinguishing
information in Bit.

## Prior art

The [Rust reference on enum layout](https://doc.rust-lang.org/reference/type-layout.html#the-repr-attribute)
distinguishes explicit representations from the default. Proverb makes
the opt-in marker's zero-byte guarantee explicit.

## Unresolved questions

None for this decision. Check the derive and layout jointly in Lean,
then compare both implementations in the correspondence passes. The
examples state the expected behavior.

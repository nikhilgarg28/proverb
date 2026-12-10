# Module specs

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and implementation of RFC 0051
- **Rules:** `mod.spec`, `mod.spec.syntax`, `mod.spec.items`, `mod.spec.final`, `mod.spec.restate`, `mod.spec.fields`, `mod.spec.private`, `mod.spec.complete`

## Question

Adopt [RFC 0051](../design/rfcs/0051-module-specs.md): a module written as
`spec mod m` and `impl mod m`, meaning the regular module obtained by
merging them?

S1 to S8 record what the owner said in the review thread on 2026-12-10.
They are part of the proposal and are not an acceptance of it. S9 to S11
are open.

| Decision | Proposal | Alternative |
|---|---|---|
| S1: principle | The pair is a regular module with some private fields and members; spec rules only reject | Rules that change meaning by block |
| S2: spelling | `spec mod m` and `impl mod m`; `spec` a word only before `mod` | `interface mod`, which reuses the reserved former word for `trait` |
| S3: pairing | Same parent module, by simple name | Anywhere in the crate, by path |
| S4: files | Each form is inline or loads a file as `mod` does, with `#[path]`; no new convention | Inline only; or a default file for `impl mod` |
| S5: visibility | None written directly in an implementation, on items or fields | Repeated and checked |
| S6: bodies | Allowed in a spec on any function, and final | No runtime bodies in a spec; or overridable bodies |
| S7: hiding | Struct fields with `..`, and function bodies. No hidden type members, hidden constants or trait associated constants | PR #60's full set |
| S8: instances | Declared trait impls are required only for impls written in the implementation block | Every impl in the crate declared in the spec |
| S9: `unfold!` | In a spec signature it opens only a body written in a spec | Any logic function of the module, as in a regular module |
| S10: trait impls in the implementation block | For a spec type they must be declared in the spec | Allowed undeclared, as in a regular module |
| S11: attributes of an open struct | Written in the spec only, checked against the whole struct | Restated in the implementation |

## What it blocks

RFC 0051 and every build step under it. S9 to S11 block only the rule
each names (`mod.spec.final`, `mod.spec.private`, `mod.spec.fields`).

## Follow-ups not decided here

Hidden type members; hidden constants; trait associated constants; pairing
across parents; a default file for `impl mod`; expressing std's `{ .. }`
bodies as specs with no implementation.

## Log

### 2026-12-10, review thread

The proposal on PR #60 (2026-12-02, "RFC 0007: inline module interfaces")
was reviewed against the language as it stands. It has no compiler or Lean
code. The owner went through a seven-rule reduction one rule at a time,
then the dropped parts. He agreed to S1 to S8 in that thread: same parent
"for now", after asking for same-crate pairing and seeing the layout
`#[path]` gives; `spec` in place of `interface`; no visibility anywhere
directly in the implementation; bodies allowed in a spec and final, after
questioning why runtime bodies were excluded; an open struct treated as a
struct with private fields, with the ordinary structural model and
ordinary `size_of`. He asked for a sweep of every rule against S1. The
sweep found two restrictions beyond a regular module, S9 and S10, which
were put to him and are not yet answered. S11 was not discussed.

RFC 0051 was drafted from that thread. No adversarial review has been
done and nothing has been run.

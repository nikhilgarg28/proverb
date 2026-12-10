# Module specs

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance and implementation of RFC 0051
- **Rules:** `mod.spec`, `mod.spec.syntax`, `mod.spec.items`, `mod.spec.closed`, `mod.spec.final`, `mod.spec.restate`, `mod.spec.fields`, `mod.spec.private`, `mod.spec.complete`

## Question

Adopt [RFC 0051](../design/rfcs/0051-module-specs.md): a module written as
`spec mod m` and `impl mod m`, meaning the regular module obtained by
merging them?

S1 to S15 record what the owner agreed to in the review thread on
2026-12-10. They are part of the proposal and are not an acceptance of
it. S9 and S10 were put to him before the adversarial review, and S11 to
S15 come from it.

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
| S9: `unfold!` | Neither a signature nor a logic body in a spec opens a body written in the implementation | Any logic function of the module, as in a regular module; the contract callers see can then change with no spec edit |
| S10: trait impls in the implementation block | Declared in the spec unless the trait or a head type is private to the module. S8 depends on this | Allowed undeclared, as in a regular module |
| S11: attributes of an open struct | Derives and classes written in the spec only, checked against the whole struct | Restated in the implementation |
| S12: a spec does not depend on its implementation | Outside function bodies, nothing in a spec names a declaration or import of the implementation (`mod.spec.closed`). Bodies in a spec may | One scope everywhere, as agreed for imports on 2026-12-10; a spec constant could then take its value from the implementation |
| S13: incomplete modules | Checking succeeds and reports them; the package is not built, tested, run or depended on | An error at check, which removes "clients before bodies"; or allowed in dependencies |
| S14: `trusted` and `extern` | Written in the spec; an implementation cannot add them when restating | Allowed in the implementation only, hidden from the spec |
| S15: trait defaults | An implementation may not supply a trait member the spec's declared impl leaves to the default | Allowed, as in a regular module |

## What it blocks

RFC 0051 and every build step under it. S9 to S15 block only the rules
each names: `mod.spec.final` (S9), `mod.spec.private` (S10),
`mod.spec.fields` (S11), `mod.spec.closed` (S12), `mod.spec.complete`
(S13), `mod.spec.items` and `mod.spec.restate` (S14, S15).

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

### 2026-12-10, adversarial review of the first draft

A fresh reviewer read commit `a73daaab`. Findings and answers:

1. Blocker: a spec could resolve names against the implementation (a
   constant initialized from an implementation constant, a signature
   naming an implementation import, a re-export of an implementation
   item, a field of an implementation type). Answered by the new rule
   `mod.spec.closed`, S12. This narrows what the owner was told in the
   thread, that both blocks share one scope: that now holds for bodies and
   for spec imports seen by the implementation, not for spec declarations.
2. Blocker: the `unfold!` limit was avoided through a logic body in the
   spec that opens an implementation body. Answered in `mod.spec.final`:
   the limit covers logic bodies in a spec. S9 restated.
3. Facts that depend on hidden fields beyond layout (conditional
   `Discard`, finiteness, `Held`), and what a use means with no
   implementation. Answered in `mod.spec.fields` and `mod.spec.complete`;
   the Motivation claim is narrowed.
4. A package with an unproved open lemma could check clean, and the error
   for a missing item was only in the RFC. Answered in
   `mod.spec.complete`, S13.
5. Undeclared trait impls for other types, or in a child module, added
   public surface. Answered by widening `mod.spec.private`, S10.
6. Declared `impl`s: matching, associated types, inherent impls,
   overriding a default. Answered in `mod.spec.items` and
   `mod.spec.restate`, S15.
7. `trusted`, `extern`, defaults and entry names were not in the restated
   signature; result names contradicted an example. Answered in
   `mod.spec.restate`, S14. Attributes other than derives and classes are
   not compared; `#[decreases]` and `#[test]` go with the body.
8. The comparison was attributed to a rule that does not state it.
   Answered: defined in `mod.spec.restate`.
9. Grammar: `impl mod` lookahead, the wrong lexical rule revised, missing
   revisions, `..` position, std. Answered in `mod.spec.syntax`,
   `mod.spec.items` and the revision table.
10. Nesting. Answered: a spec holds no `impl mod` and no plain `mod`;
    members of an `impl` in an implementation take no visibility. Not
    answered: whether a private spec and implementation pair may be
    written directly inside an implementation. As written it may not.
11. Open structs: generics, field order, repeated attributes. Answered in
    `mod.spec.fields`. S11 still has no example with a derive.
12. to 14. The dropped list, the compile-time claim and smaller
    inconsistencies. Answered in the RFC text. No caching gain is claimed.
15. to 17. Examples: four fixed, one removed (an open enum is a parse
    error, which the paper format cannot hold together with new syntax),
    twenty added. Still missing: kind, generics and mode mismatches;
    alias and `unfold!` expansion in restating; `spec` as a type or
    module name; `..` not last; `impl mod` for a type named `mod`.

The revised text has not been re-reviewed. Nothing has been run.

### 2026-12-10, review thread, after the adversarial review

S9 to S15 were put to the owner with the recommendations in the table. He
answered "I agree". RFC 0051 is marked proposed. Its acceptance is still
open.

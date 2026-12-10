# Module specs

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0051 on 2026-12-10, with S1 to S21 as recorded below
- **Blocks:** nothing; implementation of RFC 0051 follows in build PRs
- **Rules:** `mod.spec`, `mod.spec.syntax`, `mod.spec.items`, `mod.spec.closed`, `mod.spec.final`, `mod.spec.restate`, `mod.spec.fields`, `mod.spec.private`, `mod.spec.complete`

## Question

Adopt [RFC 0051](../design/rfcs/0051-module-specs.md): a module written as
`spec mod m` and `impl mod m`, meaning the regular module obtained by
merging them?

S1 to S15 record what the owner agreed to in the review thread on
2026-12-10. They are part of the proposal and are not an acceptance of
it. S9 to S11 were put to him before the adversarial review, and S12 to
S15 come from it. The second review tightened S10, S12 and S14 after he
agreed to them; he confirmed the tightened S10 and S12 and a smaller S14
in the project chat. S16 to S19 come from the third review and revise S9,
S10, S12 and S14; he agreed to them in the project chat the same day. S20
and S21 come from the fourth review; he chose the proposal for each.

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
| S10: surface added from inside an implementation | A trait impl (unless its trait or a head type is not visible outside the module) is declared in the spec. Tightened: so is any inherent member for a spec type that is visible outside the module, wherever inside the implementation it is written. S8 depends on this | Allowed undeclared, as in a regular module |
| S11: attributes of an open struct | Derives and classes written in the spec only, checked against the whole struct | Restated in the implementation |
| S12: a spec does not depend on its implementation | Outside function bodies, nothing in a spec resolves to a declaration or import of an implementation (`mod.spec.closed`). Bodies in a spec may. Tightened: it is a rejection on the merged module's resolution, not a scoping rule, and it covers enclosing modules' implementations, paths and member lookup | One scope everywhere, as agreed for imports on 2026-12-10; a spec constant could then take its value from the implementation |
| S13: incomplete modules | Checking succeeds and reports them; the crate is not built, tested, run or depended on | An error at check, which removes "clients before bodies"; or allowed in dependencies |
| S14: `trusted` and `extern` | Part of a function's signature: written in the spec, repeated when restating, and on no function the spec does not declare. The body may be in either block. An `extern` struct cannot be open | Bodies of such functions required in the spec; or undeclared `trusted` helpers allowed in the implementation |
| S15: trait defaults | An implementation may not supply a trait member the spec's declared impl leaves to the default | Allowed, as in a regular module |
| S16: one rule for what an implementation may add | Nothing written inside an implementation is used or observed outside the module unless the spec declares it. Derived cases: trait impls (unless the trait cannot be named outside, or the outermost constructor of the implementing type is declared in the implementation), outward-visible inherent members for any type, `trusted` functions, C import blocks, `pub extern` declarations. Also: the `unfold!` limit covers every place in a spec except runtime bodies, and a trait imported in an implementation is no candidate for member lookup in a spec | The earlier lists (S9, S10, S12 as worded before), which each review found a way around |
| S17: `extern` | Revises S14. `extern` is compared when restating, but a private `extern fn` may be written in an implementation undeclared, since it exports nothing (`trust.abi.export`). An unrestricted `pub extern` function or type is never written inside an implementation | Every `extern` function declared in the spec, as S14 said on a mistaken reading of chapter 11 |
| S18: C import blocks | Written in the spec, never in an implementation, because every imported function is an assumed contract | Allowed in an implementation, which adds trusted contracts the spec does not show; or allowed there with each function also declared in the spec |
| S19: a spec inside an implementation | Not allowed, for now | Allowed, with "the spec" in S12, S14 and S16 meaning the outermost one |
| S20: how far the guarantee goes | A spec is checked without its implementation, and an implementation adds nothing other modules can name or select. Clashes that the private items of any module can cause inside one crate (a duplicate private inherent method name) are left as they are for a regular module | No undeclared inherent member at all for a type other modules can name, so helpers on spec types are declared in the spec as private members |
| S21: the blanket impl of a derived trait | Revise `gen.impl.no-blanket` for every module: the one blanket implementation is written in the module that declares the trait | Leave it; a hidden impl in one module can then decide whether another module's blanket impl is accepted |

## What it blocks

RFC 0051 and every build step under it. S9 to S15 block only the rules
each names: `mod.spec.final` (S9), `mod.spec.private` (S10),
`mod.spec.fields` (S11), `mod.spec.closed` (S12), `mod.spec.complete`
(S13), `mod.spec.items` and `mod.spec.restate` (S14, S15). S16 to S19
block `mod.spec.private`, and the parts of `mod.spec.closed`,
`mod.spec.final` and `mod.spec.items` they name.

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
answered "I agree". RFC 0051 was marked proposed. Its acceptance is still
open. Asked whether to accept, he chose to hold for a second review.

### 2026-12-10, second adversarial review

A second fresh reviewer read commit `b309120b`. It judged the first
review's findings partly fixed and reported three blockers and ten further
findings. Answers:

1. Blocker: `mod.spec.closed` was a scoping rule ("not in scope"), so an
   implementation that declares `Option` changed what `Option` means in
   the spec while spec bodies saw the other one; member lookup was not
   covered. Answered: the rule now resolves in the merged module and
   rejects, and names paths and members.
2. Blocker: a nested spec could name, or `unfold!`, items of the enclosing
   module's implementation. Answered: both rules name the implementation
   "of that module or of any enclosing module that has a spec".
3. Blocker: a plain child module, or a declaration local to a body, could
   add a public inherent method to a spec type. Answered in
   `mod.spec.private`.
4. The Motivation claim was wider than the rules (spec constants computed
   from `size_of` of an open struct, other modules, `cfg`). Answered: the
   claim is restated as being about edits to the implementation alone.
5. A private `trusted` helper in the implementation defeated S14's
   purpose. Answered: no function in an implementation is `trusted`.
6. `extern` contradicted "same kind", and an open trusted function was
   impossible. Answered: both kinds are written whole in the spec.
7. The restating relation: resolved signatures, where-clauses, `mut`,
   order, attributes. Answered in `mod.spec.restate`. Not answered: `self`
   forms, unnamed against named results and literal spelling are compared
   as written after resolution, with no example.
8. The hidden-field fact list was used as complete. Answered: "every
   fact", with the list as examples; `extern` structs cannot be open.
9. Revision table: the `syntax.body-to-come` row was lost and the
   `impl mod` wording changed today's meaning of `impl mod { .. }`.
   Answered. Which rule on `main` rejects a bodiless free function outside
   std was not found by either reviewer.
10. `mod.spec.complete` did not say that check succeeds. Answered. "Built",
    "tested", "run" and "dependency" still have no defining rule in the
    specification; the rule says such a crate produces no artifact.
11. No reason for field order. Answered: a listed field's type may refer
    only to listed fields.
12. Placement: restating blocks are written directly in the
    implementation; a nested `impl mod` goes in the enclosing
    implementation; "private to the module" became "not visible outside
    the module". Not answered: a trait impl written inside a function
    body in a spec.
13. Sentences the rules did not support, in the RFC. Answered.
14. Examples: one fixed (`two-specs`), twelve added. `model-compared` is
    still weak, and `extra-used-outside` and `private-method-outside` fail
    by `mod.vis.default`, which is what `mod.spec.private` relies on.

RFC 0051 is `draft` again. Two reviews each found ways for a spec to
depend on its implementation; the text as it stands has not been reviewed.

### 2026-12-10, project chat

The owner confirmed the tightened S10 and S12. On S14 he asked whether a
trusted function's whole body must be in the spec, and why `extern` was
constrained at all. The second review's answer had required both to be
written whole in the spec. The smaller rule in the table was proposed and
he agreed: the marks are part of the signature, a declaration in the spec
is enough, and neither mark may be on a function the spec does not
declare.


### 2026-12-10, third adversarial review

The owner asked for a third review limited to S10, S12 and S14 before
deciding. A fresh reviewer read commit `57cdef5b` and reported five
blockers of the same class (two firm, three depending on a reading) and
nine further findings. Answers:

1. Blocker: a child module of an implementation could add a public
   inherent member to a type of another module. Answered in
   `mod.spec.private`: any type that can be named outside the module.
2. Blocker: `impl Tag for Vec<Hidden>` was allowed and decided a client's
   coherence. Answered: the exception is the outermost constructor.
   Not answered: a client that writes the one blanket implementation of
   the trait (see the RFC's unresolved questions).
3. A C import block in an implementation added assumed contracts.
   Answered: S18.
4. The `unfold!` limit missed proposition arms, alias targets and other
   places. Answered: stated for everything but runtime bodies.
5. A `pub extern` type in a child module was published. Answered: S17.
6. A trait imported in the implementation, even as `_`, took part in
   member lookup in a spec. Answered in `mod.spec.closed`.
7. The reason given for constraining private `extern fn` contradicted
   `trust.abi.export`. Answered: S17; `extern-undeclared` is replaced by
   `extern-private.accept`.
8. A private pair inside an implementation. Answered: S19.
9. "Visible outside the module" was undefined. Answered: defined in
   `mod.spec.private` as "can be named outside the module"; a `pub` type
   in a private child module cannot.
10. Nested `impl mod`s were missing from "an implementation". Answered:
    "textually inside, at any depth".
11. `trusted-in-implementation` was rejected by two rules. Answered: the
    ban on undeclared trusted functions moved to `mod.spec.private` and
    applies only to functions the spec does not declare.
12. std: a trusted `;` function in a spec had two readings. Answered in
    `mod.spec.items`.
13. Missing boundary examples. Fifteen added. Still missing: a `crate::`
    path, an associated type value, a where-clause and a static
    initializer under `mod.spec.closed`; a trait default logic body under
    the `unfold!` limit; an impl local to a body; a trusted member of a
    declared impl. Three examples were drafted and dropped because their
    sources used forms that could not be checked against a parser.
14. Notes. Answered: attributes written with a body are exempt from
    `mod.spec.closed`; the marks are part of the signature "for
    restating". Kept as costs: no `unfold!` of an implementation body in
    a lemma body in a spec, and no `trusted` function in a test module of
    an implementation.

The restated `mod.spec.private` and these fixes have not been reviewed.
The RFC stays `draft`.

### 2026-12-10, project chat, after the third review

S16 to S19 were put to the owner with an example each. He agreed to them
as proposed. The RFC stays `draft`; whether to run another review pass
over the restated `mod.spec.private` or to accept is his next decision.

### 2026-12-10, fourth adversarial review

The owner asked for one more pass over the restated rule. A fresh
reviewer read commit `b5a85d16` and reported four blockers and nine
further findings. Answers:

1. Blocker: an undeclared impl of a private trait declared in the spec
   fixed a public constant or a complete struct of the spec. Answered:
   the exception is for traits declared inside an implementation, and
   `mod.spec.closed` rejects reliance on an undeclared impl.
2. Blocker: `unfold!` in a signature of a spec logic body that names a
   `pub` item of the implementation's child module. Answered in
   `mod.spec.final`.
3. A private inherent method added by an implementation duplicates one
   another module of the crate writes. Not answered: S20.
4. The blanket impl gap is real inside one crate and closed across
   crates by the orphan rule. Not answered: S21.
5. A restated copy read as a declaration inside the implementation.
   Answered in `mod.spec.closed`.
6. The outermost constructor is taken after aliases and associated types
   are replaced. Answered.
7. The one-sentence principle was normative and not checkable. Answered:
   it is now stated as the aim, and the cases are the rule. Recorded: the
   `assume!` sites of a declared trusted function change the trusted base
   with no spec edit, as S14 chose.
8. Member lookup was written as scoping. Answered: a rejection.
9. "The module" inside a nested `impl mod`. Answered: the outermost
   module with a spec.
10. to 12. Examples: `hidden-field-in-spec-contract` made private,
    `private-type-inside-head` given a message that can be followed,
    `unfold-in-alias` removed (RFC 0046 does not list an alias target).
13. Text mismatches. Answered, except `derive impl`, which is neither
    allowed nor forbidden in a spec.

Three examples added. These answers have not been reviewed.

### 2026-12-10, project chat, terms

The owner pointed out that a package (one manifest) holds crates, and a
crate is one module tree. The boundaries this RFC relies on are the
crate's: `mod.impl.package` lets only the defining crate write
`impl Type`, and `mod.coherence.orphan` is stated per crate. The RFC,
chapter and this issue said "package" where they meant the crate; that is
corrected, including in `mod.spec.complete`.

### 2026-12-10, project chat, S20

The owner chose the proposal for S20: the guarantee is that of a regular
module, with the crate as the boundary. S21 is still open.

### 2026-12-10, project chat, S21

The owner agreed to S21: the blanket implementation of a derived trait is
written in the module that declares the trait. It revises
`gen.impl.no-blanket` for every module and is listed in the chapter's
revision table; it has no example of its own yet. With S1 to S21 agreed
and each review finding answered or recorded, RFC 0051 is marked
`proposed`. The answers to the fourth review have not been reviewed.
Acceptance is the owner's decision.

### 2026-12-10, project chat, acceptance

Told that the answers to the fourth review are unreviewed and that every
example is a paper example, the owner accepted RFC 0051. Recorded on
PR #164. The rules stay in chapter 51 until the build moves them to
chapter 16. No compiler or Lean work has started.

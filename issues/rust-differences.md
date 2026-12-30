# Inventory where Proverb differs from Rust and recommend what to adopt

- **Kind:** task
- **Status:** open
- **Blocks:** deciding which Rust conventions to adopt for agents writing Proverb
- **Rules:** `values.modes.syntax`, `values.second-class`, `values.alias`, `ops.pat.modes`, `ops.deref`, `ops.deref.trait`, `ops.deref.std`, `ops.deref.explicit`, `ops.deref.dot`, `ops.deref.index`, `syntax.expr.generic-args`, `syntax.any.pattern`, `ops.split`, `ops.int.convert`, `ops.try.residual`, `fn.capture.all`, `fn.contract`

## Goal

Give the owner a ranked list of differences in syntax and semantics, with a
recommendation for each. Start from what an agent familiar with Rust would
write. Give special attention to code that compiles in both languages but
does different things. A helpful error may cost one edit. A silent difference
may survive review.

## Required work

1. Pin a main commit, stable Rust version and edition. Walk the
   [grammar](../compiler/crates/syntax/GRAMMAR.md), [specification](../spec/README.md),
   accepted RFCs and [decisions](../design/decisions/README.md) against the
   Rust Reference in both directions. Cover tokens, literals, declarations,
   modules, types, inference, generics, traits, expressions, patterns, control
   flow, evaluation order, moves, loans, lifetimes, drop, closures, errors,
   macros, concurrency, layout, foreign calls and trust. Include proof and
   permission constructs with no Rust equivalent and familiar library calls
   whose contracts differ.
2. Check compiler behavior and examples separately from the rules. Record
   accepted work awaiting a build, implementation gaps and proposals separately.
   List the open PRs including drafts at the cutoff. For each relevant change,
   read the diff against its prerequisite, record the PR and head, and show
   what it adds, removes or changes relative to main. Trace prior decisions
   through merged or superseded PRs. Count a change shared by a stack once.
3. For each difference give the smallest Rust and Proverb examples, what each
   accepts or does, the diagnostic or observable consequence, and links to
   the rule, decision, test and PR where available. Distinguish spelling,
   meaning, both, and a feature present on only one side.
4. Recommend adopting the Rust spelling, adopting its behavior, retaining the
   difference with a concrete example or fix, or deferring pending evidence.
   Rank by how often the idiom occurs, failed attempts and risk of silent
   errors. Weigh migration, ambiguity, compile time, runtime and what a caller
   can still tell from the signature. Name decisions a change would reopen.

## Cases to start with

- Compare `fn read(x: &u32) -> u32 { *x }` with the body `{ x }`. Repeat for
  writes through `&mut`, local aliases and pattern bindings. A borrow names
  the place under [D53](../design/decisions/deref-of-reference-parameter-is-error.md)
  and [D93](../design/decisions/borrowed-bindings-use-place-syntax.md).
- Separately compare following a handle. [RFC 0148](../design/rfcs/0148-deref.md)
  chose `b.*`. [#852](https://github.com/nikhilgarg28/proverb/pull/852) landed
  the traits. [#915](https://github.com/nikhilgarg28/proverb/pull/915) is a
  stopped draft for the operator. Include `b: &Box<T, A>` where naming the box
  and reaching its contents are different steps. Test explicit arguments,
  member and index lookup, permissions, writes and forbidden moves.
- Check the first suggested edit for `*x`. The [parser in #915][prefix]
  suggests `x.*` before it knows the type. The [borrowed integer case][integer]
  rejects that edit. A handle needs a different fix.
- Compare `id::<u32>(7)` and `id<u32>(7)`. Account for `::<S>` introducing a
  name in a pattern and for [#919](https://github.com/nikhilgarg28/proverb/pull/919)
  checking written constructor arguments.
- Trace `x += f(&mut x)` for integers through main and
  [#904](https://github.com/nikhilgarg28/proverb/pull/904) when `f` changes
  `x`. Include narrowing `as`, indexing, `?`, closure capture and
  `slice.first()` as tests of meaning.
- Reuse [RFC 0004](../design/rfcs/0004-rust-spellings.md), the
  [iterator comparison](../std/iter/README.md#compatibility-with-rust) and the
  library comparison in [#893](https://github.com/nikhilgarg28/proverb/pull/893)
  and its successors.
  Track a familiar name separately from its receiver, result and failure mode.

[prefix]: https://github.com/nikhilgarg28/proverb/blob/370dbb28f311f68d69044a3da4f46e5be055cf9a/compiler/crates/syntax/src/exprs.rs#L602-L632
[integer]: ../litmus-packages/deref/step-builtin.reject.json

## Out of scope

Changing the language, approving an RFC, rewriting decided examples or
implementing missing APIs. Route proposed changes through owner review.

## Verification

Publish the table, a coverage checklist by grammar section, spec chapter
and PR, and a short prioritized brief for the owner. Explain exclusions.
For the top candidates run paired examples and negative controls with
`rustc` and `proverb check`. Run programs where the outcome matters. Record
commands, revisions and untested claims. Apply suggested edits and verify
that they work in one step. On matched agent tasks compare first-attempt
correctness, retries and wrong results after a clean build. Label predictions
where no measurements exist. Run `cargo xtask check` from `compiler/`.

## Log

### 2026-12-28, owner request

An agent tried `*x` on a borrowed parameter and recovered quickly from the
diagnostic. The owner asked whether following Rust more closely would help
agents, and requested an inventory covering main and existing pull requests.

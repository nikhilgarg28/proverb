# Bringing the full macro language forward

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0016, the constant argument boundary, signature staging, final limits and retiring structural derives
- **Rules:** `macro.fn.code`, `macro.fn.tier`, `macro.use.const`, `macro.use.call`, `macro.use.expansion`, `macro.template.proof`, `macro.derive`, `macro.require`, `macro.value.code`

## Question

How should the full language of [RFC 0016](../design/rfcs/0016-macros.md)
interact with today's rules? The owner has resumed work on the whole
surface. The [original choices](macro-choices.md) still apply where the
rules they rely on survive. These questions affect separate parts of the
implementation.

### Constant arguments and ordinary helpers

B6 adopted the same evaluation as ordinary constants. RFC 0138 replaced
the proposal that allowed calls in constant expressions. Use the current
constant rules for options, attribute data and arguments, and permit calls
between checked helpers under `macro.fn.code`. This keeps a single constant
language. The alternative is a second set of rules just for values passed
to macros. That preserves more historical calls but can make signature
collection depend on running arbitrary function bodies.

The draft uses the first reading. On it, `option-size-through-call.reject`
fails earlier for a different reason. Preserve the original until an owner
decision. A separate case using a named constant initialized by `size_of`
would isolate the layout restriction. Likewise migrate the old
`#[model(derive(..))]` examples to RFC 0028's nested form before treating
their verdicts as executable checks.

### A type in a signature and a pattern that binds

May a macro invoked in a signature take a typed expression whose type
depends on that signature? Can a generated pattern introduce a binding
visible to written code? The general call rule admits more inputs than
the staging table assumes. Prefer the written environment alone for
signature generation and explicit caller-provided binding handles for
patterns. Otherwise the language needs rules for cycles between signature
checking and expression checking, and for discovering new local names.
Keep the result positions in both designs. This question does not affect
a fixed expression template used inside an ordinary body.

### Limits and repeated placement

B4 and B5 fix steps, frames and scalar storage. How should a value holding
a sequence of code fragments be charged? Repeating a fixed template also
duplicates code without executing evaluator instructions. Prefer counting
the resulting occurrences and limiting recursive placement separately
from execution. Specify the charge for fragments, sharing, concatenation
and nested derivations before accepting the evaluator. Compare a chain
of nested duplications, a wide enum and a large generated builder before
choosing a limit. Charging only calls, loops and scalars leaves fixed
expansion unbounded. Counting host allocation bytes would depend on
the implementation. Reuse must leave acceptance and attribution equal
to a fresh run.

### Proofs and retiring earlier derives

[D46](../design/decisions/derives-through-macros-only.md) conditions removal
on sharing per-field proof work. The later proof decision keeps kernel
validation at each assembled use and defers a typed fold. Is checking the
reusable lemmas once and checking their assembled applications without
search enough for the transition? Prefer demonstrating this on structs,
enums and generic subjects before removing any path. Requiring a typed
fold first would postpone the library transition. In both cases retain
[D83](../design/decisions/derived-relations-see-through.md) and the source
diagnostic requirements of [D96](../design/decisions/derive-expansion-separate-from-resolution.md).

`std/lifetime/api.prvb` also uses `derive impl` for `Lend` and `LendMut`
on arbitrary types. Preserve those implementations until an accepted
replacement covers their full domain and trust requirements. A type
owner opting in to a derive cannot by itself replace a blanket impl.

## Log

### 2026-12-28, refreshing PRs #167, #174 and #207

The owner chose the full macro surface. This refresh keeps the decisions
on the entry points (D49), derive results (D73) and observability (N10).
N10 requires distinguishing different argument spellings whenever the
code can inspect them. Reusing results by shape and constants alone
would violate that decision.

Recheck dependencies at each port. PRs #918, #921 and #923 concern
constants and hidden evidence. #920 and #926 concern conditional trait
selection, #950 the law for cloning a Copy value, and #933 and #951
the relationship between Lean and the specification. Test single edits
against the process and target selection implemented by #625 as well
as the current driver. These branches can move independently.

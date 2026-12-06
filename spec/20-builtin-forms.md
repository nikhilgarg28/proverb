# 20. Built-in forms

[RFC 0006](../design/rfcs/0006-code-organization.md) defines these forms as
compiler-known syntax with checked lowering.

r[builtin.syntax]
The bare forms snap!(...), model!(...), final!(...), held!(...), prove!(...),
unfold!(...), cfg!(...), debug!(...), abort!(), assert!(...) and assert_eq!(...) are fixed compiler-known
syntax. Parentheses are required. Unknown names, qualified paths and user
definitions in this bang namespace are rejected. Ordinary bindings with the
same name neither shadow nor implement a bang form. Lowerings that call designated standard-library declarations resolve them
independently of imports.
Bang marks special capture/evaluation syntax; it says nothing about whether
the form runs, has effects or is logical. No general macro facility is provided.
Logical forms and debug/abort use these spellings; a plain call resolves only
as an ordinary function call. The library assert remains an ordinary function. unfold! retains the explicit
opening, authority and proof rules of chapter 22; this spelling inventory does
not extend them. cfg! uses the selection rules in cfg.helpers.

[RFC 0011](../design/rfcs/0011-local-proof-assumptions.md) proposes the bare
form `assume!(P)`, with `assume!(_)` for an expected proof type. Its authority
comes from the enclosing trusted function body under `trust.assume.local`.
An ordinary function named `assume` is called as `assume(...)`.

*Proposed revision under RFC 0012, not accepted:* `pack!(...)`, which makes
a trait value ([gen.dyn.pack](23-trait-values.md)), is one of these forms.

r[builtin.assert]
assert!(condition[, message]) and assert_eq!(left, right[, message]) lower to
ordinary checked comparisons, branches, diagnostic code and the library assert
behavior. The condition is evaluated once; equality operands are evaluated once
in left-to-right order. Place operands are borrowed for comparison and diagnostic
formatting rather than consumed; temporaries retain ordinary lifetime and linear
cleanup obligations. Successful equality asserts the selected comparison's
specified relation, not snapshot identity. Continuing-path facts follow only
from the checked library contracts and branches. There is no new proof axiom.
Wrappers capture caller location and operand source text. The optional message
is an f-literal or an expression expected to have type std::text::StaticStr
(including an ordinary string literal). Runtime text can be captured in an
f-literal. Optional message
expressions are checked in the failure branch and evaluated only there; input
borrows remain valid until diagnostics finish. Message evaluation, comparisons
and formatting obey ordinary permission and ownership rules. A message may not
return, break, continue or propagate ? to a destination outside its evaluation.
Targets inside nested loops, closures or local try blocks remain ordinary.
Once a condition/comparison has failed, message evaluation cannot turn that
failure into a normal return from the test or its enclosing code.
The wrapper requires the chosen comparison/diagnostic traits. It may not hide a
move from a borrowed place or manufacture a permission. On failure it emits
bounded diagnostics through the fatal diagnostic adapter and aborts. If message
evaluation or formatting aborts first, that remains an abort, never success.
Neither assertion checks nor fatal diagnostics are removed by release builds or
debug elision. The adapter uses the existing diagnostic-output trust boundary;
it exposes no logical facts and must not mutate program-owned state. The separate
Abort-capability policy, if adopted, applies equally to this lowering.

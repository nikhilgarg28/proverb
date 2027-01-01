# May a logic call leave out the parameters its proof arguments determine?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0088
- **Rules:** `logic.call.infer`, `logic.call.infer.proposition`, `logic.call.infer.agree`

RFC 0088 states that the type and logical parameters of a logic call can be
found by matching proof arguments' propositions, and does it in type checking,
on the written propositions, so that bounds resolve. The owner agreed to the direction
on 2026-12-19 ("yep okay let's do it", answering the `exact(h)` question in
the RFC 0084 build thread). The questions below remain open.

| # | Question | Options | Recommendation |
|---|---|---|---|
| Q1 | How propositions are compared | as written, first-order, no unfolding; up to unfolding (Lean's definitional unification) | **As written.** It is cheap and predictable, and it doesn't look through sealed bodies (RFC 0063). |
| Q2 | Which stage matches | type checker, on written propositions; split (types in the type checker, values in elaboration); elaboration only | **Type checker.** One matcher on the source. The split disagrees on `==` and `<` at `Nat`/`Int`, which lower to different Core terms; elaboration only moves trait resolution out of the type checker. **Decided 2026-12-19: type checker** (owner, card). |
| Q3 | Ordinary value parameters | out of scope; may also be omitted when proofs determine them (`T::symm(h)` for `T::symm(a, b, h)`) | **Out of scope.** That changes call arity, a separate question. |
| Q4 | Two places find one parameter differently | an obligation at the call, discharged as a hole (as `fn.contract.determined`, `perm.index-eq`); its own error | **Decided 2026-12-19: obligation** (owner, card). |

Follow-up, not decided here: a logic call in a runtime body whose logical
parameter nothing determines is today written at the type its position
wants, for search to fill. No rule states that.

## Log

### 2026-12-19

The owner agreed to the direction ("yep okay let's do it") and RFC 0088 was
drafted, with Q1-Q3 open (Q4 added later).

The first draft split the work between the type checker (types) and
elaboration (values) and added P0282 for disagreement. A fresh review found
17 problems, the main ones being that the two stages match different trees,
and that P0282 contradicts `fn.contract.determined`. The draft now does all
matching in the type checker on written propositions (Q2, recommended) and
treats disagreement as an obligation (Q4). P0282 is withdrawn.

The owner chose the type checker on written propositions (Q2).

The owner chose the obligation (Q4). A second fresh review (3 high, 7 medium,
7 low) led to: runtime-fn inference kept in elaboration, found terms
limited to the caller's scope and to what `types.param.index` allows,
ordinary argument types as a source before proofs, a mismatch never an
error by itself, `logic.eq.use` listed as revised, and eight new examples.
Q1 and Q3 stay open.

### 2026-12-24, project thread "Build proof strategies"

The build matched an application of a parameter, as `p(x)` in
`logical::subst`, against any other application. So
`subst(e, |n: Nat| pos(n + a), h)` with `h: @(pos(a + a))` took `a + a` for
`x`, and the call was refused (P0312). The rule already says that such an
application matches only one with the same written head, after the call's
arguments are put in. The type checker now does that, and `e` finds `x` and
`y` there. Recorded in `types/tests/ui/proof-argument-predicates`.

### 2026-12-24

[RFC 0111](../design/rfcs/0111-repr-and-transmute.md) proposes that
`fn.contract.determined` no longer refuses an expected type, at the owner's
direction. RFC 0088 gives that refusal as one reason not to use the expected type
for a lemma's parameters. RFC 0111 changes no rule of this RFC; whether lemma calls
should follow is open.

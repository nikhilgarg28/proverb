# Which passed entry fixes an index for exact lookup?

- **Kind:** decision
- **Status:** open
- **Blocks:** choosing the specialized type for an omitted entry when two passed entries determine one logical parameter
- **Rules:** `fn.contract.determined`, `fn.contract.explicit.named`, `fn.contract.find`, `perm.index-eq`

## Question

Which representative should a call use when two explicitly passed entries
determine indices that are provably equal but syntactically distinct?

Suppose the signature declares `first: A<n>`, `second: B<n>`, and
`third: C<n>`, with no ordinary parameter determining `n`. The caller
has `a: A<x>`, `b: B<y>`, a proof of `x === y` and a single `C<x>`.
Here `x` and `y` are distinct parameters after evaluation. The call writes
`# {second: b, first: a}`. The agreement hole succeeds either way. Exact
lookup for the omitted third argument succeeds for `C<x>` and fails for
`C<y>`. Looking for either would infer from scope.

## Options

1. Take the first determining entry in public declaration order. The call
   succeeds and reordering the labels does not change that. This also
   agrees with the order used to discharge omitted entries.
2. Take the first determining entry in written order. The call fails.
   Reordering the labels changes the type requested for `third`.
3. Require a written generic for distinct expressions even when the
   equality is proved. This would narrow the agreement rule in RFC 0003.

Under the first two options, an explicitly written generic fixes the
representative before considering the entries. Keep the agreement
obligations for all additional contributions.

The [scope decision](../design/decisions/call-never-infers-generics-from-needs.md)
rules out choosing from what happens to be available.
The [agreement decision](../design/decisions/proof-argument-inference-agreement-obligation.md)
requires an obligation for multiple sources in a logic call. Proposed
[RFC 0088](../design/rfcs/0088-proof-argument-inference.md) orders those
sources but does not settle the order of named contract arguments here.
The [provisional comparison record](../design/decisions/entry-type-compared-with-logical-lets-replaced.md)
does not identify two distinct parameters. Neither of the first two
options changes those decisions.

## Log

### 2026-12-28, PR #933

The Lean input judgment preserves all contributions for agreement. It
leaves the choice of representative to the specialization judgment until
the owner decides.

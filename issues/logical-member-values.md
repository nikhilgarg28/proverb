# When does a stored logical member create a proof dependency?

- **Kind:** decision
- **Status:** open
- **Blocks:** closing the function-value cases of generic logical totality
- **Rules:** `core.check.generic-logic`, `logic.fn.total`, `logic.fn.total.group`, `gen.trait.default`

## Question

Should a reference to a logical trait member as a value count toward a
cycle even when the value is provably unused? For example, the two
[defaults](../litmus/gen-trait/mutual-defaults-rejected-variant-2.reject.prvb)
each bind the other member and then return their own argument.

```
trait Values {
    logic fn first(n: Nat) -> Nat { let unused = Self::second; n }
    logic fn second(n: Nat) -> Nat { let unused = Self::first; n }
}
```

The same question occurs through a
[helper](../litmus/logic-fn/higher-order-calls-not-cycles-variant-2.reject.prvb).
In the two [other](../litmus/gen-trait/mutual-defaults-rejected-variant-3.reject.prvb)
[examples](../litmus/logic-fn/higher-order-calls-not-cycles.reject.prvb)
the code calls the alias. Following that call back to the original
declaration gives a real cycle. All four currently expect
[P0300](../diagnostics/P0300.md), which records an implementation limit
and leaves the language verdict undecided.

## Options

1. Count every such reference in the signature, measure or body. Reject a
   cycle that contains an unapplied reference. This extends the dependency
   criterion for ordinary groups to trait members. It rejects both unused
   examples and keeps checking independent of dead-code elimination.
2. Exclude bindings shown to be unused, while following actual calls through
   aliases. This permits the two unused examples if otherwise well formed.
   Specify which uses count as escapes and when discarding a binding is
   justified before constructing the proof.

I recommend the first option. It aligns dependency checking with the
declarations needed to type the entire term, including let values.
Both options preserve declaration-time checking of
[unused defaults](unused-logical-default-recursion.md), the existing
decrease requirement for a direct self call and the ban on assuming
the witness under construction.

[Decision 3](m1-owner-decisions.md) and
[D122](../design/decisions/logical-cycles-reported-p0326.md) require
rejection and a chain for actual witness cycles.
[RFC 0127](../design/rfcs/0127-types-that-contain-each-other.md)
counts mentions in ordinary groups but explicitly excludes trait functions
from its extension. The [P7 log](generic-proof-completion.md) leaves
the stored-reference question open. Neither option authorizes mutual
recursion of logical trait members.

## Log

### 2026-12-28, grounding review for PR #933

Separated definite calls from stored references while tracing all 26
examples of `core.check.generic-logic`. All decided fixtures are unchanged.

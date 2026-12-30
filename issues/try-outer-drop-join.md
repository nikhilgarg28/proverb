# A try exit that keeps an outer Drop local

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0206](../design/rfcs/0206-drop-outer-locals-on-try-exits.md)
- **Blocks:** reconciling the decided `outer-state-mismatch` package with `ops.try.join`
- **Rules:** `ops.try.join`, `values.open.join`

## Question

May a try block's residual exit drop an outer local when the success path
already consumed it? The [outer-state-mismatch example](../litmus-packages/try-blocks/outer-state-mismatch.accept.json)
used to expect rejection. Its local implements Drop and has no outstanding borrow.
`ops.try.join` uses ordinary place and permission joins. Under
`values.open.join`, the residual exit can drop the retained local and
both paths leave it unavailable.

## Options

1. Apply the ordinary join rule and accept the example. The residual exit
   drops the retained local before the join and no result tag restores it.
2. Reject the example and specify a tighter join rule for try exits. The
   outer local must have compatible states on both paths even when its
   Drop implementation could reconcile them.

Either choice keeps the ordinary restrictions on linear values and
borrowed places.

## Log

### 2026-12-30, PR #1030

The split-exit fix admits the example. The spec and accepted RFC 0002
describe ordinary joins, and RFC 0002 also lists the rejecting example.
The expectation was left pending Nikhil's decision.


### 2026-12-30, decision

Nikhil chose option 1. A reaching exit may drop a whole outer place when
another exit consumed it, if the drop is permitted on that exit. The
ordinary join rules cover `if`, `match`, loops and `try`. The example now
expects acceptance. [RFC 0206](../design/rfcs/0206-drop-outer-locals-on-try-exits.md)

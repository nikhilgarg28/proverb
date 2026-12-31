# RFC 0224: When a call borrows its arguments

- **Status:** draft
- **Issue:** issues/call-argument-access-start.md
- **Supersedes:** none

## Summary

Fix each borrowed place in written order. Begin all argument borrows
together at call entry. This records Nikhil’s decision of 31 December.

## Motivation

In `val(&mut n.x, n.x)` the copy finishes before the call. In
`two(&mut n.x, &n.x)` both accesses would be live together.

## Design

In `set(&mut xs[i], { i = 2; 7 })`, an initial index of 1 selects
`xs[1]`. At entry, the selected place must still exist and be whole.
If the second argument instead writes a field passed by shared borrow,
the contract sees its new value. Moving the entire owner leaves no
available place to borrow.

## Rules

| Rule | Examples |
|---|---|
| `values.exclusive.extent` | `litmus-packages/call-argument-access/copy.accept.json`, `litmus-packages/call-argument-access/write.accept.json`, `litmus-packages/call-argument-access/needs-four.accept.json`, `litmus-packages/call-argument-access/needs-three.reject.json`, `litmus-packages/call-argument-access/overlap.reject.json`, `litmus-packages/call-argument-access/moved.reject.json`, `litmus-packages/call-argument-access/receiver.reject.json`, `litmus/call-argument-access/frozen-index.accept.prvb` |

## Interactions

The existing exclusivity and availability checks apply at entry.
An explicit receiver loan enclosing the call already holds the owner
during argument evaluation under `elab.receiver.order`. There is no
change to syntax, representation, erasure or the trust boundary.

## Alternatives

Starting each access immediately would forbid the later copy.
Recomputing the place at entry would change the selected index.

## Prior art

The compiler already evaluates these arguments in written order.
RFC 0092 gives explicit lending blocks their own extent.

## Unresolved questions

None.

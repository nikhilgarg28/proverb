# Automatic lending in receiver lookup

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0092, owner decision on 2026-12-20
- **Blocks:** accepting RFC 0092 and implementing automatic method calls through lending scopes
- **Rules:** `ops.receiver.lend`, `ops.receiver.only`, `elab.receiver.extent`, `elab.receiver.exit`

## Question

Should method calls or loop heads automatically enter a loan?
The owner chose explicit entry in [RFC 0092](../design/rfcs/0092-receiver-lending.md).

## Log

### 2026-12-20, owner discussion on iterators

The owner limited sugar to receivers, kept regular capture modes and
deferred general `.access`. No automatic entry of arbitrary scope values.
D77's accessor design supplies the explicit block expansion.

### 2026-12-20, shared receiver coverage

The driver rewrites a shared place call such as `x.get()` to
`using x.lend() as r { r.get() }` after ordinary lookup misses. The
compiler selects the built-in shared reference and recognizes the
accessor by spelling. Selection through canonical Lend, LendMut and
Scope declarations is still pending. Range's `iter(&self)` is an ordinary
method and does not exercise this fallback.

The [Proverb tests](../examples/iterators/tests/lending.prvb) compare
explicit and implicit reads, observe both argument orders around a
mutation and read each item inside a callback. The driver test
`shared_receiver_lending_litmus` runs seven [package cases](../litmus-packages/receiver-lending/).
A separate compiler test checks both sides of the Copy requirement on
`get`.

Five RFC cases remain outside that test. The accepted `exclusive` and
`chain` programs fail lookup for `deref_mut` and `freeze` (P0203).
The rejected `immutable`, `escape` and `later-conflict` programs fail
at the same step, before the intended mutability, scope or hold check.
Explicit `using x.lend_mut() as mut r` reaches a compiler limitation
(P0300) when lowering a write through `r.deref_mut()`.

### 2026-12-20, owner decision after the compiler experiment

Require written lending blocks. Drop both the receiver lookup fallback
and collection loop shorthand. Call by-value conversions explicitly.
An existing mutable iterator place retains its in-place stepping rule.
The earlier experiment is superseded.

# The model used by a shared reference's read contract

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0010](../design/rfcs/0010-shared-reference-model.md)
- **Rules:** `life.alive-explicit`, `life.types`, `life.rules`, `types.logical.model`, `types.logical.model.structural`, `logic.capture`

The `Ref::get` signature in `life.alive-explicit` promises `@(x === self)`.
In a proposition, each runtime operand denotes its model. This equality
therefore requires `ModelOf<Ref<k, T>>` to be `ModelOf<T>`. The current
ordinary `Ref` declaration has a private pointer field. The default
structural model would instead describe that field. `Model::model` is a
total function of a snapshot, and `Alive(k)` is required when reading
through a reference.

For example, after `using r = n.lend(); let x = r.get();`, the intended
contract should let a caller relate `x` to the value that was lent. A
pointer model by itself cannot establish that relation. The same problem
occurs when passing `r` through a generic helper that receives `&Alive(k)`.

Two possible resolutions are:

- Give shared references an erased referent model captured by the rule
  that creates the reference. `model(r)` exposes the captured value, and
  `get` establishes equality with it. `Alive(k)` is still needed for every
  physical read. This preserves the example's contract and would require
  the creation and projection rules to tie snapshots to their referents.
- Retain the structural model and have a separate logical observation
  tied to the `Read` rule and `Alive(k)`. The `get` contract would mention
  that observation explicitly. This distinguishes pointer identity and
  contents and needs a way to express the observation in a contract.

The first option fits the written `get` signature. The decision blocks the
model equality contract and decides what callers can observe in logic
without a capability. Returning a value with `&Alive(k)` and borrowing a
read-only place already work independently.

## Log

### 2026-12-04, opened during shared reference implementation

The checked `get` body borrows `Alive(k)` and returns the referent. Its
public signature still needs the model equality promised by the spec.

### 2026-12-05, owner accepts the captured referent model

The owner chose the model captured when the place was lent. A shared
reference carries that model in logic. Its runtime pointer remains the only
runtime field. The accepted rule and trust obligations are in RFC 0010.

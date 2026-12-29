# How should Clone express the Copy snapshot guarantee?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner decision in RFC 0177 on 2026-12-29
- **Blocks:** checking the snapshot guarantee on every Clone implementation and call
- **Rules:** `gen.std`, `gen.trait.contract`, `types.class.copy`, `gen.trait.condition`, `gen.trait.omission`

## Question

The [owner chose the guarantee](../design/decisions/clone-preserves-copy-snapshots.md).
Every clone must preserve the model. A clone of a Copy value must also
preserve the snapshot. How should the signature express that implication?

The original proposal considered a built-in Copy proposition, guarded
results, and a compiler rule specifically for Clone. The owner chose
a fourth option after [RFC 0183](../design/rfcs/0183-guarded-methods.md)
made ordinary method conditions available. [RFC 0177](../design/rfcs/0177-clone-copy-snapshots.md)
now uses a relation on snapshots. Every clone establishes it and preserves
the model. Each Copy implementation proves the relation implies identity.

## Log

### 2026-12-28, standard library borrow thread

The current checker accepts a Copy clone that resets a field hidden by
its model. A generic caller with both bounds cannot prove snapshot equality.


### 2026-12-29, standard library borrow thread

The owner chose the relation with a true default and a guarded proof.
Repeat the trivial body where needed until RFC 0063 lands. Keep
the existing opacity rules. See [the decision](../design/decisions/clone-relation.md).

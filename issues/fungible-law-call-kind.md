# Call kind of a fungibility law on an abstract type

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on 2026-12-06
- **Blocks:** explicit calls of `Fungible::same` under a generic bound
- **Rules:** `perm.fungible`, `logic.fn.kinds`, `gen.trait.contract`

## Question

`logic.fn.kinds` distinguishes pure logic calls from erased resource steps.
For `same(a: &Self, b: &Self)`, a permission receiver needs a resource step,
while an ordinary logical receiver can use a pure proof. `T: Fungible`
alone can describe either receiver. Lookup never calls this law implicitly.

- **Use the checked receiver kind.** On an ordinary logical concrete
  receiver the law is pure. A call on an abstract `T: Fungible` is a
  resource step unless its signature also establishes the pure kind.
  Ordinary callers and resource steps can invoke either implementation
  through checked evidence. A generic pure proof requires explicit kind
  evidence, which can be designed separately.
- **Use one resource step kind for the entire trait.** This gives abstract
  and concrete calls a single contract. A pure proof cannot call the
  member even when its receiver is an ordinary logical value.

Recommend checking the receiver kind. Check explicit calls, implementation
signatures, and proof visibility independently of permission selection.

## Decision

Use the receiver kind. A concrete pure receiver supports a pure proof.
An explicit call under an abstract `T: Fungible` bound uses a resource
step unless the signature establishes the pure kind. Lookup never calls
`same` implicitly.

## Log

### 2026-12-06, RFC 0003 adversarial review

Raised because a generic `Fungible` witness alone gives no guarantee that
its `same` law can safely be invoked as a pure term.

### 2026-12-06, owner decision

The owner selected the receiver-kind rule with abstract calls treated as
resource steps.

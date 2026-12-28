# What establishes agreement when Fungible.same can diverge?

- **Kind:** decision
- **Status:** open
- **Blocks:** deriving agreement of coexisting values from admission of a Fungible implementation
- **Rules:** `perm.fungible`, `perm.fungible.held`, `fn.contract.fungible`, `core.check.enter.pinned`

## Question

May this implementation make a count eligible for implicit selection?

```proverb-loose
struct Count { n: u32 }

impl Fungible for Count {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) {
        loop {}
    }
}
```

A caller can hold counts of zero and one together. A check at each
return sees no return. [RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md)
makes this an ordinary function and explicitly says that a nonreturning
implementation proves nothing. [Chapter 90](../spec/90-proposed-allocators.md)
requires the snapshots to agree. The rationale for replacing a held
permission at exit in [Core](../spec/13-core.md) relies on this property
without an explicit call to `same`.

The question concerns what suffices to admit the implementation. Calling
the function above gives no false proof to its caller. This example
does not assert that a particular compiler accepts it.

## Options

1. Require the body of `same` to prove agreement on every live pair.
   Keep the ordinary call and check the body in a terminating fragment.
   Allow total logic, proof steps on the two borrows such as
   `Share::one_or_two`, and calls on independently established evidence.
   For example, the [arena](../std/arena_impl.prvb) uses its stake to
   prove agreement on its state and `B::same` for the backing allocator.
   A generic implementation may assume its declared component bounds.
   Instantiation must discharge them without assuming the very law being
   established, including through helper calls or other packages. Reject
   unproved loops, aborts and arbitrary calls. I recommend this option.
2. Require the same agreement as a separate logical obligation at the
   implementation, independent of the runtime body. This permits
   unrestricted runtime code but needs a way to refer to two live borrows
   in proofs. Quantifying over all snapshots would exclude the arena.
3. Rely only on the proof returned by an actual call. Allow the example
   and revise the statements of unconditional agreement. Check every
   contract against its actual operand. Any substitution justified by
   equality would need a proof on that path.

The acceptance cases should include two borrows of a single value and a
wrapper over a generic allocator. The rejection cases for the first two
options should include an empty loop, a diverging helper and a circular
chain of evidence. Test two successive states of the same arena separately.
Those states need never coexist.

## Log

### 2026-12-28, PR #933

Lean distinguishes agreement at every return from agreement on every live
pair. The owner asked for alternatives. The decision remains open.

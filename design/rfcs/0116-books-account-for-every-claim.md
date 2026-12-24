# RFC 0116: A Corp's books account for every claim

- **Status:** accepted
- **Issue:** issues/books-account-for-every-claim.md
- **Supersedes:** none

## Summary

RFC 0082's `trait Corp` has a law, `books_drop`: the books still hold when a
part of the stake is gone. This RFC removes it, and the Heap's books then say
more: every live block, byte and cell of the Heap is claimed by some stake.

It closes a leak in the Heap. Today a program can exchange the claim to a full
heap cell for a claim to nothing. The cell's memory is lost, and with it the
value stored there, even one that must not be dropped. This was never unsafe.
Afterwards no exchange in the Heap's books lets go of a stored value.

It does not close every such leak: a program can still lose a value through a
Corp it writes itself. That is a separate issue,
[a-corp-can-lose-a-linear-value](../../issues/a-corp-can-lose-a-linear-value.md).

`Vec`, `Box`, arenas and code that uses them do not change.

## Motivation

```proverb-loose
// Takes a full cell, and gives nothing for it. It never drops the `T`.
fn lose<T: ?Discard, U: ?Discard, a: Loc, b: Loc>(
    full: Grant<T, a, FULL>,
    keep: Grant<U, b, FULL>,
) -> (kept: Grant<U, b, FULL>)
```

A `Grant` is linear, so that a cell's value is always destroyed or handed on.
Still, `lose` can be written today, in about 60 lines of safe code:

1. It turns `full` into the Corp's own claim to its stake `x`, a
   `Holding<HeapStake, Heap, x>`.
2. It exchanges that for a claim to the empty stake. An exchange needs a
   proof that, whatever the other stakes `rest` are, books that hold with
   `x · rest` hold with `rest`. That is exactly the law `books_drop`.
3. It joins the empty claim to the claim of `keep`, which stays as it was.

No value is dropped anywhere, so no check on linear values sees the loss.

RFC 0082 has the law because a Corp's stakes were held as Shares, a Share may
be dropped, and the books had to survive that. RFC 0107 made the Corp's claim
linear since. No step of a program drops a stake now, and nothing uses the law.

## Design

**The trait.** `books_drop` goes. The other laws stay as they are:

```proverb-loose
pub trait Corp {
    type Stake: Charter;
    logic fn books(v: View, x: Self::Stake) -> Prop;
    logic fn born(a: Addr, n: Nat, al: Nat) -> Self::Stake;

    logic fn books_empty() -> ..;   // no blocks and no stakes
    logic fn books_valid(..) -> ..; // the books count only a valid stake
    logic fn born_ok(..) -> ..;     // a birth adds the born stake
    logic fn retire_ok(..) -> ..;   // a retire takes it back
    logic fn born_live(..) -> ..;   // the block a retire names is live
}
```

**The choice is the Corp's.** No law says how much the books must account for.
A Corp whose books hold with a stake missing can prove the exchange to nothing
itself. Its memory can then be lost, and any value stored in it. A Corp whose
books account for every stored value rules that out for its own memory.

**The Heap's books.** They already say that each claim is true of memory. They
now also account for all live memory, which means:

- the token of each live block is claimed;
- each byte of a live block is claimed, as raw or as part of a run of cells;
- where a byte is part of a run, all bytes of that run are claimed as part of
  it, and each of its cells is claimed whole.

A stored value lies in a cell of a run, so its cell is claimed whole. Say an
exchange gives up the claim to a full cell and gets `y`. The books must still
hold, whatever the other claims are, and none of those claims the cell. So `y`
claims it whole, and it cannot be the claim to nothing.

The Lean model of the Heap (`lean/Proverb/Machine/ByteHeap.lean` on the build
branch) proves this: `claimed` says that each stored value's cell is claimed
whole, `kept` that what an exchange gives for a full cell claims a value in
the same cell, and `never_lost` that it is not the claim to nothing. In std,
`std::heap::cell_never_lost` proves the last one about the Heap's own books,
so a later change that weakens them does not build.

**Retiring a block.** With the law, the model let a block be retired while a
stored value that is not copyable was still recorded in it, and the value was
lost with the block. A retire now faults on such a block, as a store over such
a value already does (`mach.model`). So a declaration that takes a block back
has to rule it out (`env.birth`). `corp::clean_on_return`, which a release of
adopted memory asks for, says more: that the block has no records at all.

**Claims, not Shares.** `corp.trait` still said that stakes are held as Shares,
which may be dropped. It now says what RFC 0107 made of them: linear claims
(`corp.claim`).

## Rules

| Rule | Examples |
|---|---|
| `corp.trait` | `litmus/machine/heap-claim-exchanged.accept.prvb`, `litmus/machine/heap-cell-always-claimed.accept.prvb`, `litmus/machine/heap-claim-for-nothing.reject.prvb`, `litmus/machine/corp-empty-books.reject.prvb`, `litmus/machine/corp-invalid-born.reject.prvb` |
| `mach.model` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/free-while-init.reject.prvb` |
| `env.birth` | `litmus/machine/birth-corp-binding.accept.prvb`, `litmus/machine/free-while-init.reject.prvb` |

`heap-claim-for-nothing` is the program of the motivation. It is accepted
today and refused without the law. `heap-cell-always-claimed` proves that no
exchange gives nothing for a full cell. The two `corp-` examples and
`birth-corp-binding` only lose the member `books_drop`. Their verdicts stay.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `trait Corp` has one member less. An implementation that writes `books_drop` is refused. The Heap is the only one today. |
| Contracts, logic and proofs | `<K as Corp>::books_drop` is gone. Only std's own proofs about the Heap used it. |
| Ownership and permissions | A claim to live heap memory leaves a program only as the block goes back. This says nothing about the memory of a Corp that a program writes itself. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | std has about 1,200 more lines of proof about the Heap. The time to check all of std does not change measurably. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | One obligation less in the trait. The model's steps lose the drop of a stake. |

## Alternatives

- **Keep the law and allow the leak.** Rust allows leaks: `mem::forget` is
  safe. But a linear type here is a promise that a value is not forgotten,
  and a promise that 60 lines of ordinary code get around is worth less.
- **Forbid only an exchange to the empty stake.** The loss would move to an
  exchange that keeps a part, such as one cell of two.
- **Keep the law, and let only std make exchanges.** Then no container outside
  std could split or join its own claims.
- **Remove the law, and leave the Heap's books as they were.** That already
  stops the program above, because the Heap's books are opaque outside std and
  the law was the only way to let a stake go. It saves the 1,200 lines. But the
  books would still allow the exchange, so the first lemma std exports about
  them could bring the leak back. Now std proves that they do not.
- **Require every Corp to account for its values.** This is the way to close
  the leak for all Corps. It needs a new law and a new premise on stores, with
  a proof in the model that they are enough, so it is left to the
  [issue](../../issues/a-corp-can-lose-a-linear-value.md).

## Prior art

[Iron](https://popl19.sigplan.org/details/POPL-2019-Research-Papers/36/Iron-Managing-Obligations-in-Higher-Order-Concurrent-Separation-Logic)
(POPL 2019) was built for this problem in separation logic. In Iris a proof
may drop any resource, so it does not show that memory is freed. Iron accounts
for memory exactly, and its model proves that none is leaked.

## Unresolved questions

None for this RFC. That a Corp outside std can lose a linear value is
[an issue of its own](../../issues/a-corp-can-lose-a-linear-value.md).

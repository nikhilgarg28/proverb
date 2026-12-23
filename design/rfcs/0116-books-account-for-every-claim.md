# RFC 0116: A Corp's books account for every claim

- **Status:** proposed
- **Issue:** issues/books-account-for-every-claim.md
- **Supersedes:** none

## Summary

RFC 0082's `trait Corp` has a law, `books_drop`: the books still hold when a
part of the stake is gone. This RFC removes it, and the Heap's books then say
more: every live block, byte and cell of the Heap is claimed by some stake.

It closes a leak. Today a program can exchange the claim to a full heap cell
for a claim to nothing. The cell's memory is lost, and with it the value
stored there, even one that must not be dropped. This was never unsafe.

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
    logic fn born_live(..) -> ..;   // a retire cannot fault
}
```

**The choice is the Corp's.** A Corp whose books hold with a stake missing can
prove the exchange to nothing itself, and its users may let stakes go. A Corp
whose books account for everything cannot, and its memory is never lost.

**The Heap's books.** They already say that each claim is true of memory. They
now also say that none is missing:

- the token of each live block is claimed;
- each byte of a live block is claimed, as raw or as part of a run of cells;
- where a byte is part of a run, all bytes of that run are claimed as part of
  it, and each of its cells is claimed whole.

A stored value lies in a cell of a run, so its cell is claimed. An exchange
that gives a claim to a full cell away and keeps the books would need the
books to hold with that cell unclaimed, and they do not.

The Lean model of the Heap (`lean/Proverb/Machine/ByteHeap.lean` on the build
branch) proves this: `claimed` says that each stored value's cell is wholly
claimed, and `never_lost` that no exchange takes one away.

**Retiring a block.** With the law, the model let a block be retired while a
stored value that is not copyable was still recorded in it, and the value was
lost with the block. The model's `retire` step now needs the block's records
to be copyable. `corp::clean_on_return` already asks more of a block that goes
back to its allocator: that it has no records.

## Rules

| Rule | Examples |
|---|---|
| `corp.trait` | `litmus/machine/heap-claim-exchanged.accept.prvb`, `litmus/machine/corp-empty-books.reject.prvb`, `litmus/machine/corp-invalid-born.reject.prvb`, `litmus/machine/heap-claim-for-nothing.reject.prvb` |

The two `corp-` examples only lose the member `books_drop`, as does `env.birth`'s
`litmus/machine/birth-corp-binding.accept.prvb`. Their verdicts stay.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `trait Corp` has one member less. An implementation that writes `books_drop` is refused. The Heap is the only one today. |
| Contracts, logic and proofs | `<K as Corp>::books_drop` is gone. Only std's own proofs about the Heap used it. |
| Ownership and permissions | A claim to live heap memory leaves a program only as the block goes back. |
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

## Prior art

[Iron](https://popl19.sigplan.org/details/POPL-2019-Research-Papers/36/Iron-Managing-Obligations-in-Higher-Order-Concurrent-Separation-Logic)
(POPL 2019) was built for this problem in separation logic. In Iris a proof
may drop any resource, so it does not show that memory is freed. Iron accounts
for memory exactly, and its model proves that none is leaked.

## Unresolved questions

None.

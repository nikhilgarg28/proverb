# RFC 0174: Four more steps for claims

- **Status:** proposed
- **Issue:** issues/steps-of-claims.md
- **Supersedes:** none

## Summary

The build of `Arc` and `Atomic` needs four trusted functions on claims that no accepted text names. This RFC names them,
says what each promises, and adds them to `design/TRUST.md`. They are for authors of types such as `Arc`. No program that is
accepted today changes. It also changes how RFC 0168 keeps the order on x86-64: a fence for the compiler in place of
an empty piece of assembly. The functions are built and used in the build of RFC 0134; nothing here has been run on an ARM CPU.

## Motivation

`foundation::corp` lets the holder of a claim split it, join it with another and exchange it (`corp.trait`). Three things
are missing for a type that several threads share.

**A step that gives nothing away.** Every atomic step takes a claim to what the thread sends (`mach.atomic.step`). A step
that sends nothing needs a claim to nothing, and one that takes nothing gives such a claim back:

```
let (_, xt, nothing) = no_claim<HeapStake, Heap>();
let old = fetch_add(p, 1, Relaxed {}, .., nothing, ..);
```

**A step beside a lent claim.** `Arc::clone(&self)` has its own handle only on loan. What it takes in the step is right
only together with that handle, and the handle must still be there afterwards:

```
let mine = exchange_beside(&handle, taken, y, ok);
```

**The stake of a lent claim.** `holding(c)` turns a claim to a state into a claim to its stake, and uses `c` up. `&self`
needs the same for a loan.

## Design

| Function | What it does | What the caller proves |
|---|---|---|
| `no_claim()` | makes a claim to the empty stake | nothing |
| `end_claim(h)` | gives up a claim | that its stake is the empty one |
| `exchange_beside(&b, h, y, ok)` | makes of `h`, a claim to `x`, a claim to `y` | that `join(b, x)` to `join(b, y)` is an exchange (`corp.trait`) |
| `holding_of(&c)` | lends the claim to the stake of `c`'s state | which stake that is |

All four are erased.

**Why they are right.** The empty stake joined with any other gives that other one, so the books see no difference. For
the exchange, the books hold for `join(b, x)` and every rest, and so afterwards for `join(b, y)` and every rest. `b` is
lent, so nobody changes it in between.

Whoever owns another claim `b` in the same books can do the first three already. For `no_claim` split `b` into itself and
nothing, for `end_claim` join the two, and for the exchange join, exchange and split. The new functions do the same
without owning one.

**No value gets lost.** The empty stake owns nothing (`corp.owns`), so a claim to it is never the claim to a value. An
exchange beside `b` may leave `b` as the only owner of a value. The books still hold for the joined stake, so the value
has an owner, and `b` is on loan, so somebody still has it.

**Several threads** may exchange beside the same lent claim at once. Each exchange is right for every rest, so also for
what the others hold at that moment, and none of them changes `b`.

**x86-64, a revision of RFC 0168.** That RFC describes how a backend keeps a `Relaxed` read before later stores: a piece
of inline assembly that takes the value read, and that is empty on x86-64. There, the build uses a fence for the compiler
alone instead: `fence syncscope("singlethread") acquire` in LLVM and `__atomic_signal_fence(__ATOMIC_ACQUIRE)` in C. It
gives no instruction, and no later store moves before the read. This rests on what LLVM and the C compilers do: their
manuals promise it only towards a signal handler on the same thread. The piece of assembly also forced the value into a
register, so that a count became `lock xadd` and a test where Rust has `lock inc`. ARM keeps the assembly with its
branch.

## Rules

| Rule | Examples |
|---|---|
| `corp.trait` | `litmus-packages/threads/claim-to-nothing.accept.json`, `litmus-packages/threads/claim-given-up.reject.json`, `litmus-packages/threads/exchange-beside-a-loan.accept.json`, `litmus-packages/threads/exchange-beside-another-loan.reject.json` |
| `corp.claim` | `litmus-packages/threads/stake-of-a-loan.accept.json`, `litmus-packages/threads/stake-of-a-loan-unproved.reject.json` |
| `env.birth` | `litmus-packages/threads/claim-to-nothing.accept.json`, `litmus-packages/threads/claim-given-up.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Four functions in `foundation::corp`. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | A claim stays linear. Only one to the empty stake can be given up. |
| Erasure and runtime behavior | All four are erased. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | One new row, `trusted.claim-steps`, and an addition to `trusted.atomics`. The build proves the first three functions in the Lean machine model, for one thread. |

## Alternatives

**Lend a claim to nothing with every handle.** Then `Arc` would carry one more claim that says nothing, in every function
and proof.

**Write them in std for each Corp.** std has `claim_nothing` and `forget_claim` for the Heap, written without new trust: they
make a block of no bytes and split its claim. They aren't erased, and each Corp would need its own. The build can
replace them with the new ones.

**A second form of each atomic step that sends nothing.** Twelve more trusted functions in place of one.

## Prior art

Iris, a logic for concurrent programs, has the first two as a rule for its unit element, and proves the third from the rule that
a resource may be updated together with a frame.

## Unresolved questions

None.

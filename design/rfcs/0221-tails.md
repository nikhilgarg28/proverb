# RFC 0221: A value with a tail whose length is known at run time

- **Status:** draft
- **Issue:** issues/tails.md
- **Supersedes:** none

## Summary

This RFC adds a std type for a block that starts with a value of one type and goes on with a number of elements that is
chosen when the block is made. A pointer to such a block is one word. The language itself doesn't change.

It is the second half of what LevelDB's skip list needs. [RFC 0217](0217-cells.md) is the first: it lets the links in a node
be ordinary atomics. This RFC lets each node have its own number of them.

**State of this draft.** A fresh reader found the design sound, and two things missing that its own examples need. Both are
added, with some conditions that were not written down. A skip list written this way has run on three backends, with stand-ins for
the trusted parts.

## Motivation

A node of a skip list has a key and between 1 and 12 links. Most have one:

```c
struct Node { Key key; std::atomic<Node*> next[1]; };   // LevelDB: really `height` links, behind the struct
```

Our types can't say that yet. Each thing that they can say has a cost:

| Form | Cost |
|---|---|
| `[Atomic<..>; 12]` in every node | 96 bytes of links per node, of which 11 are used on average |
| A pointer to a separate array of links | A second block, and one more load at each step |
| A slice of links with its length | A link is then two words, and there is no atomic step on two words in general |

In C and C++ the number isn't kept anywhere. The code knows that a node reached on level 3 has at least 4 links, and an error
there reads beyond the block. Here that knowledge is a proof beside the link, and costs nothing at run time.

## Design

### The type

```proverb
pub trait Tail {
    type At<i: Nat>;                                                   // what element `i` is
    fn first<i: Nat>(j: usize) -> Self::At<i> needs(@(j === i));       // what it starts as
    ..                                                                 // a proof that all have one size
}

#[derive(Copy)]
pub struct TailRef<k: Lifetime, H, R: Tail, n: Nat> { .. }             // one address

impl<k: Lifetime, H, R: Tail, n: Nat> TailRef<k, H, R, n> {
    fn head(self) -> &H needs(&Alive<k>);
    fn at<i: Nat>(self, j: usize) -> &R::At<i> needs(@(j === i), @(i < n), &Alive<k>);
}
```

`TailRef<k, H, R, n>` is to a head with a tail what `Ref<k, T>` is to a `T`. `n` exists only for proofs.

The type of an element may depend on its place. That is what a skip list needs: the link on level `i` leads to a node that has a
level `i` too.

### The skip list's node

```proverb
struct Entry { key: Key, value: Value }

#[derive(Phantom)] struct Links<k: Lifetime> {}
impl<k: Lifetime> Tail for Links<k> { type At<i: Nat> = Atomic<Option<Link<k, i>>>; .. }

// A node with a level `i`. How many it really has, only the proof knows.
#[derive(Copy)]
struct Link<k: Lifetime, i: Nat> { n: Nat, node: TailRef<k, Entry, Links<k>, n>, has: @(i < n) }
```

`n` and `has` have no bytes, so a `Link` is one address and fits in an `Atomic`. Following one gives a node *and* the proof that it
has the level it was found on. Going down a level needs only that `i - 1 < n` follows from `i < n`:

```proverb
fn next<k: Lifetime, i: Nat>(x: Link<k, i>, level: usize) -> Option<Link<k, i>> needs(@(level === i), &Alive<k>) {
    x.node.at<i>(level).load(Acquire)
}
```

Reading a level that the node may not have is an error when compiled.

### Making a block

The function that makes the block gets the number at run time. It works out the size, moves the head in, calls `first` for each
element, and gives a `TailRef` with a proof that its `n` is that number. Without the proof nobody could show `i < n`, and no link
could be made:

```proverb
fn put_with_tail<H, R: Tail>(&mut self, head: H, height: usize) -> Option<(n: Nat, t: TailRef<k, H, R, n>, is: @(height === n))>
    needs(&Alive<k>);
```

Where the memory comes from is the first open question below. The examples write `Room<k>` for whatever gives it. It is lent with
`&mut`, and `compare_exchange` isn't there for links, so this serves one writer beside many readers, as in LevelDB. Several
writers need more than this RFC has.

Nothing is dropped when `k` ends. So the head and the elements must be types for which being dropped does nothing. A `Vec` as a
key is refused, since its memory would leak. LevelDB's keys are slices in the same arena, which is fine.

Lending the block is sound under three conditions, which the rule states. It uses up the whole claim to the block. The memory is
reused only after `k` has ended. And what lay in the cells then is lost.

### What stays out

- **An owner that frees one block.** A `TailBox` would have to know the number when it frees the block, so it needs a second word
  or a head that tells it. Nothing on our list needs one yet.
- **Plain elements that change.** A `TailRef` lends only with `&`. What changes lies in a cell.
- **C headers.** A struct from C with a flexible array member, `T next[];`, has this layout. Importing it as a `TailRef` belongs in
  RFC 0115's rules and can follow.

## Rules

The proposed text is in [spec/221-proposed-tails.md](../../spec/221-proposed-tails.md). The examples are on paper.

| Rule | Examples |
|---|---|
| `std.tail.trait` | `litmus-packages/tails/links-by-level.accept.json`, `litmus-packages/tails/elements-of-two-sizes.reject.json` |
| `std.tail.ref` | `litmus-packages/tails/links-by-level.accept.json`, `litmus-packages/tails/element-beyond-the-tail.reject.json`, `litmus-packages/tails/head-changed-behind-a-tailref.reject.json` |
| `std.tail.new` | `litmus-packages/tails/head-that-frees-memory.reject.json`, `litmus-packages/tails/head-that-must-be-ended.reject.json`, `litmus-packages/tails/node-of-any-height.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One std type and one trait. No new kind of type |
| Contracts, logic and proofs | The model of a `TailRef` is that of its head, as for `Ref`. Nothing is known of an element but its type, not even the id of a cell in it |
| Ownership and permissions | As `Ref<k, T>`: a claim that lasts until `k` ends |
| Erasure and runtime behavior | One address. `n` and the proofs have no bytes |
| Modules, compilation and caching | None |
| C interoperability | The layout is that of a C struct with a flexible array member |
| Diagnostics | "this needs `3 < n`, and nothing here says how many elements `node` has" |
| Trust model and Lean model | See below |

**Trusted:** that `head` and `at` give valid places while `k` lives, as `Ref`'s `deref` is today, and the step that lends a finished
block for `k`. It may be possible to prove the second from the Heap's claims to the head and to each element. That hasn't been tried.

**What has been tried:** the skip list with `Link` as above, `TailRef` as a std type and stand-ins for what is trusted or proved in
it. It gave the right results on the C, Cranelift and LLVM backends, on one thread, with 30,000 keys. Three runs each with LLVM, in
ns per operation:

| | Insert | Lookup |
|---|---|---|
| `TailRef` with a proof beside each link | 194 to 207 | 214 to 227 |
| The tail as the last field of a struct (the trial for RFC 0217) | 194 to 196 | 215 to 217 |

So the two forms cost the same. The trial wrote `first(j: usize) -> At<{ j }>`, which the rule `types.param.index` doesn't allow in a
signature, and it ran into two gaps of the compiler: a `match` on a link whose level is a local variable is refused, so each loop
sits in a function that has the level as a parameter, and `Link { n, .. }` with a parameter `n` has to be written `Link { n: n, .. }`.

**To try first in the build,** because each could change the design:

- The proof that all `At<i>` have one size. For `Links` it is about a type that leads back to `Links`. If the checker can't do
  it, this proof becomes a trusted part of `Tail`.
- `Send` of a `TailRef` whose elements hold links to nodes of the same type. The rule for `Send` has to accept that circle
  through an associated type, as it does for a `Ref`.

## Alternatives

- **A tail as the last field of a struct,** as in C, with `x.next.load(i, Acquire)`. It reads best. But such a struct has no size
  that its type tells, so it can't be moved, stored or held by value, and every rule about types has to say so. It also needs a
  rule by which a node with five links may be used as one with three. With `Link` nobody needs that rule. A later RFC can still
  add it as a short form for `Link`, but not as a conversion that changes `n`.
- **A special type for skip list nodes.** Smaller, and of no use for a hash table's bucket or a B-tree's node.
- **`Ref<k, [T]>` with a head as element 0.** The head has another type, and the reference is two words.

## Prior art

- **C:** flexible array members, `T next[];`, and before them the `next[1]` that LevelDB uses. The length is up to the programmer.
- **Rust:** a struct may end in `[T]`, and a reference to it is two words. Crates such as `triomphe` (`ThinArc`) and `thin-dst`
  keep the length in the block to get one word. crossbeam's skip list uses a zero-length array and `unsafe` pointer steps.

## Unresolved questions

In [issues/tails.md](../../issues/tails.md), with recommendations:

1. Where does the memory of a block come from?
2. A std type (recommended), or a tail as a field of a struct?

The build: `TailRef` in std with its trusted functions, the two compiler gaps, then the skip list of the LevelDB port with several
readers and one writer.

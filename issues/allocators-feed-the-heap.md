# Allocators feed the Heap; containers take an allocator

- **Kind:** decision
- **Status:** open
- **Blocks:** `Box` and `Vec` over an allocator; RFC 0082 build step 1e (environment and allocator binding)
- **Rules:** `env.fresh`, `corp.adopt`, `env.birth`, `heap.bytes`, `mem.alloc.trait`, `mem.containers`

## Question

Accept [RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md): a
trusted declaration gives a `Fresh` block, a Corp adopts it, and `Box` and
`Vec` take an allocator whose memory the Heap keeps.

## Decisions

| | Question | Recommendation |
|---|---|---|
| D1 | Memory reaches a Corp only through `adopt`, or RFC 0082's trusted Share-giving declarations stay as a second way | Only through `adopt`: one path, and `env.birth` no longer states facts about a Corp's books |
| D2 | `Allocator` methods keep `&mut self`, or move to `&self` | Keep `&mut self`: the first version has no interior mutability; `&self` needs the RFC that adds it |
| D3 | Containers store their allocator, or keep chapter 9's form (RFC 0003 F16, D6): only its identity, the allocator given to each call | Store it: `drop` can't get a non-`Fungible` allocator through `needs` (D45), so the other form must be ended by hand; a zero-sized allocator costs nothing |

## Log

### 2026-12-19, project thread "Build the sequential machine model up to Heap"
Nikhil chose (card, 18:51Z) that `Box` and `Vec` be generic over the
allocator, and that generality over the Corp wait
([containers-generic-over-corp](containers-generic-over-corp.md)).
RFC number 0090 from the coordinator.

### 2026-12-19, PR #331
An adversarial review found 16 problems, 6 High: editable `Fresh` size,
`release` trusting the caller's size, `from_grant` shrinking a block,
no origin on `Fresh`, `Block` from C without sealing, and `&self` with no
interior mutability. The draft now keeps size, alignment and origin
private in `Fresh`, `Born` and `Bytes`, makes `into_grant` exact with a
`Spent` remainder, drops `Block` from C bindings, and recommends `&mut
self`.

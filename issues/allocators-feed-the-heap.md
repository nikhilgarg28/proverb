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
| D2 | `Allocator` methods take `&self` or `&mut self` | `&self`, as Rust's, so one arena serves many containers |
| D3 | Containers store their allocator, or store only its identity and take it at every call (chapter 9) | Store it, so containers implement `Drop`; a zero-sized allocator costs nothing |

## Log

### 2026-12-19, project thread "Build the sequential machine model up to Heap"
Nikhil chose (card, 18:51Z) that `Box` and `Vec` be generic over the
allocator, and that generality over the Corp wait
([containers-generic-over-corp](containers-generic-over-corp.md)).
RFC number 0090 from the coordinator.

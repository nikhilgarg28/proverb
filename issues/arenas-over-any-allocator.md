# Arenas over any allocator

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing; std on main has this arena
- **Rules:** `mem.alloc.arena`, `heap.bytes`, `heap.grants`, `mem.alloc.id`, `mem.alloc.trait`, `mem.alloc.block`, `mem.alloc.ledger`, `mem.containers.release`, `perm.fungible.held`, `perm.rules.validate-two.borrowed`, `core.check.trait`

## Question

Accept [RFC 0152](../design/rfcs/0152-arenas-over-any-allocator.md)? It revises
the arena of [RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md), which
was accepted with an older text than the one that was built.

## Options

- **Accept.** The specification then says what std does.
- **Change a choice below first.** Each can still change, at the cost of
  reworking the arena in std.
- **Reject.** The arena in std would have to go back to a first page of the
  caller's and later pages from C's allocator only.

Recommendation: accept.

## Decisions

| | Question | Answer |
|---|---|---|
| A1 | Where does an arena take its pages from? | Any allocator its caller gives it. Owner, 2026-12-24 01:07Z |
| A2 | What does the trusted rule about two borrowed Shares say? | They are one, or their join is valid; the old rule is derived. Owner, 2026-12-23 11:15Z |
| A3 | May a type's trait members name that type's index? | Yes. Owner, 2026-12-23 15:32Z |
| A4 | Does an arena own its page allocator, or ask for it through `needs`? | Open. Recommended and built: it owns it |
| A5 | What does `reset` keep? | Open. Recommended and built: the page it lends from, and the caller's |
| A6 | How does an arena end that was given a page? | Open. Recommended and built: `finish_in`, which gives the page back; `finish` is refused |
| A7 | How is an allocator identified? | Open. Recommended and built: by an `Issuer`, in place of RFC 0090's `AllocId` and `direct`; `Bytes` no longer names its source |

## Log

### 2026-12-24, project thread "Build arenas in std"
The owner asked for a good general arena if std has one, and chose A1 on a
decision card. They asked whether an arena has to store its allocator (A4) and
were told why, and that the owned form would be built.

### 2026-12-26, project thread "Build arenas in std"
RFC 0090 was accepted on 2026-12-25 with the older text of its arena, while the
build had the general one. An accepted RFC does not change, so the difference is
now RFC 0152.

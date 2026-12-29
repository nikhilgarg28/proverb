# Accept the example of a fact about a list through `Box`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision of 2026-12-26 (PR #791)
- **Blocks:** removing its exception from the source rejection test
- **Rules:** `mem.containers`, `types.snapshot.recursive`

## Question

`litmus/mem-containers/linked-list-value.reject.prvb` came with
[RFC 0090](../design/rfcs/0090-allocators-feed-the-heap.md) and asks whether a
fact can read a field of a struct that holds itself through `Box`. It expected
`P0312`, because such a struct had no snapshot type then.

[RFC 0108](../design/rfcs/0108-recursive-types-in-proofs.md) was accepted
later. It opens with the same program and gives the struct a snapshot type,
and the compiler now accepts the example. May the example become an accepted
one?

| Option | What it means |
|---|---|
| (a) Rename it to `linked-list-value.accept.prvb` and drop its error | The example says what RFC 0108 says. Recommended |
| (b) Keep it as it is | It contradicts `litmus/types-recursive/list-fields.accept.prvb` |

## Log

### 2026-12-25

Raised by the build of RFC 0108. Until this is decided the example keeps its
text, `chapter13_rejections.rs` expects the compiler to accept it, and
`litmus_marks.txt` records that.

### 2026-12-26

The owner chose (a). The example is `linked-list-value.accept.prvb` now, and
the exception and its record are gone.

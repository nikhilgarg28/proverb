# Owning a vector spare-capacity reservation

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval of RFC 0077
- **Rules:** `partial.reserve`

## Decision

Move the vector into Reserve. Lend the slots, restore the mixed range, and
commit exactly the known prefix. A short read commits its actual count.
On a failure that wrote nothing commit zero. On a failure that reports a
partial count commit that count or consume the initialized payloads.
Drop of an owning plain reservation cannot repair a moved-out caller.
Deallocation still requires the correct allocator. Validate sparse holes,
abort, early return, destruction and zero-sized elements.

## Alternatives

A separate grow_len call cannot justify a previous borrow ending with
a broken invariant. A hidden bitmap would introduce unnecessary stores.

## Log

### 2026-12-13

The owner approved the slot-first design with designated companions and
no implicit loss of linear or destruction obligations. The structural
trait is named Partible. See [RFC 0077](../design/rfcs/0077-partial-reserve.md).

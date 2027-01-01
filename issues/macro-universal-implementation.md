# Universal implementations after retiring derive impl

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision, 2027-01-01 08:24Z
- **Blocks:** retiring the old syntax and migrating the RFC 0124 recursion example
- **Rules:** `gen.impl.no-blanket`, `gen.derive.impl`, `gen.recursion`, `life.lend`

## Question

How should a trait declare its single implementation for every type?
The lifetime library needs this for Lend and LendMut. The decided
`litmus/gen-recursion/implementation-for-all-types-grows.reject.prvb`
also uses it for a user trait Relay. Rejecting the spelling at parse time
would mask the P0237 recursion error that the example requires.

One option is to spell the existing exception `universal impl<T> Relay for T`
in the trait's module. Preserve the single-implementation restriction,
direct dispatch and recursion check. This is independent of macro derives,
which apply only on request. A second option is to reserve universal
implementations for the lifetime library and replace the user example
with an alternative that still exercises open dispatch.

## Log

### 2027-01-01
Found while reconciling the RFC 0016 handoff with landed RFC 0124.

### 2027-01-01 08:24Z
The owner chose `universal impl` for the unique implementation in the
trait's module. Migrate Relay, Lend and LendMut and preserve P0237.

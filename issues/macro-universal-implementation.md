# Blanket implementations after retiring derive impl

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

## Log

### 2027-01-01
Found while reconciling the RFC 0016 handoff with landed RFC 0124.

### 2027-01-01 08:24Z
The owner asked to preserve the single implementation for Relay, Lend
and LendMut and the recursion error P0237.

### 2027-01-01 17:06Z
The owner superseded the proposed keyword. Use `impl<T> Trait for T`
under RFC 0244. The macro draft leaves that rule to its own RFC.

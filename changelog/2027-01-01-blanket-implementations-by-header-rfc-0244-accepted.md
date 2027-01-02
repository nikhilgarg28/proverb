# Blanket implementations by header (RFC 0244, accepted)

2027-01-01

An implementation may now use a bare type parameter as its receiver.
Previously only a derived trait could supply one implementation for
every type. Compare complete headers for overlap, ignoring bounds.
Plain trait bounds may only be on the implemented parameter. A
same-receiver step that needs the new allowance cannot be in a cycle.
Core checks the chosen implementation and its premises even at an
abstract receiver. `Lend` and `LendMut` now use blanket implementations.

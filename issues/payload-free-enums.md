# May a named arm return the payload-free linear enum it matched?

- **Kind:** decision
- **Status:** open
- **Blocks:** implementation of RFC 0239
- **Rules:** `values.match.move`

[Nikhil decided](https://github.com/nikhilgarg28/proverb/issues/1266#issuecomment-8275725705)
that naming every variant consumes the enum. Does consumption occur
before the selected arm runs? For `#[derive(!Discard)] enum U { A, B }`,
`match x { U::A => x, U::B => x }` works today. [RFC 0239](../design/rfcs/0239-payload-free-enums.md)
recommends refusing it at arm entry. The alternative allows an arm
to transfer x itself and consumes it on exit if it is still present.

## Log

- 2027-01-01: Nikhil settled consumption after naming all variants.
  The question of using the scrutinee inside the arm remains open.

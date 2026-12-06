# Consumption of an explicitly linear enum in a fieldless constructor arm

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on 2026-12-06
- **Rules:** `values.match.move`, `values.open.owned`

The existing compiler acceptance test in
`compiler/crates/elab/tests/ui/linear` declares
`#[derive(!Discard)] enum Ticket { Seat(u32), Standing }`. Its `redeem`
matches a ticket place, returns the bound row in the `Seat(row)` arm and
returns zero in the `Standing` arm. The latter binds no value.

Does spelling a fieldless constructor consume the ticket in that arm?
The written per-arm move rule keeps the ticket there, so returning zero
would abandon a linear value. Returning the original ticket would work.
Moving the whole into a value-producing scrutinee, `match { t } { … }`,
would make the consumption explicit. An alternative is for a named
fieldless constructor to count as explicit by-value destructuring. That
would admit the existing program and prohibit returning the original ticket
in that arm. A wildcard still binds nothing under either approach.

## Log

### 2026-12-05

Raised while comparing path-specific moves with the compiler's existing
positive test. Until the owner chooses, the compiler keeps the existing lowering of mixed
source matches that explicitly name a fieldless constructor. A wildcard in
that position uses the new per-arm ownership check.

### 2026-12-06, owner decision

Keep the ticket unless explicitly moved. A fieldless constructor on a
place binds nothing and keeps the original value available in that arm.
The arm must still satisfy the ordinary ownership rules for the value.
An explicit whole-value scrutinee such as `match { ticket }` moves the
ticket before selecting the arm. This confirms `values.match.move`.

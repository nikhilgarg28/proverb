# The name and shape of the number that recursion counts down by

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision of 2026-12-26 (RFC 0154, PR #825)
- **Blocks:** the last step of RFC 0108
- **Rules:** `types.logical.size`, `types.snapshot.size`, `types.group.size`

## Question

RFCs 0031 and 0108 give each type a function `size`.
[RFC 0154](../design/rfcs/0154-measure-of-a-value.md) changes it.

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | What is it called? | `measure`, decided by the owner on 2026-12-26 | |
| M2 | May a type have a member of that name? | Yes, and it wins, decided by the owner on 2026-12-26 | |
| M3 | Which functions does `measure_by` take? | (a) One for each type parameter whose values the type holds. (b) One for each type parameter | (a): with (b) every `Box` needs a function for its allocator |
| M4 | What does an array count? | (a) The list of its elements. (b) Nothing | (a): `struct Hold<T> { items: [T; 2] }` holds values of `T`, and with (b) the function for them would never be used |

## Log

### 2026-12-26

The owner decided M1 and M2 in the project thread, answering whether a type may
still have a method called `size`.

The owner accepted RFC 0154 at 05:28Z, and with it (a) for M3 and for M4.

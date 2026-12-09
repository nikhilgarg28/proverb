# Operator traits

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0037; std's `ops` and `cmp` modules; operators on non-primitive types in type checking and elaboration
- **Rules:** `ops.trait`, `ops.trait.shape`, `ops.trait.forms`, `ops.trait.prim`, `ops.trait.compound`, `ops.index.trait`, `ops.trait.given`, `ops.trait.compare`

## Scope

RFC 0003 makes every built-in operation proved and gives the integer types
methods that take an assurance. RFC 0036 gives the core's primitives a
proof slot, `by`. Nothing yet says what an operator means on any other
type. [RFC 0037](../design/rfcs/0037-operator-traits.md) binds each
operator to a trait member of `std` that follows the same pattern.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| O1 | Which traits take an assurance | (a) every operator trait, including `&`, `\|`, `^`, `>>`, `!`, whose integer implementations owe `true`; comparisons take none; (b) only those whose integer operation can fail | (a): one rule for every operator, and a user type's `&` may well have a bound |
| O2 | What a trait says of the result | (a) a logic member giving the exact result, `add_value(a, b)`, and `gives(@(r === add_value(a, b)))`; (b) a relation, `add_rel(a, b, r)`; (c) nothing | (a): generic code can then prove things about sums, and `linear` sees an equation |
| O3 | How an explicit proof is given | (a) a provided member per trait, `a.add_by(b, h)`, `v.index_by(i, h)`, with `h` a proof of the bound alone; (b) only the call with named entries, `a.add(b) # {bound: Proved::given(h)}` | (a): the entry is a disjunction with `Proved::exempt()`, so (b) makes every writer wrap the proof |
| O4 | Operand types | (a) `Add<Rhs = Self>` with an associated `Out`, as Rust; (b) `Self` only, `Out = Self` | (a): needed for `Instant - Instant = Duration` and for shifts by `u32` |
| O5 | Compound assignment | (a) `x op= e` is `x = x op e`, no trait of its own; (b) `AddAssign` and the rest | (a): fewer traits now; an in-place trait can come later for large values |
| O6 | The associated type's name | (a) `Out`, as `ops.index` already writes; (b) `Output`, as Rust | (a): one spelling in std |
| O7 | `Index`'s permission parameter `P` | (a) kept from `ops.index`; (b) dropped | (a): a reader through a reference needs it |
| O8 | Comparison members | (a) `ne`, `lt`, `le`, `gt`, `ge` are provided members of `PartialEq` and `PartialOrd`, which operators call; (b) operators call `eq` and `partial_cmp` and compare the result | (a): an implementation can make `<` cheaper than `partial_cmp` |

## Log

### 2026-12-09

The owner decided the principle: a primitive takes its proof with `by`
(RFC 0036); every other operator goes through a std trait whose natural
form is `Proved` and finds its proof in scope, with members of reasonable
names for the asserted form and for an explicit proof. For `Index`, the
member is `index` (as Rust), `at` goes, and a total `get` returning an
`Option` stays as an ordinary method.

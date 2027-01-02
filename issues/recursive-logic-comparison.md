# Recursion through two matches and opening one layer of a recursive call

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.fn.total`, `logic.fn.total.nested`, `logic.unfold.scope`, `logic.hole.fact`

## A smaller argument under a second match

```rust
#[derive(Logical)]
enum Chain { End, Link(bool, Chain) }

logic fn skip(xs: Chain) -> bool {
    match xs {
        Chain::End => true,
        Chain::Link(x, rest) => match rest {
            Chain::End => true,
            Chain::Link(y, tail) => skip(tail),
        },
    }
}
```

Rust refuses the generated version (`nested_match_true`, named `last`
there) with P0300. Lean accepts it. The first match exposes `rest`
as a direct field of `xs`. The second exposes `tail` as a direct field
of `rest`. Both fields have the type of the same parameter. Calling
the function on `xs` itself is refused by both checkers.

The same descent can be written in one pattern,
`Chain::Link(_, Chain::Link(_, tail)) => skip(tail)`. The compiler can
find the order in either spelling. Its recursor gives the arm a result
for `rest` only. Lowering still needs a way to obtain the result for
`tail` from the existing kernel primitives. The driver's
`nested_direct_fields_count_as_descent` checks that P0312 is reserved
for a call that fails the order test.

## Which equation does one opening give?

Use the same `Chain` declaration and check each goal separately.

```rust
logic fn last(xs: Chain) -> bool {
    match xs {
        Chain::End => true,
        Chain::Link(x, rest) => last(rest),
    }
}

logic fn one_layer() -> @(unfold!(last(Chain::Link(true, Chain::End))) === last(Chain::End)) { _ }
logic fn no_extra() -> @(unfold!(last(Chain::Link(true, Chain::End))) === true) { _ }
```

The known constructor selects the second arm. The right side of the
equation is then `last(Chain::End)`. Lean accepts `one_layer` and
refuses `no_extra` because the inner call is still opaque. Rust gives
P0312 for the first and accepts the second. Both equalities are true
on evaluation. The difference concerns what a hole can use from a
single written opening.

## Structural descent on two parameters

```rust
#[derive(Logical)]
enum Chain {
    End,
    Link(bool, Chain),
}

logic fn f(x: Chain, y: Chain) -> bool {
    match x {
        Chain::End => match y {
            Chain::End => true,
            Chain::Link(a, b) => f(x, b),
        },
        Chain::Link(a, b) => f(b, Chain::Link(a, y)),
    }
}
```

Both checkers accept `lexgrow` under RFC 0257. The first call keeps `x` and shortens `y`. The second
shortens `x` but grows `y`. The pair decreases lexicographically, so
the function terminates.

[Nikhil decided](https://github.com/nikhilgarg28/proverb/pull/1354#issuecomment-8299047199)
to allow this pair of calls on 2 January 2027 at 04:33 UTC.
At 05:16 UTC they [accepted](https://github.com/nikhilgarg28/proverb/pull/1367#issuecomment-8299632739)
[RFC 0257](../design/rfcs/0257-structural-order.md) for any number of
parameters. One order must work across all calls, regardless of match
order.

### Match order resolved by RFC 0257

Matching `y` first in `lexgrow2` leaves the order `x, y` valid.
Both checkers accept it. In `loop1` neither order works. Rust reports
P0312 and Lean refuses it at `logic.fn.total`. The shared comparison
also checks all six match orders on three parameters, with and without
a cycle in the required order.

An opening can select a known outer constructor even if an inner
parameter is unknown. For example, in
[`repeated-match-open`](../litmus/types-logical/repeated-match-open.accept.prvb)
the `Off` arm returns 5 without inspecting the list. The compiler keeps
the written recursors whenever they suffice. When descent requires a
different nesting, opening can still get stuck on an unknown earlier
parameter in that order. The checker can then miss a proof available
by the written equations.

## Log

### 2027-01-02, PR #1354

The shared comparison reproduced these differences with both values
of the Boolean literal. It checks the direction of each difference and
the diagnostic for each refusal. The [review](https://github.com/nikhilgarg28/proverb/pull/1354#issuecomment-8297873046)
specifies one layer and permits descent through a second match.

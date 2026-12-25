# Iteration: what is left

- **Kind:** design
- **Status:** open

## Question

Iteration, what is left: what `next` states about an item, iterators that own a linear buffer, and facts and final values across a `for`

## Where

[design/iteration.md](../design/iteration.md)

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### Slice iteration follow-up

The range loop below checks for `s: &[u32; 4]`, but for a dynamic slice
the body reports P0312 on the index. A guard `if i >= s.len() { continue; }`
suffices. Investigate whether the proof search can connect the range's
entry end to the dynamic length across `within` and `step`.

```
fn read(s: &[u32]) {
    for i in 0usize..s.len() {
        let _item = s[i];
    }
}
```

A second issue arises when an iterator's permission is an associated
type on a generator. The ordinary `from_fn` adapter works with manual
`next()` calls on the slice generators. When elaborating a loop,
`within_start` still contains a free `F::Generate::Needs::model`.
The scoped adapter explicitly binds the generator permission to
`Alive<k>`. Once the general witness instantiation handles that
associated type, the two adapters can share an implementation.

With a shared slice handle, `let mut it = r.iter().enumerate();`
followed by `it.next()` checks. Both `for pair in r.iter().enumerate()`
and a destructuring head currently report P0200 on the loop. This also
happens with `.copied()` before `.enumerate()`.

### Range and tuple loop fixes

The dynamic loop above now checks without an extra guard. Proof search
keeps the symbolic projection of the original end. An unrelated upper
bound still requires proof. A separate parameter `n` with a proof
`n === s.len()` is not yet handled automatically in `0usize..n`.

The shared and mutable iterators now check with `enumerate()` and a
destructuring loop head. Tuples nested inside `Option` use the model
of each component, including the model of a reference. The permission
issue with generic `from_fn` above remains open.

### Symbolic end parameters and generator permissions

For a shared slice the entry end of a range now connects to a separate
parameter. Both equality and an upper bound suffice. No automatic bound
is available if the parameter is unrelated or may exceed the length.

```
fn prefix(s: &[u32], n: usize) needs(@(n <= s.len())) {
    for i in 0usize..n {
        let _item = s[i];
    }
}
```

The two projections of a constructed pair reduce during arithmetic proof
search. This exposes the original end even when it is the second field.
Core checks the reduction by conversion.

For `from_fn`, an implementation of `Generate` supplies its associated
types even when its witness carries no logical methods. Instantiating
`Iterator::Needs` from the selected generator now checks a loop using
`Alive<k>`. Giving the caller only `Alive<j>` for a distinct lifetime
still fails. This also works with a generator requiring only `()`.

Keep the separate question of iterator contracts open. Neither the
generic adapter nor `Scoped` proves an element relation or a decreasing
count from the present `Generate` signature. The exact-chunk remainder
methods also access the cursor inside `Scoped` directly. A common adapter
must preserve that access without exposing the cursor to arbitrary
mutation by clients.

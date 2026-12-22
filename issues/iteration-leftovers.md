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

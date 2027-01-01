# A generic `prop` that holds a snapshot is refused with P0907

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.prop.build`

## Question

Why does the proof checker refuse a right proof of a declared proposition with
an arm that holds a `Snap<T>` of its type parameter?

```
prop R<T: ?Discard + ?Send>(x: Nat) { Cell(old: Snap<T>) => { x === 1 } }
logic fn more<T: ?Discard + ?Send>(x: Nat, old: Snap<T>, a: @(x === 1)) -> @(R<T>(x)) {
    R::Cell(old) @ a
}
fn main() {}
```

`proverb check` says P0907, "logical argument has the wrong type". With
`old: Nat`, with a `prop` over `Snap<u32>`, and with `T: Logical` it passes.

## Log

### 2027-01-01, found while writing RFC 0247

A declared proposition takes one variable for each type parameter, where a
`logic fn` takes the type's snapshot and its model apart
(`Types::prop_head` and `Types::image` in `compiler/crates/elab`). The use
passes the model, and the arm asks for the snapshot. That is read from the code
and not tested by a fix. It refuses a right program, and accepted nothing wrong
in what was tried.

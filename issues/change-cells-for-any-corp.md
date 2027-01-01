# Change the type of stored values for any `Corp`

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0247, accepted 2027-01-01
- **Blocks:** `reinterpret_inner` on `Box` and `Vec`
- **Rules:** `corp.convert`, `corp.convert.values`, `heap.convert`, `reprchange.inner`

## Question

Should one trusted function change the type of a run of cells for any `Corp`, in
place of the one for `Heap`, as
[RFC 0247](../design/rfcs/0247-change-cells-for-any-corp.md) proposes?

## Options

1. *Recommended:* accept it. `convert_at` takes the place of `mem.coerce_cells`, `Heap`'s functions become proved code, and `Box` and `Vec` get `reinterpret_inner(map)`.
2. Widen the `Heap` function only. Less work, and a program's own `Corp` stays without it.
3. Leave it. Programs build a second container or lend the first one.

## Log

### 2027-01-01, Nikhil on the methods and on the general form

Nikhil chose the methods with a field map. They then asked which trusted
operation is needed, why it is unique to `Heap`, and that `Box` and `Vec` are no
special case. To the proposal of one function for any `Corp`: "Yes let's do the
more general corp rule". The precise rules are for Nikhil to accept.

### 2027-01-01 20:22Z, accepted

Nikhil chose "Accept it" on the card for RFC 0247. The build starts with the
Lean proof of `convert_at`.

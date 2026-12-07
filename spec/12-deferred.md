# 12. Not in this version

Each item below is absent from the language defined by chapters 1 to 11.
The second column says what a design for it would need.

| Feature | Needs |
|---|---|
| Invariants (shared mutable state behind a protocol) | A rule for opening an invariant around an atomic step. `Mutex`, atomics and reference counting all depend on it |
| Interior mutability | Invariants |
| Reference-counted pointers | Invariants |
| Threads | A way for a type to say it must stay on its thread, so that a function running closures on other threads can exclude it |
| Trait values (dynamic dispatch) | A representation for dictionaries at run time and a rule for laws on erased types. A collection of closures with different bodies needs them |
| A name for a closure's type, or a result type given only by a trait | Needed for a function to return a `move` closure |
| Facts kept across the steps of a `for` over an `Iterator`, and the final values of a collection walked by `&mut` | Stronger rules for final values in the lifetime library |
| Function pointer types with contracts | A named signature, so that such types are compared by name. A pointer generic in a lifetime waits on the same |
| `Slot<T>` and `Once<T>` as library cells in a `static`, replacing `static mut` | A function callable in a constant expression, to build a value with private fields |
| Mutable global state reached without a permission | Invariants |
| Seeing plain data as bytes in place; packed layouts and bit-fields; integers of other widths | A class of types with no padding and no invalid values, and rules for alignment |
| A proof procedure for equalities of fixed-width bit operations | The procedure itself; proofs about masks and shifts are by lemma until then |
| Green threads | Threads |
| Macros | A design ([RFC 0016](../design/rfcs/0016-macros.md), a draft) and an evaluator for compile-time code |
| Code run when the program is compiled (`comptime`, const functions) | Not planned in the form of `comptime`. Functions callable in a constant are open |
| `async` | Not planned |
| Unwinding | Not planned. A failure aborts |

## What works without them

- Exclusivity alone rules out data races among Proverb's own types, because
  with no interior mutability a `&` is read-only.
- Shared read access with a later return to exclusive access is expressed
  with fractional permissions ([mem.frac](09-memory.md)), with no reference
  count.
- Recursion over owned structures needs no first-class references.

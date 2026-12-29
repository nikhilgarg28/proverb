# Compare fixed arrays in test assertions

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Blocks:** direct comparisons in the B+ tree vector oracle
- **Rules:** `gen.std.equality`, `types.array`, `values.modes.operators`

## Reproducer

Checking this comparison produces P0300 for an operator on a
nonprimitive type. The example currently uses an element loop.

```proverb
fn same(a: [u32; 2]) -> bool { a == [1u32, 2] }
```

## Done when

Support equality and inequality through the comparison traits for
comparable elements. Check equal arrays, one differing element, empty
arrays and use after comparison. Reject incompatible element types and
lengths. Do not implement equality as a byte comparison.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-29, PR #973

The comparison now selects the library's ordinary `PartialEq` implementation
for arrays. Both operands are shared. The proof uses `list_equiv_reads`
to relate the element models in the prefix to equality of the whole lists.
One mismatch refutes equality. The loop stops at that mismatch. `Eq` also
works through a generic bound. The fix to keep const arguments in the
selection of a logical implementation has a separate test with two traits.

The driver tests named `fixed_array_comparisons` cover the original
expression, empty and nested arrays, a differing element, both operators
and a non-copyable element whose model ignores one field. That field
still has its original value after comparison. The rejection cases cover
unequal lengths, incompatible elements, the missing bound even at length
zero and a function promising equality while returning inequality.

The built-in `foundation` crate must also work with a replacement std
that has no `Index`. After the full suite exposed this dependency, I
changed the runtime reads to `project_element`, the same library-only
place projection used by the index implementation. Both physical bounds
remain checked by Core. The representation tests can now check only their
selected modules. The array function in
`litmus/type-numeric/aggregate-equality.accept.prvb` gains a typed tree.
Its neighboring slice comparison remains unsupported.

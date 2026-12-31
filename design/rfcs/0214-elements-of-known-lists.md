# RFC 0214: The kernel reads an element of a known list directly

- **Status:** accepted
- **Issue:** issues/elements-of-known-lists.md
- **Supersedes:** none

## Summary

In proofs an array is a list, and the kernel finds an element by walking the
list one cell at a time. A proof for each element of an array of 1,024 took 26
seconds. This RFC lets the kernel go from the writes to the element: it looks at
which operation made the list, and follows where the element at the index comes
from. That is about 300 lines of Rust that become trusted, with a row in
[the trust model](../TRUST.md). The value is the one that the definition of
`get` gives, so the same proofs are valid, and more of them are checked within
the limits on time and memory. The owner asked for it on 2026-12-30
([record](../decisions/kernel-reads-elements-of-known-lists.md)).

## Motivation

```proverb-loose
fn main() {
    let mut a = [0u32; 1024];
    a[0] = 5;
    a[1] = 6;
    // .. and so on
    a[1023] = 1028;
    prove!(a[0] === 5);
    prove!(a[1] === 6);
    // .. and so on
}
```

After the writes, `a` is `modify(modify(.., 1022, f), 1023, g)` in proofs. To
read the element at 5 of that, the kernel unfolded `modify` to a list with a
cell for each index up to the one written, for each write. The cost of one read
was the sum, over all writes, of the smaller of the two indices. Programs that
fill an array element by element, such as one that builds an array out of
`Slot`s, need just these proofs.

[An older issue](../../issues/element-value-of-large-array.md) is the same
problem with one element of `[42; 100000]`: 9 seconds.

A program that writes every element and then proves a fact about each one takes
this long to check, on a computer that ran other jobs too:

| Elements | `u32`, unfolding | `u32`, this RFC | `Slot<u32>`, unfolding | `Slot<u32>`, this RFC |
|---|---|---|---|---|
| 1,024 | 26 s | 0.3 s | 37 s | 0.3 s |
| 2,048 | not measured | 0.9 s | 100 s | 0.7 s |
| 4,096 | not measured | 2.5 s | not measured | 2.8 s |

Part of the gain is from proof search, which no longer reads the same terms again
for each goal and which changes no rule. With the rule alone, before that change,
`u32` at 1,024 took 1.8 seconds and `Slot<u32>` 7.5.

## Design

The rule is about `List.get` of the core. An index into an array or a slice is
that function in proofs, and so is std's `read_at`. An index into a logical
`List` is not: `l[i]` is std's `get` there (`logic.index.list`), which is the
first element of the rest of the list from `i` on, and which the kernel unfolds
as before.

The kernel evaluates `List.get(l, i)`, where `i` is a numeral, by the last
operation that made `l`:

| `l` | Its element at `i` |
|---|---|
| `Cons(x, r)` | `x` if `i` is 0, else the element of `r` at `i - 1` |
| `modify(r, j, f)`, `j` a numeral | `f` of the element of `r` at `i` if `j` is `i`, else the element of `r` at `i` |
| `replicate(n, v)`, `n` a numeral above `i` | `v` |
| `take(n, r)`, `n` a numeral above `i` | the element of `r` at `i` |
| `drop(n, r)`, `n` a numeral | the element of `r` at `n + i` |

It repeats this until it has the element. A step costs the same for every index
and builds no terms, but for the calls of `f`. If `f` ignores its argument, as
that of `a[j] = v` does, the kernel stops there, once it knows that `r` is longer
than `i`: a write past the end changes nothing. It finds that out from the same
operations and the empty list. It looks at no more than about twice as many
elements as it needs, since the rest of a list can be long, and keeps what it
found.

A list that was written many times is not followed write by write. For each such
list the kernel keeps the last write at each index, in a tree that the list with
one more write shares with it. So a read of an array costs nearly the same after
ten writes and after thousands.

When `l` is anything else, such as a variable, or a number is not known, the
kernel unfolds the definitions as it does today. So it also does for an index
past the end, for which there is no element.

The kernel follows an operation only if it is defined exactly as in the kernel's
own prelude: `List.get` first, then `modify`, `replicate`, `take` and `drop`,
each where it meets it. It already treats `/` and `%` of numerals in this way.

### Why it is sound

Each row of the table is an equation that follows from the definitions of the
operations by computation alone, for given numerals. The kernel returns what it
would have found by unfolding, sooner. So the Lean model does not change. What
is left to trust is that the Rust code computes the table.

Lean checks some of it again, by unfolding: CI gives it the proofs of std and of
the programs in `litmus/` and `examples/`. It does not see the proofs in a user's
program, and unfolding would take it too long for the large arrays that this RFC
is for.

[The trust model](../TRUST.md) gets this row:

| ID | Component | What it must get right | What would detect a violation | Discharged by |
|---|---|---|---|---|
| `trusted.kernel.list` (RFC 0214, accepted, being built) | The kernel's reading of an element of a known list (`logic.index.list.known`): about 300 lines that follow an index through writes, copies and ranges, and find the last write at an index | Computing `get` of a list at a numeral to what the definitions of `get`, `modify`, `replicate`, `take` and `drop` in the kernel's prelude give | The kernel's tests compare it with unfolding those definitions, for thousands of lists of up to eight random operations; CI has Lean check the proofs of std, `litmus/` and `examples/` again, by unfolding | Tested |

## Rules

| Rule | Examples |
|---|---|
| `logic.index.list.known` | `litmus/logic-index-list/element-of-a-large-array.accept.prvb`, `litmus/logic-index-list/element-of-a-large-array.reject.prvb`, `litmus/logic-index-list/element-after-writes.accept.prvb`, `litmus/logic-index-list/element-after-writes.reject.prvb` |

The examples are small enough that today's compiler gets the same verdicts, only
slower.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | The same proofs are accepted, sooner |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | Stored proofs do not change |
| C interoperability | None |
| Diagnostics | None |
| Trust model and Lean model | One more row, `trusted.kernel.list`. The Lean model does not change |

## Alternatives

- **Keep unfolding.** Nothing new is trusted, and arrays of more than a few
  hundred elements can't have a proof for each element.
- **Let proof search write the steps,** with library lemmas such as
  `modify_keeps`. Nothing new is trusted. Each read past `n` writes then needs a
  proof of `n` steps, which is found, stored and checked, and the default search
  gets another procedure for lists, which `logic.hole.narrow` rules out.
- **Another definition of lists,** such as a tree. `match` on a list and
  induction over one, which std's proofs use, would change with it.
- **A built-in array value in the kernel,** as Lean's kernel has for numerals.
  Reads would no longer look at each write. It is a new kind of term in the core's
  format, both kernels and every pass that walks terms.

## Prior art

Lean's kernel computes arithmetic on numerals with a library for large integers
and takes the result as the one that the definitions give. SMT solvers have the
same table as the axioms of their theory of arrays: a read past a write at
another index is a read of the array before the write.

## Unresolved questions

None. The build is a pull request of its own. Its tests compare what the
kernel reads directly with what it unfolds, for thousands of lists of up to eight
random operations.

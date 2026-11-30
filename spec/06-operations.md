# 6. Operations and control flow

## Proved and checked operations

r[ops.split]
A built-in operation that can fail is one of two kinds. If its precondition
is about the shape of its operands, it is *proved*: the precondition is an
obligation at the use, discharged as a hole, and no run-time check is
emitted. If it is about the magnitude of a result, it is *checked*: it tests
at run time and aborts.

| Proved | Checked |
|---|---|
| Index `v[i]` and slice `v[a..b]` | `+`, `-`, `*`, negation |
| Division and remainder: divisor is not zero | Narrowing integer conversion |
| Shifts: amount is less than the width | Signed `MIN / -1`, as an overflow |
| `unwrap` and `expect` on `Option` and `Result` | |
| `split_at`, `swap(i, j)`, `first`, `last` | |
| A `str` slice `s[a..b]`: bounds, and both ends on character boundaries | |
| `unreachable`: needs `False` | |

r[ops.proved.flow]
A proved obligation is usually met by a test nearby, because a hole uses
facts from control flow.

```
if i < v.len() { use(v[i]) }                      // accept
while i < v.len() { sum += v[i]; i += 1; }        // accept
fn get(v: &[u8], i: usize) -> u8 { v[i] }      // reject: ops.split (no fact gives i < v.len())
```

r[ops.assert]
`fn assert(c: bool) gives(@c)` is a library function that aborts when `c` is
false. It turns a run-time test into a fact. There are no checked variants
of proved operations; `assert` before the operation is the checked form.

r[ops.checked.option]
The library provides `Option`-returning arithmetic (`checked_add` and so on)
for input that may overflow. The plain operators abort.

r[ops.checked.elide]
The compiler may omit an overflow check that `linear` proves cannot fail.
The meaning of the program does not change.

r[ops.result-facts]
Built-in operators give the obvious facts about their results: for unsigned
`r = x % y`, `r < y`; for `r = x / y` with `y > 0`, `r <= x`; and similarly
for shifts, `min` and `max`.

r[ops.index]
`v[i]` is bound to the accessor interfaces `Index` and `IndexMut`, as prefix
`*r` is bound to `Deref` and `DerefMut`. The interface has a permission
parameter, for implementers that read through a reference, and a logic
member that says what "in bounds" means for the implementer.

```
interface Index<I, P = ()> {
    type Out;
    logic fn in_bounds(self: ModelOf<Self>, i: ModelOf<I>) -> Prop;
    fn at(&self, i: I) -> &Out
        needs(@(in_bounds(self, i)), &P);
}
```

r[ops.deref]
Dereference is prefix `*r`. There is no automatic dereference:
`(*j.cfg).limit`.

## Unions

r[ops.union]
An operation on a union that would inspect its tag needs the variant to be
known by proof.

- A `match` on a union, by value, `&` or `&mut`, must have every arm but
  one shown unreachable.
- Assigning to a union place needs its current variant known, so that the
  old value is dropped as the right variant.
- A union value may be dropped only where its variant is known. A
  payload-free variant drops as nothing.

```
let x = match replace(&mut self.slots[n], Empty) {
    Full(x) => x,
    Empty => unreachable(_),
};
```

## Error propagation

r[ops.try]
Postfix `?` is bound to the `Try` interface. On a failure value it returns
from the enclosing function with that failure; otherwise it yields the
success value. There is no implicit conversion of the error type.

r[ops.try.linear]
`?` is rejected where a linear value is live, since returning would skip its
consumption. A value whose type is a parameter marked `?Discard` counts as
linear.

r[ops.try.fact]
After `let x = e?;`, the fact that `e` was a success with payload `x` is
known.

## Loops

r[ops.loop]
`loop { .. }` repeats until `break`. `while c { .. }` tests `c` before each
iteration. Kept facts and permissions are `let mut` bindings
([logic.kept](05-logic.md)).

r[ops.for]
`for i in a..b { .. }` runs the body with `i` from `a` up to, not
including, `b`. In the body, `a <= i && i < b` is known. `a` and `b` are
evaluated once. This form is built in and is defined for integer ranges
only.

r[ops.for.kept]
A kept binding works in a `for` as in any loop, provided its template does
not mention the loop variable, which is not in scope where the binding is
declared. A loop that keeps a fact about its counter is written as a `while`
over an ordinary `let mut` counter.

r[ops.for.general]
A `for` over an arbitrary `Iterator` is not in the first version.

## Termination and abort

r[ops.abort]
`fn abort() -> !` terminates the process. Nothing is unwound and no
destructor runs.

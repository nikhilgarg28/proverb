# 6. Operations and control flow

The Error propagation section contains three proposed revisions from
[RFC 0002](../design/rfcs/0002-try-blocks.md). Their accepted predecessors
remain on the base branch until owner acceptance.

## Precedence

r[ops.precedence]
Operators bind as this table says, the tightest first. Within a row, a
chain of operators groups as the second column says: `a - b - c` is
`(a - b) - c`, and `p ==> q ==> r` is `p ==> (q ==> r)`.

| Operators | Grouping |
|---|---|
| Method calls, field access, calls, indexing, `?` | Left |
| Prefix `-`, `!`, `*`, `&`, `&mut` | Right |
| `as` | Left |
| `*` `/` `%` | Left |
| `+` `-` | Left |
| `<<` `>>` | Left |
| `&` | Left |
| `^` | Left |
| `\|` | Left |
| `==` `!=` `<` `>` `<=` `>=` `===` `!==` | None ([ops.precedence.chain](#precedence)) |
| `&&` | Left |
| `\|\|` | Left |
| `==>` | Right |
| `<==>` | Left |
| `..` `..=` | None |
| `=` and the compound assignments `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `\|=`, `^=`, `<<=`, `>>=` | Right |

`return`, `break` and a closure's body take everything to their right.

```
2 + 3 * 4 == 14          // (2 + (3 * 4)) == 14
-x as u64                // (-x) as u64
a && b || c ==> d        // ((a && b) || c) ==> d
```

r[ops.precedence.chain]
A comparison is not an operand of another comparison without parentheses:
`a < b < c` is an error, and `a < b && b < c` says what it means. A range
is not an operand of a range.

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
Its body is ordinary checked code that branches on `c` and calls `abort`,
so it adds nothing to what is trusted.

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
Dereference is prefix `*r`, for a type that implements `Deref`.

r[ops.deref.dot]
`r.f` means `(*r).f` when the type of `r` has no field `f` and implements
`Deref`. `r.m(..)` means `(*r).m(..)` when the type of `r` has no method
`m` and implements `Deref`, or `DerefMut` if `m` takes `&mut self`. A
member of the type itself is always preferred. The rule is applied again
if the target has no such member and implements `Deref`. It applies only
to the left of a dot: an argument or an operand is written `*r`. The
permissions that `deref` needs are found as for any call.

## Integers and bits

In this section an unsigned integer is read as its model, a `Nat`, and a
signed one as an `Int`. `W` is the width in bits of the type concerned.

r[ops.int.variants]
Each of `add`, `sub`, `mul`, `neg`, `shl` and `shr` has four methods that
do not abort.

| Method | Result |
|---|---|
| `wrapping_add(b)` | The sum modulo `pow2(W)` |
| `checked_add(b)` | `Some` of the sum if it is representable, else `None` |
| `overflowing_add(b)` | The wrapped sum and whether it wrapped |
| `saturating_add(b)` | The sum, or the nearest bound of the type |

```
fn wrapping_add(self, b: u32) -> (r: u32)
    gives(@(r === (self + b) % pow2(32)))
fn checked_add(self, b: u32) -> (r: Option<u32>)
    gives(@(match r { Some(v) => v === self + b, None => self + b >= pow2(32) }))
```

There are no wrapping operators.

r[ops.int.bits]
`&`, `|`, `^` and unary `!` are defined on integers of one type, bit by
bit, and on `bool`, where `&` and `|` evaluate both operands. `<<` and `>>`
shift an integer by an amount that is a `u32`, whatever the integer's type;
`>>` on a signed integer copies the sign. Their results are stated by the
logic functions `bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shl` and `shr`
on `Nat`, and `bit(n, i)` gives one bit.

r[ops.int.bit-methods]
Every integer type has `count_ones`, `count_zeros`, `leading_zeros`,
`trailing_zeros`, `rotate_left`, `rotate_right` and `swap_bytes`, each with
a contract over the same logic functions.

r[ops.int.convert]
`x as T` between integer types always succeeds when every value of the
source type is a value of `T`, and otherwise is checked
([ops.split](#proved-and-checked-operations)). Three conversions do not
abort:

| Written | Result |
|---|---|
| `T::truncate(x)` | The low `W` bits: `x % pow2(W)` for unsigned `x` |
| `T::try_from(x)` | `Some` if `x` is a value of `T`, else `None` |
| `x.cast_signed()`, `x.cast_unsigned()` | The integer of the same width and other signedness with the same bits, in two's complement |

r[ops.int.bytes]
Every integer type converts to and from an array of its bytes.

```
fn from_le_bytes(b: [u8; 4]) -> (r: u32)
    gives(@(r === b[0] + 256 * b[1] + 65536 * b[2] + 16777216 * b[3]))
fn to_le_bytes(self) -> (b: [u8; 4])
    gives(@(u32::from_le_bytes(b) === self))
```

`from_be_bytes` and `to_be_bytes` take the bytes in the other order.
`from_ne_bytes` and `to_ne_bytes` are one pair or the other, by the target
([const.item](03-values-and-places.md)). These are conversions of values;
no memory is seen as another type.

r[ops.float.bits]
`f32` converts to and from `u32`, and `f64` to and from `u64`, keeping
every bit.

```
fn to_bits(self) -> u32
fn from_bits(b: u32) -> f32

logic fn bits_round_trip(b: u32)  -> @(f32::from_bits(b).to_bits() === b);
logic fn float_round_trip(x: f32) -> @(snap(f32::from_bits(x.to_bits())) === snap(x));
```

Nothing else is known about a float in the logic
([types.float.opaque](02-types.md)).

r[ops.no-reinterpret]
No operation sees initialized memory of one type as another type
([mem.retype](09-memory.md)). A sequence of integers or floats is turned
into bytes one element at a time.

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
Postfix `?` uses the designated Try implementation of its operand. It
evaluates that operand once and calls branch: Continue yields its payload,
while Break reconstructs the failure at the nearest propagation destination
under `ops.try.control`. Operand and destination residuals must match under
`ops.try.residual`; there is no implicit error conversion.

r[ops.try.linear]
A `?` exit must discharge the linear obligations in the scopes it leaves,
including live temporaries and potentially linear `?Discard` values.
An obligation may be consumed, transferred in the result, or discharged by
an existing required scope exit; it is never implicitly discarded. Values
whose scopes are not left may stay live, subject to the ordinary join rules.
Returning a failure must also establish the function's declared postcondition.

r[ops.try.fact]
After `let x = e?;`, the continuing path knows that Try::view of the
operand's captured entry snapshot equals Continue of x's snapshot.
This describes the evaluated value, not a re-evaluation of e; it supplies
no permission and does not survive a join unless the ordinary rules carry it.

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

r[ops.for.iter]
`for x in e { body }`, where the type of `e` implements `Iterator`
([gen.std.iter](07-generics.md)), means

```
{
    let mut it = e;
    loop {
        match it.next() { Some(x) => { body }, None => break }
    }
}
```

r[ops.for.consume]
If the type of `e` does not implement `Iterator`, it must implement
`Consume`, and the loop is over `e.into_iter()`.

r[ops.for.lend]
`for x in &p { body }` means
`{ using r = p.lend(); for x in r.iter() { body } }`, and
`for x in &mut p { body }` means
`{ using r = p.lend_mut(); for x in r.iter_mut() { body } }`
([ops.using](#scopes), [life.lend](10-lifetimes.md)). `&p` has this meaning
only as the whole head of a `for`.

r[ops.for.facts]
What the body knows about `x` is what the contract of `next` gives. A loop
that must keep a fact about its position is written over a range.

## Scopes

r[ops.using]
`using name = e;` enters a scope that lasts to the end of the enclosing
block. `e` is a place whose type implements `Scope`. The statement

1. evaluates `e`;
2. calls `enter` on it, binds `name` to the value `enter` returns, and
   brings the key and the permission `enter` gives into scope;
3. holds the place `e` shared for the rest of the block, as `let _ = &e;`
   would ([values.alias](03-values-and-places.md));
4. calls `exit` on the place at the end of the block and before every
   `return`, `break`, `continue` and `?` that leaves the block.

```
interface Scope {
    type Key: Logical;                 // names one entry
    type Inside<k: Key>;               // what the name is bound to
    type Token<k: Key>;                // the permission held while inside

    fn enter(&self) -> (k: Key, x: Inside<k>) gives(Token<k>);
    fn exit<k: Key>(&self) needs(Token<k>);
}
```

r[ops.using.block]
`using name = e { body }` means `{ using name = e; body }` and has the
value of `body`. A struct literal directly before the `{` is parenthesized,
as in the head of an `if`.

r[ops.using.only]
`enter` and `exit` of `Scope` are called only by `using`. A program cannot
call them, as it cannot call a destructor.

r[ops.using.key]
The key is a logical variable local to the block. A type that mentions it
cannot be written outside the block, so no value of such a type is
returned from the block or assigned to a variable declared outside it. The
key has no name in the source unless the pattern gives one:
`using (k, name) = e;`.

r[ops.using.token]
The permission `enter` gives is an ordinary permission in the block's
context. Every inserted `exit` consumes it. A block in which it has been
moved away or consumed at any exit is rejected.

r[ops.using.pattern]
`using (a, b) = (e1, e2);` enters `e1` and then `e2`.

r[ops.using.order]
Scopes are exited and locals are dropped in the reverse of the order in
which they were entered and declared.

*(informative)* The language knows the interface and nothing about what
implements it. Lending a place for a lifetime is one implementation
([life.lend](10-lifetimes.md)); a lock and a transaction are others.

```
fn pick(xs: &Vec<User>, allowed: &Set<Id>) -> u32 {
    using allowed = allowed.lend();            // allowed: Ref<k, Set<Id>>
    let mut total = 0;
    for u in xs.iter().filter(move |u| allowed.contains(&u.id)) {
        total += u.score;
    }
    total
}                                              // exit ends k here
```

## Termination and abort

r[ops.abort]
`fn abort() -> !` terminates the process. Nothing is unwound and no
destructor runs.

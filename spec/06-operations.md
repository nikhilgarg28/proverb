# 6. Operations and control flow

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
A built-in operation that can fail is either *proved*, requiring its
precondition at the use as a hole with no runtime check, or *checked*,
testing at runtime and aborting on failure. The table assigns each case;
the extra signed-remainder precondition is proved even though the
mathematical remainder would fit.

| Proved | Checked |
|---|---|
| Index `v[i]` and slice `v[a..b]` | `+`, `-`, `*`, `<<`, negation |
| Division and remainder: divisor is not zero; signed remainder also excludes `MIN % -1` | Narrowing integer conversion |
| | Signed `MIN / -1`, as an overflow |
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
Its body is ordinary checked code that branches on `c` and calls `abort!()`,
so it adds nothing to what is trusted.

r[ops.checked.option]
The library provides `Option`-returning arithmetic (`checked_add` and so on)
for input that may overflow. The plain operators abort.

r[ops.checked.elide]
The compiler may omit an overflow check that `linear` proves cannot fail.
The meaning of the program does not change.

r[ops.result-facts]
Built-in operators give the obvious facts about their results: for unsigned
`r = x % y`, `r < y`; for `r = x / y` with `y > 0`, `r <= x`; for
`r = x >> n`, `r * 2^n <= x < (r + 1) * 2^n`, so `r <= x` when `x >= 0`;
for unsigned `r = x & y`, the one fact `r <= x && r <= y`;
and similarly for `min` and `max`. The result of `x << n` is the product
`x * 2^n` (`logic.runtime-arith`).

r[ops.index]
`v[i]` is bound to the accessor traits `Index` and `IndexMut`, as prefix
`*r` is bound to `Deref` and `DerefMut`. The trait has a permission
parameter, for implementers that read through a reference, and a logic
member that says what "in bounds" means for the implementer.

The [element indexing contracts](index.md) require `IndexMut` to prove
that every other valid index stays valid and observes the same value
when the loan ends. A type that maps unequal indices to the same
writable element cannot in general provide this guarantee.

r[ops.assign.order]
An assignment `p = e;` and a compound assignment such as `p += e;` evaluate
`e` first. Then the indices in `p` and the arguments of calls in it are
evaluated from left to right, each one completely, with the calls and steps
inside it. After them the calls and the steps of `p` itself are made
([ops.deref](148-proposed-deref.md)). A compound assignment reads `p` last,
once, right before it writes it. So `e` may write what `p` names, and `p` then
has the new value. Where the operator of a compound assignment is a trait's
method, `p` is lent to the method at that point instead.

Every use of a place in `p` comes after `e`, so it is an error where `e` has
moved that place away and not filled it again. A plain assignment to a local or
a field that `e` moved out fills it
([values.open.assign](03-values-and-places.md)). Where `e` doesn't finish, as
with `return` or `break`, nothing in `p` is evaluated and nothing is written.
Both operands of a plain operator are still evaluated from left to right.

```
let mut x = 40u32;
x += { x = 100; 2 };                // x is 102: the right side runs first, and then x is read
let mut i = 0usize;
let mut a = [1u32, 2];
a[i] += { i = 1; 5 };               // a is [1, 7]: `i` is read after the right side has written it
let y = x + { x = 0; 1 };           // y is 103: the left operand is read first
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

r[ops.statement.result]
A non-tail block-form expression used as a statement without `;` has
unit result on every normally completing path. With `;`, it may produce
a value only if ordinary discard/drop rules permit discarding it. A tail
expression supplies the block's result; a divergent path need not produce
unit. A semicolon never abandons a linear obligation.

r[ops.reachable]
A statement that control flow cannot reach is rejected, in runtime, logical
and proof code alike. A statement cannot finish when it is `return`,
`break`, `continue` or `abort`, a call or expression of type `!`, a `loop`
with no `break`, or an `if` or `match` all of whose branches cannot finish.
The first statement or tail after it in the same block is reported, with
the statement that cannot finish. Reachability follows the written control
flow only: no condition is evaluated, so `while true { }` can finish, and
no proof changes it. A nested declaration after such a statement is not a
statement and is allowed.

```proverb
fn f(x: u32) -> u32 { return x; x }                    // reject: ops.reachable
fn f(c: bool) -> u32 { if c { return 1; } 2 }           // accept
fn f() -> u32 { while true { } 7 }                     // accept
```

r[ops.int.neg]
Bare unary `-` rejects a runtime unsigned integer operand, including
`usize` and the literal `0u32`, regardless of available proofs. It does
not infer a wider signed result. Explicit negation methods retain their
own contracts; converting to a suitable signed type permits negation.

r[ops.int.div]
For admitted runtime signed operands, `/` rounds toward zero and `%` is
zero or has the dividend's sign. Their results agree with unbounded
logical `Int` division and remainder. Both require a nonzero divisor;
signed `%` additionally requires `!(a == T::MIN && b == -1)`, including
constant operands and `%=`. That extra condition is proved at the use,
not tested at runtime. Signed `MIN / -1` retains its overflow rule in
[ops.split](#proved-and-checked-operations). Unsigned division is unchanged.

In the mathematical descriptions below, `U_W(x)` is the unique integer in
`[0, 2^W)` congruent to `x` modulo `2^W`. `D_W(u)` is `u` for unsigned
results; for signed results it is `u` below `2^(W-1)` and `u - 2^W`
otherwise. These are explanatory notation, not public function spellings.
Logical definitions use an explicit Euclidean remainder to compute
`U_W` for negative inputs, not the truncating `%` on `Int`.

r[ops.int.variants]
Each of `add`, `sub`, `mul` and `neg` has four methods that do not abort.
Wrapping returns `D_W(U_W(x))` for the mathematical result `x`; checked
returns `Some(x)` exactly when it fits; overflowing pairs the wrapping
result with whether `x` does not fit; saturating clamps to the type's
nearest bound. Unsigned negation methods apply these contracts to the
mathematical negative as well. Shifts have the three families below and
no `saturating_shl` or `saturating_shr`.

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
`&`, `|`, `^` and unary `!` act on the `W` bits of same-type integer
operands, interpreted by `D_W` afterwards, and on `bool`, where `&` and
`|` evaluate both operands. `<<` and `>>` take a count `n` of any
unsigned integer type and any value, and have their mathematical meaning. `x << n` is `x * 2^n`, an
arithmetic operation like `*`: checked, aborting when the result does not
fit the type, and proved where facts show it fits (`ops.checked.elide`).
`x >> n` is `floor(x / 2^n)`, which always fits: unsigned right shift
inserts zeros and signed right shift copies the sign, giving floor
division, not truncating signed division. A count of `W` or more is not an
error: it shifts every bit out, so `x >> n` is `0` or `-1`, and `x << n`
is `0` for `x == 0` and does not fit otherwise. Compound shifts have the
same contracts. The logical bit functions operate on finite
representations of runtime values; logical `Int` itself remains unbounded.

r[ops.int.shift-methods]
The shift methods follow `ops.int.variants` with `x * 2^n` as the
mathematical result of a left shift. `checked_shl(n)` returns `Some(x * 2^n)`
exactly when it fits, otherwise `None`. `wrapping_shl(n)` returns
`D_W(U_W(x * 2^n))`, which is `0` once `n >= W`. `overflowing_shl(n)`
pairs that wrapping result with whether `x * 2^n` does not fit. A right
shift always fits, so `checked_shr(n)` is `Some(x >> n)`, `wrapping_shr(n)`
is `x >> n`, and `overflowing_shr(n)` is `(x >> n, false)`, for every
count. All counts are `u32` and all returned integers have the input's
type.

r[ops.int.bit-methods]
Every integer type has total `count_ones`, `count_zeros`, `leading_zeros`,
`trailing_zeros`, `rotate_left`, `rotate_right` and `swap_bytes` methods,
with contracts over its finite `W`-bit representation `U_W(x)`. Population
counts return `u32`: the number of one or zero bits, summing to `W`.
Leading/trailing counts return `u32` in `0..=W`, counting from the respective
end until the first one; either equals `W` exactly for zero. These methods
need no nonzero proof. `swap_bytes` reverses the `W/8` bytes and decodes
with `D_W`; it is the identity at width eight.

r[ops.int.rotate]
`rotate_left(n)` and `rotate_right(n)` accept every `u32` count, cyclically
permuting the `W` bits by `n % W`, then decoding in the input's signedness.
Zero and full turns are identities; opposite rotations by the same count
are inverses and preserve population count. No count proof or abort
permission is required. The result has the input's type. Signed rotation
permutes the sign bit as a bit and does not sign-extend.

r[ops.int.convert]
`x as T` admits integer pairs, including selected-target `usize`/`isize`,
and the `char`-to-`u32` case of [text.char](15-text.md). It admits no other
float, Boolean, character or pointer conversion. Between integers it
preserves the mathematical value, always succeeding when every source
value fits the destination, and otherwise is checked
([ops.split](#proved-and-checked-operations)). Three conversions do not
abort:

| Written | Result |
|---|---|
| `T::truncate(x)` | `D_W(U_W(x))` for the source mathematical value and destination width `W` |
| `T::try_from(x)` | `Some(x)` exactly when the mathematical value fits `T`, else `None` |
| `x.cast_signed()`, `x.cast_unsigned()` | The integer of the same width and other signedness with the same bits, in two's complement |

`truncate` and `try_from` cover all integer source/destination pairs.
`truncate` sign-extends signed inputs on widening, zero-extends unsigned
inputs and keeps low bits on narrowing; if the mathematical value fits,
it is preserved. It needs no range check or fit proof. Its mathematical
contract does not require runtime arbitrary-precision or modulo arithmetic.

r[ops.int.bytes]
Every integer type of width `W` converts to and from `[u8; W/8]`.
`from_le_bytes(b)` decodes `sum(b[i] * 256^i)` with `D_W`;
`to_le_bytes(x)[i]` is byte `i` of `U_W(x)`, least significant first.
The two conversions are inverses on both integers and byte arrays.
Signed inputs use two's complement. The selected target supplies `W`
for `usize`/`isize`.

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
logic fn float_round_trip(x: f32) -> @(snap!(f32::from_bits(x.to_bits())) === snap!(x));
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
- Assigning to a union place drops the old value, so it needs the
  current variant known where dropping does.
- A union value may be dropped where its variant is known, and also
  where it isn't if dropping does nothing in every variant: no payload is
  linear, or implements `Drop` or has a part that does. A payload whose type
  is a type parameter counts as one that may, unless the parameter is `Copy`.
  A payload-free variant drops as nothing.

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
After `let x = e?;`, the continuing path knows what the operand's
`Try::branch` gives ([ops.try.laws](18-try-blocks.md)) of the operand's
captured entry model `s` and the branch `Continue(x)`. Through a bound that
is `took(s, Branch::Continue(x))`, by name. At a known type it is the
contract as the implementation writes it: `s === Some(x)` for an `Option`,
so also that `s` was not `None`. The breaking path knows the same of
`Branch::Break(e)`, and what `from_residual` gives of the value it builds;
a failure returned from a function proves its postcondition from these.
The single proof exposed by `?` is the `gives` proof of `Try::branch`
specialized by the case on its result. In `let x # known = e?;` the
continuing arm binds that proof to `known` directly (fn.contract.explicit).
With no binder the fact remains available unnamed. The breaking arm
transfers control without binding either name. The proof concerns the
operand already evaluated, grants no permission and survives a join only
under the ordinary rules.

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
The value of a by-value loop head must implement `Iterator`. A collection
with a by-value conversion requires an explicit call, for example
`for x in xs.into_iter() { body }`. The compiler never inserts that call.

r[ops.for.lend]
A loop head never enters a lending scope. A shared head `&p` is invalid.
The in-place form `&mut it` requires a writable iterator place
([`ops.for.place`](40-proposed-loop-exits.md)). For a borrowing collection
iterator, write `using p.lend() as r { for x in r.iter() { body } }`
or `using p.lend_mut() as mut r { for x in r.iter_mut() { body } }`
when the handle provides the corresponding method.

r[ops.for.facts]
What the body knows about `x` is what the contract of `next` gives. A loop
that must keep a fact about its position is written over a range.

## Scopes

r[ops.using]
`using [<K>] HEAD [as PAT] { body }` enters a scope for `body`. `HEAD` is
an expression that names a place of a type that implements `Scope`, or
`ScopeMut` ([ops.using.exclusive](#scopes)); an
expression of type `&S` or `&mut S` names the place it refers to, of type
`S`. The block

1. evaluates `HEAD` to its place;
2. holds the place for `body`: shared for a `Scope`, as `let _ = &e;`
   would, and exclusively for a `ScopeMut`, as `let _ = &mut e;` would
   ([values.alias](03-values-and-places.md));
3. calls `enter` on it, binds `PAT` to the value `enter` returns, and
   brings the key, the permission and the fact `enter` gives into scope;
4. calls `exit` on the place at the end of `body` and before every
   `return`, `break`, `continue` and `?` that leaves it, after the locals
   declared in `body` have been dropped, and then releases the hold.

`as PAT` may be left out, and then nothing is bound. The block has the
value of `body`. A struct literal or struct pattern directly before the
`{` of the body is parenthesized, as in the head of an `if`. A `using`
has a body: there is no statement form, and `using e as x;` and
`using x = e;` are syntax errors.

```
trait Scope {
    type Key: Logical;                 // names one entry
    type Inside<k: Key>;               // what the pattern is bound to
    type Held<k: Key>: ?Discard + Fungible;  // the permission held while inside

    // what entering states about the value it gave
    logic fn entered<k: Key>(s: ModelOf<Self>, x: ModelOf<Inside<k>>) -> Prop;

    fn enter(&self) -> (k: Key, x: Inside<k>) gives(Held<k>, @(Self::entered::<k>(self, x)));
    fn exit<k: Key>(&self) needs(Held<k>);
}
```

The fact names its scope and its value, so a block over a scope of
unknown type knows `entered(s, x)` and nothing more, with `s` the value of
the place at the entry. Inside a `ScopeMut` block the place itself cannot
be named, in logic either ([values.alias.exclusive](03-values-and-places.md)),
so there the fact is of use only where it does not mention `s`, or together
with a value recorded before the block. An implementation
defines `entered` and may restate `enter`'s contract with it unfolded
([gen.trait.contract.restate](41-proposed-range-loops.md)); a block over a scope of known type
then knows the unfolded fact, as `x === n` for a lend of `n`.

r[ops.using.exclusive]
`std::lifetime::ScopeMut` is the trait of a scope that needs its place
exclusively. It has the members of `Scope`, except that `enter` and `exit`
take `&mut self`. A place entered through `ScopeMut` is one that may be
borrowed by `&mut`, and until the exit no other use of it, or of a place
that overlaps it, is allowed, a second entry included. What was known of
the place's value before the block does not hold after it.

A type that implements only one of the two traits is entered through that
one. For a type that implements both, a head written `&mut p` is entered
through `ScopeMut`, and any other head through `Scope`. A head written
`&p` is never entered through `ScopeMut`. A head written `&mut p` needs a
place that may be borrowed by `&mut`, whichever trait it is entered
through; where the type implements only `Scope`, the place is held shared.

```
let v = &mut x.lend_mut();        // v: LendingMut<u32>, a ScopeMut
using v as mut a {
    using v as mut b { .. }       // error: v is held exclusively
}
```

r[ops.using.as]
In the head of a `using` block, an `as` that is not inside parentheses,
brackets or braces begins the pattern; it is never a cast. A cast in the
head is parenthesized: `using (x as T) ..`.

r[ops.using.head]
A parenthesized list of two or more expressions as the head of a `using`
block is a tuple of places (`core.check.place-tuple`): each component is
evaluated, left to right, to its place, two components must be apart
unless both are held shared, and
each is held as [ops.using](#scopes) says for its own type, never moved.
Each component's type implements `Scope` or `ScopeMut`, so one head may
enter some places shared and others exclusively. Where every component
implements `Scope`, this is the scope of
[gen.scope.tuple](07-generics.md). Only the outer
parentheses make a tuple of places: a parenthesized list inside a
component is an ordinary tuple value. The pattern is matched against the
tuple of the values the components' `enter` returns, with `_` binding
nothing for its component. A pattern of another arity is rejected.
`using () ..` and `using (e,) ..` are not tuple heads; `()` and a
one-tuple are not scopes. The key of a head of several places is the tuple
of its components' keys, and what it holds is the tuple of what they hold,
whether or not every component is a `Scope`.

r[ops.using.only]
`enter` and `exit` of `Scope` and `ScopeMut` are called only by `using`. A program cannot
call them, as it cannot call a destructor.

r[ops.using.key]
`using<K> HEAD ..` matches the irrefutable pattern of logical variables
`K` against the key: `using<k>` for one scope, `using<(j, k)>` for a pair.
`K` has the shape of the head's key and writes no types or bounds.
The key is a logical variable local to the block: no value whose type
mentions it outlives the block, whether by being returned, assigned or
pushed to an outer place, or captured by a closure that outlives it.
Without `<K>` the key has no name in the source.

r[ops.using.deed]
The permission `enter` gives, `Held<k>`, is kept in a place of the block
that has no name. It may be lent, passed by value or put in a value like
any owned permission; passing it by value leaves the place empty. While the
place is empty, a permission of its type that a call in the block gives,
and that the source does not name, is put in it. Where several such places
are empty, the innermost block's is filled first, and of one head's the
leftmost.

Every inserted `exit` consumes the permission in its block's place. If the
place is empty there, it consumes instead one that a local declared in the
block holds, found by exact type as for a call. This happens before the
block's locals are dropped. A block that has neither at some exit is
rejected at that exit. An `exit` never takes a permission from an
enclosing block's place or from a local declared outside the block.

Where control-flow paths meet and at the head of a loop, the place follows
[values.open.join](03-values.md) like any owned place: a permission that is
not `Discard` is there on every path or on none.

A head of several places has one such place for each component, and each
`exit` consumes its own component's.

r[ops.using.order]
Scopes are exited and locals are dropped in the reverse of the order in
which they were entered and declared. The components of a head of several
places are entered left to right, after every one of them is held, and
exited right to left, each before its hold is released.

*(informative)* The language knows the trait and nothing about what
implements it. Lending a place for a lifetime is one implementation
([life.lend](10-lifetimes.md)); a lock and a transaction are others.

```
fn pick(xs: &Vec<User>, allowed: &Set<Id>) -> u32 {
    using allowed.lend() as allowed {          // allowed: Ref<k, Set<Id>>
        let mut total = 0;
        for u in xs.iter().filter(move |u| allowed.contains(&u.id)) {
            total += u.score;
        }
        total
    }                                          // exit ends k here
}
```

## Termination and abort

r[ops.abort]
`abort!()` has type ! and terminates the process. Nothing is unwound and no
destructor or using exit runs. Its bang spelling grants no permission and
does not change the separately governed abort-capability policy.

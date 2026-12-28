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
Initialized memory of one type may be seen at another type only through
the functions of `transmute.*` and `mem.recast`, the method `common` of a
union, for types that derive it (`bytes.class`), and through `coerce`,
which leaves every value what it is (`coerce.value`).
Outside these conversions, a sequence of integers or floats is turned
into bytes one element at a time ([mem.retype](09-memory.md)).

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

What all variants have in common may be read without knowing the variant
(`layout.repr.common`).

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

## Transmute

r[transmute.value]
`transmute` gives the value that has the bytes of its receiver. It is a method of
`IntoBytes`, as are `try_transmute`, `view` and `view_mut`. Every type with the class
has the same four, since no implementation of it is written (`bytes.class.derive`).
An inherent method of the same name still comes first (`mod.method.clash`):

```
trait IntoBytes {
    fn transmute<B: TryFromBytes>(self) -> (b: B)
        needs(@(layout_size<Self>() === layout_size<B>()),
              @(B::valid(Self::bytes(snap!(self)))))
        gives(@(B::reads(Self::bytes(snap!(self)), snap!(b))));
}
```

It consumes the receiver and runs no destructor, and neither type has one. It
copies bytes at most. The target `B` is written at the call, or comes from its
context, as for any generic function (`fn.contract.determined`). Where the sizes are known and differ, the error gives both and names the
target.

```
let x: f32 = 1u32.transmute();               // the f32 with these bits, 1.4e-45
let x = 1u32.transmute<f32>();               // the same
let b = 2u8.transmute<bool>();               // reject: P0312
let y: u64 = [0u8; 4].transmute();           // reject: 4 bytes and 8 bytes
let z = 1u32.transmute();                    // reject: P0201, nothing says which type
if n.transmute() == 1 { .. }                 // an i32, as for any unsuffixed literal (`types.primitive`)
```

For generic code, `foundation::mem` has the equations between sizes that do not
follow by computing: `[T; N]` is `N` times as large as `T` where
`layout_fits<[T; N]>()`, and `[T; N]` and `[U; N]` have one size where `T` and
`U` have one size and one alignment.

r[transmute.try]
`try_transmute` tests at run time whether the bytes are a value, and gives the
argument back when they are not:

```
fn try_transmute<B: TryFromBytes>(self) -> (r: Result<B, Self>)
    needs(@(layout_size<Self>() === layout_size<B>()), @(layout_fits<B>()))
    gives(@(match snap!(r) {
        Ok(b) => B::reads(Self::bytes(snap!(self)), b),
        Err(e) => e === snap!(self) && !B::valid(Self::bytes(snap!(self))),
    }));
```

It is not trusted. Its body is written in Proverb: it calls `B::check` on `self.view<[u8]>()`, and then
`transmute`, or gives `self` back. `check` (`bytes.value`) is the one run-time test that a type has. The
derive writes it from those of the parts, with the tests of `#[check(c)]`, and it is checked like any
other function. It ignores the bytes that are data of no field: padding, and the bytes of an enum's
payload that its variant does not use.

r[transmute.proof]
`logic.hole.laws` gains two steps, which apply only to a goal of the form
`B::valid(A::bytes(x))`, or of `valid` with a part of these bytes or with those of `common`:

1. Where there is evidence that `A` is `IntoBytes` and `B` is `FromBytes`, it
   holds when `fits<B>(value_size<A>(x))` does, by `A`'s `bytes_len` and `B::any`. For
   sized types that is `layout_size<A>() === layout_size<B>()`. The same step proves
   `B::valid(part(A::bytes(x), i, n))` where `i + n <= value_size<A>(x) && fits<B>(n)`
   holds, and that of `common_bytes<U>(u, o, layout_size<B>())` where `common_at<U, B>(o)` does.
2. Where `B` is `bool`, `char` or an enum whose `repr` is an integer type alone and whose variants
   have no field, but for ones whose type is `FromBytes`,
   and `A` is `u8` for `bool`, `u32` for `char` and that integer type for an
   enum, it holds when the condition on the number `n` of `x` does. `n` is the
   model of `x`, so for a goal about `snap!(m)` it is `m`. The condition is
   `n < 2` for `bool` and `n < 0xD800 || 0xE000 <= n && n < 0x110000` for
   `char`. For an enum it is one part for each run of tags without a gap, joined
   by `||`: `n === t` for a run of one, and `lo <= n && n <= hi` for a longer
   one, without a bound that every value of the integer type meets. From 0 to
   `k - 1` of an unsigned type it is written `n < k`. Where every value of the
   type is a tag, the goal holds with no condition.

Evidence is an implementation or a bound in scope, as for the other steps of
`logic.hole.laws`. The goal has `A::bytes(x)` as written, so neither step
opens a definition. Each leaves one goal, which is proved once, as any other. The
condition of step 2 and its proof belong to the type, like `valid` itself. A goal
that neither step fits is proved with the laws of `bytes.value`.

```
#[repr(u8)] enum Kind { Data = 1, Ack = 4, Reset }                    // n === 1 || 4 <= n && n <= 5
#[repr(u8)] enum Color { Red, Green, Blue }                           // n < 3

fn bits(n: u32) -> f32 { n.transmute() }                              // accept: step 1
fn each<B: FromBytes>(p: [u8; 8]) -> B
    needs(@(layout_size<B>() === 8)) { p.transmute() }                // accept: step 1, by the bound
fn flag(n: u8) -> bool needs(@(n < 2)) { n.transmute() }              // accept: step 2
fn wrong(n: u8) -> bool needs(@(n < 3)) { n.transmute() }             // reject: P0312
```

r[transmute.view]
A borrow of an `A` can be used as a borrow of a `B`, without a copy. `Self` is `A`, and
each of the two is a sized type, a slice or `str`:

```
fn view<B: TryFromBytes>(&self) -> (b: &B)
    needs(@(fits<B>(value_size<Self>(snap!(self)))),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(value_size<B>(snap!(b)) === value_size<Self>(snap!(self))),
          @(B::reads(Self::bytes(snap!(self)), snap!(b))));
```

It is an accessor (`fn.accessor`): the viewed place stays borrowed while `b` is
in use. In the machine model `b` is a part of that place, as a field is. An access through
`b` or a part of `b` is an access to exactly the bytes of that part, for races
(`mach.race`), for other borrows and for the compiled program: two halves of a view may be
written by two threads. A read gives the value of the bytes read, and after a write the place
holds the `A` that has the new bytes. So memory keeps its record of an `A` (`mach.model`), and nothing
about the permission to the place changes. The alignment is compared between the
types. This is a choice of scope: a proof may speak of the address of a slice (`asm.mem.address`), and
`view` does not use such a proof yet. A buffer that is viewed as aligned data says so in its type,
with `align(N)`.

The elements of a slice may be split or joined, since only the number of bytes counts:

```
let raw = &h.view<[u8]>();                    // the 8 bytes of a `Header`
let px = &raw.view<[Rgb]>();                  // needs `raw.len() % 3 === 0`
let h = &s.view<Header>();                    // s: &[u32], needs `s.len() * 4 === 8`
let on = &raw.view<[bool]>();                 // needs a proof that each byte is 0 or 1
let t = &raw.view<str>();                     // needs a proof that the bytes are UTF-8
```

A part is viewed after it is cut out, with `split_at` or an index. Where the address may be
any, the bytes are copied out as an array (`types.slice.array-loan`), which is then transmuted:

```
let (front, rest) = &s.split_at(8);
let h = &front.view<Header>();                                       // needs `8 <= s.len()`
let id: u32 = p[4..8].as_array<4>().transmute();                     // at any address
out[at..at + 8].copy_from_slice(&h.view<[u8]>());                    // out: &mut [u8]
```

The viewed elements are in memory, which has no more bytes than a `usize` can count. So at a call of
`view` or `view_mut` the compiler takes the bound on the length in `fits` as proved, for `Self` and
for `B`. This is trusted, and holds of no other list of bytes.

r[transmute.view.mut]
A view for writing needs any bytes to be a value of `A`, and every byte
of both types to be data, since what is written through `b` is read back as an `A`. The
bytes there at the start must be a `B`, as for `view`:

```
fn view_mut<B: IntoBytes + TryFromBytes>(&mut self) -> (b: &mut B)
    where Self: FromBytes
    needs(@(fits<B>(value_size<Self>(snap!(self)))), @(fits<Self>(value_size<Self>(snap!(self)))),
          @(layout_align<B>() <= layout_align<Self>()),
          @(B::valid(Self::bytes(snap!(self)))))
    gives(@(value_size<B>(snap!(b)) === value_size<Self>(snap!(self))),
          @(B::reads(Self::bytes(snap!(self)), snap!(b))),
          @(Self::reads(B::bytes(snap!(final!(b))), snap!(final!(self)))));
```

r[transmute.view.try]
A run of bytes from a file or a device has the type `[u8]`, whose alignment is 1
whatever its address is. These test the length, the address and the bytes at run time.
They are methods of `Ref<k, A>` and `RefMut<k, A>` for an `A: IntoBytes`, which may be a
slice:

```
fn try_view<B: TryFromBytes>(self) -> (r: Option<Ref<k, B>>)
    needs(&Alive<k>)
    gives(@(match r { Some(b) => reads_model<A, B>(self, b), None => 0 === 0 }));
fn try_view<B: IntoBytes + TryFromBytes>(self) -> (r: Result<RefMut<k, B>, Self>)     // of `RefMut`, `A: FromBytes`
    needs(&Alive<k>);
```

They take and give a `Ref`, since an `Option` holds no borrow
(`values.second-class`). They are trusted rules of lifetimes (`life.rules`): the
result refers to the very bytes whose address and content were tested, and the loan that `self` came from
keeps them live and unchanged but through the result. So it may outlive the call, and is used only with
`&Alive<k>`. The content is tested with `B::check`. A `Ref` keeps the model of its place and not the
snapshot. So `reads_model<A, B>(a, b)` is the proposition that some `x: Snap<A>` with the
model `a` and some `y: Snap<B>` with the model `b` have `B::reads(A::bytes(x), y)`, and which
bits a NaN has is not known. A slice of elements without bytes is viewed
neither way. A `None` proves nothing, since a proof does not
know the address.

A header with what follows it, or a run of elements that starts somewhere, is a part of the
reference first (`life.rules`):

```
let h = project_range(bytes, 0, 8)?.try_view<Header>()?;
let table = project_range(bytes, at, at + n)?.try_view<[u32]>()?;     // an aligned run of numbers
```

`align_to` cuts a slice where the alignment of `B` allows it. It never fails, and the
middle may be empty:

```
fn align_to<B: FromBytes>(self) -> (front: Ref<k, [A]>, mid: Ref<k, [B]>, back: Ref<k, [A]>)     // of `Ref<k, [A]>`
    needs(&Alive<k>, @(0 < layout_size<B>()))
    gives(@(cut_model<A, B>(self, front, mid, back)));
```

`cut_model` says that `front`, some `[A]` that `mid` is read from as in `reads_model`, and
`back` are, one after another, `self`. `RefMut` has the same, for an `A` and a `B` with all three
classes.

r[transmute.zeroed]
`zeroed` gives the value whose bytes are all 0, for a type that says it has one:

```
trait Zeroable {
    logic fn zero() -> Snap<Self>;
}
fn zeroed<T: Zeroable>() -> (x: T) gives(@(snap!(x) === T::zero()));
logic fn zeros(n: Nat) -> List<Snap<u8>>;                            // `n` bytes, each 0
logic fn zero_reads<T: Zeroable + TryFromBytes>() -> @(T::reads(zeros(layout_size<T>()), T::zero()));
```

`Zeroable` of `foundation::mem` is a class like those of `bytes.class`. The integers and floats
have it with 0, `bool` with `false`, `char` with the character 0, `()`, and `Option<Ptr<T>>` and
an `Option` of a function pointer with `None`. `[T; N]` has it where `T` has. Any other type derives
it. The derive is an error (P0297) unless the type is

- a struct each of whose fields has the class or is a proof, or an enum with an integer in its
  `repr` that has a variant of tag 0, for whose payload the same holds;
- not `!Discard`, without `Drop`, and without another logical field.

`T::zero()` has the zero of each field, or that variant. The derive proves the proposition of each
proof field for these values, as a hole does. The struct needs no `repr`, since a field is 0
wherever it lies, and padding may be anything. The C struct of an operating system call is made
this way, pointers included:

```
#[repr(C)]
#[derive(Copy, Zeroable)]
struct Message { name: Option<Ptr<u8>>, len: u32, flags: u32 }
let m: Message = zeroed();                                           // m.name is None
```

`unfold!` opens `zero` where the fields are visible. A union is written with its variant, as in
`U::A(zeroed())`.

## Coerce

These conversions make no value from bytes, so no type needs a class of `bytes.class`. Each value
stays what it is, and its type gets another name. They hold for every type, also for one that is
linear, holds a pointer or has a `Drop`.

r[coerce.match]
Two types can be one in memory: a value of one is a value of the other, with the same parts. Four
logic functions of `foundation::mem` speak of it:

```
logic fn coerces<A, B>() -> Prop;                              // the types are one in memory
logic fn same_parts<A, B>(a: Snap<A>, b: Snap<B>) -> Prop;     // `a` and `b` are the same, as an `A` and as a `B`
logic fn takes<A, B>(a: Snap<A>) -> Prop;                      // some `B` has the parts of `a`
logic fn returns<A, B>() -> Prop;                              // every `B` has the parts of some `A`
```

What they mean depends on the two types alone, and not on who asks. Every sized type is made of
one or more *parts*, all of one type:

- An array `[A; N]` with `0 < N` has the parts of each of its elements, one after another.
- An array `[A; 0]` is one part that holds nothing, of a type that says only of what
  type the parts of `A` are, and not how many there are.
- A `#[repr(transparent)]` struct with exactly one field with bytes, whose other fields are only
  proofs or of type `()`, has the parts of that field. This goes by its declaration, whatever the
  arguments are. One that is `!Discard` by its declaration or implements `Drop` does not count, since
  its values end in a way that those of the field do not.
- Any other type is one part.

A slice has the parts of its elements, one after another, and a newtype of a slice or of `str` those
of its field. `coerces<A, B>()` says that the parts of `A` and `B` have the same type, and for sized
types that there are as many. `same_parts(a, b)` says that `a` and `b` have as many parts, with the
same values. `returns` speaks, for a slice, only of a `B` with as many parts as some `A` has.

No one can open the four (`logic.fn.opaque`). They are proved by the compiler, for an entry of a
`needs` that is `coerces`, `takes` or `returns` of two types, or that ends in one of them after
`forall` and `==>`. An entry that is a fact in scope as written is proved by that fact. For any other,
the compiler compares the types with the steps below, and leaves as goals what the table asks for.
Proof search has no part in this and gains no step. The first step that fits is taken:

1. A type with itself.
2. Two types for which `typeid<A>() === typeid<B>()` is a fact in scope as written, or with the
   sides exchanged.
3. `[A; N]` with `[B; N]`, and `[A]` with `[B]`, by `A` with `B`.
4. `#[repr(transparent)]` structs. One is taken off, and leaves its field with bytes, where it could be
   written at that place in the program: all its fields are visible, and it has the form that the
   meaning above asks for. Taking off one after another gives a chain of types on each side. The
   comparison goes on with the first type of the source's chain that matches one of the target's chain
   by step 1 or 2, and with the ends of both chains if there is none.
5. `[[T; N]; M]` with `[U; K]`, and `[[T; N]]` with `[U]`, by `T` with `U`, and the same with the sides
   exchanged. It fits only if its conditions on `M`, `N` and `K` hold, where these are known. One level of arrays is joined or cut at a time: two calls turn `[[T; 2]; 3]` into
   `[[T; 3]; 2]`.
6. Two types for which `coerces<A, B>()` is a fact in scope as written, or with the sides exchanged.

Where a step leaves two types that do not match, the later steps are tried in its place, so
`[[Meters; 3]; 2]` matches `[f64; 6]`. The steps look into no other type: a `Vec<f64, A>` and a
`Vec<Meters, A>` do not match (`coerce.inner`). Where no step fits, the error (P0312) names the two
types that differ.

| Step | `coerces` follows from | `takes(a)`, given `coerces` | `same_parts(a, b)`, given `coerces` | `returns` follows from |
|---|---|---|---|---|
| 1 | nothing | true | `a === b` | nothing |
| 2 | the fact | true | `a === b`, once the types are known to be one | nothing |
| 3 | that of the elements | that of each element | equal lengths, and that of the elements at each index | that of the elements |
| 4, off the source | that of the field | that of the field | that of the field of `a` | the struct has no proof, and that of the field |
| 4, off the target | that of the field | that of the field, and the struct's propositions | that of the field of `b` | that of the field |
| 5, joined | that of `T` and `U`, `0 < N`, and for two arrays `M * N === K` | that of each `a[i][j]`, and for slices `len(a) * N <= usize::MAX` | `len(b) === len(a) * N`, and that of `a[i][j]` and `b[i * N + j]` | that of `T` and `U` |
| 5, cut | the same | that of each element, and for slices `len(a) % N === 0` | `len(a) === len(b) * N`, and that of `a[i * N + j]` and `b[i][j]` | that of `T` and `U` |
| 6 | the fact | as written | as written | the fact, as written |

The columns for `takes` and `same_parts` hold in both directions where the types that the row goes
on with match. Those for `coerces` and `returns` hold in one: that `[[u8; 2]; 0]` and `[[u8; 3]; 0]`
match says nothing of `[u8; 2]` and `[u8; 3]`.

In the row that takes a struct off the target, its propositions are asked of the `Snap` that the
constructors build from `a`: for `struct Tall { v: Meters, h: @(p(v)) }` and an `f64`, of
`Meters { value: a }`. That is so where the comparison of the field ends by steps 1 and 4 alone. In
any other case they are asked of every `Snap` of the field that has `same_parts` with `a`.

At a call of `coerce_ref` or `coerce_mut`, the compiler proves the bound on `len(a) * N` from
`0 < layout_size<T>()` too: the receiver is then a slice in memory, whose bytes are at most
`isize::MAX`. This is trusted, and holds of no other `Snap` of a slice.

Where a call gives `same_parts(a, b)`, it is a fact in the form that the table shows. Generic code
that knows only `coerces<T, U>()` keeps it as written. Each row is a law about the four, proved in
Lean from their meaning, and so are these, which code may name:

```
logic fn coerces_layout<A, B>(h: @(coerces<A, B>()))           // sized types
    -> @(layout_size<A>() === layout_size<B>() && layout_align<A>() === layout_align<B>());
logic fn coerces_back<A, B>(h: @(coerces<A, B>())) -> @(coerces<B, A>());
logic fn parts_back<A, B>(a: Snap<A>, b: Snap<B>, h: @(same_parts<A, B>(a, b))) -> @(same_parts<B, A>(b, a));
logic fn parts_one<A, B>(a: Snap<A>, b: Snap<B>, c: Snap<B>,
    p: @(same_parts<A, B>(a, b)), q: @(same_parts<A, B>(a, c))) -> @(b === c);
```

For slices whose elements match, two more laws go from the slice to its elements and back:

```
logic fn takes_each<T, U>(a: Snap<[T]>, h: @(coerces<T, U>()))
    -> @(takes<[T], [U]>(a) <==> forall |i: Nat| i < len(a) ==> takes<T, U>(a[i]));
logic fn parts_each<T, U>(a: Snap<[T]>, b: Snap<[U]>, h: @(coerces<T, U>()))
    -> @(same_parts<[T], [U]>(a, b)
        <==> len(a) === len(b) && forall |i: Nat| i < len(a) ==> same_parts<T, U>(a[i], b[i]));
```

A function that gives `coerces<A, B>()` as a fact hands out the right to coerce, in both directions
(`coerces_back`), so a module that publishes it lets others make values of a type whose field is
private. One that wants only reading publishes a function that calls `coerce_ref` instead. A `B`
with a proof of its own still needs `takes`.

r[coerce.value]
`foundation::mem` declares the trait `Coerce`, which every type has, unsized ones too, and no program
implements:

```
trait Coerce {
    fn coerce<B: ?Discard>(self) -> (b: B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))));
    fn coerce_ref<B: ?Discard>(&self) -> (b: &B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))));
    fn coerce_mut<B: ?Discard>(&mut self) -> (b: &mut B)
        needs(@(coerces<Self, B>()), @(takes<Self, B>(snap!(self))), @(returns<Self, B>()))
        gives(@(same_parts<Self, B>(snap!(self), snap!(b))),
              @(same_parts<Self, B>(snap!(final!(self)), snap!(final!(b)))));
}
```

`coerce` consumes its receiver, runs no destructor, and copies bytes at most. The other two are
accessors (`fn.accessor`), and a view of the place like that of `transmute.view`: an access
touches the bytes of the accessed part only. `coerce_mut` asks for `returns`, since what is written
through `b` must be a `Self` at the end.

```
#[repr(transparent)] struct Meters<T> { value: T }
let m = &d.coerce_ref<Meters<f64>>();                                // accept: `value` is visible
let ms = &mut ds.coerce_mut<[Meters<f64>]>();                        // accept: a slice of them
let flat: [Name; 6] = grid.coerce();                                 // accept: from [[Name; 3]; 2]
let bad: [Name; 5] = grid.coerce();                                  // reject: 6 elements are not 5

#[repr(transparent)] struct NonZero { n: u32, h: @(n !== 0) }
fn some(n: &u32) -> &NonZero needs(@(n !== 0)) { n.coerce_ref() }    // accept
fn any(n: &u32) -> &NonZero { n.coerce_ref() }                       // reject: P0312
fn open(x: &mut NonZero) -> &mut u32 { x.coerce_mut() }              // reject: a 0 could be written
```

r[coerce.inner]
Memory that a program owns changes the type of what is in it the same way. `coerce_inner` is an
ordinary method of std's owners, and any other container may have one:

```
impl<T: ?Discard, A> Vec<T, A> {
    fn coerce_inner<U: ?Discard>(self) -> (v: Vec<U, A>)
        needs(@(coerces<T, U>()),
              @(forall |i: Nat| i < len(Self::elems(snap!(self))) ==> takes<T, U>(Self::elems(snap!(self))[i])))
        gives(@(len(Vec::elems(snap!(v))) === len(Self::elems(snap!(self)))),
              @(forall |i: Nat| i < len(Vec::elems(snap!(v)))
                  ==> same_parts<T, U>(Self::elems(snap!(self))[i], Vec::elems(snap!(v))[i])));
}
impl<T: ?Discard, A> Box<T, A> {
    fn coerce_inner<U: ?Discard>(self) -> (b: Box<U, A>)
        needs(@(coerces<T, U>()), @(takes<T, U>(Self::value(snap!(self)))))
        gives(@(same_parts<T, U>(Self::value(snap!(self)), Box::value(snap!(b)))));
}
```

`elems` is the list of the elements and `value` the content, as std's contracts name them. It cannot
fail. The compiler knows nothing of these types: they are built on one function of `std::heap`, on
the permission to `n` cells, and on `coerces_layout`:

```
fn coerce_cells<T: ?Discard, U: ?Discard, a: Loc, n: Nat>(p: Ptr<T>, g: Grants<T, a, n, FULL>)
    -> (q: Ptr<U>, g2: Grants<U, a, n, FULL>)
    needs(@(coerces<T, U>()), @(p.loc() === a),
          @(forall |i: Nat| i < len(g.slots()) ==> slot_takes<T, U>(g.slots()[i])))
    gives(@(q.loc() === a), @(len(g2.slots()) === len(g.slots())),
          @(forall |i: Nat| i < len(g2.slots()) ==> slot_same<T, U>(g.slots()[i], g2.slots()[i])));
```

`slot_takes` is `takes` of the value of a full cell, and holds of an empty one. `slot_same` says that
both cells are empty, or that both are full and `same_parts` holds of their values. Both are ordinary
logic functions that match on the cell, so a proof may unfold them. The size, the
alignment and the number of the cells stay, so the block is given back as it was, and the function may
be used on a part of a run. The whole permission is asked for, since a cell has one type for all who
may read it: what is shared is seen through `coerce_ref`.

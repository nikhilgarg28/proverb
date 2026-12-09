# 38. Proposed: operator traits (RFC 0037)

**Every rule in this chapter is proposed by
[RFC 0037](../design/rfcs/0037-operator-traits.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 6 beside `ops.assurance`
([18-proposed-fungible-contracts](18-proposed-fungible-contracts.md)),
`ops.index` is replaced by `ops.index.trait`, and the rules in the last
section are revised.

## Which operator calls which member

r[ops.trait]
An operator whose operands are of built-in scalar types (integers,
`bool`, `char`, floats) is a built-in operation, as chapter 6 defines
it, and so is indexing or slicing an array or a slice; the ones with an
obligation are the core's primitives (`ops.by.ops`). Any other use of an
operator in runtime code is a call of a member of a trait of `std::ops`
or `std::cmp`, with the left operand as the receiver:

| Operator | Trait | Member | Operands | Obligation |
|---|---|---|---|---|
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b` | `Add`, `Sub`, `Mul`, `Div`, `Rem` | `add`, `sub`, `mul`, `div`, `rem` | By value | `ops.trait.shape` |
| `a << b`, `a >> b` | `Shl`, `Shr` | `shl`, `shr` | By value | `ops.trait.shape` |
| `a & b`, `a \| b`, `a ^ b` | `BitAnd`, `BitOr`, `BitXor` | `bitand`, `bitor`, `bitxor` | By value | `ops.trait.shape` |
| `-a`, `!a` | `Neg`, `Not` | `neg`, `not` | By value | `ops.trait.shape` |
| `x += e`, and each `op=` | `AddAssign`, and each `OpAssign` | `add_assign`, and each `op_assign` | `x` borrowed mutably, `e` by value | `ops.trait.assign` |
| `v[i]`, `v[a..b]` | `Index`, `IndexMut` | `index`, `index_mut` | `v` borrowed, `i` by value | `ops.index.trait` |
| `a == b`, `a != b` | `PartialEq` | `eq`, `ne` | Both borrowed | None |
| `a < b`, `a <= b`, `a > b`, `a >= b` | `PartialOrd` | `lt`, `le`, `gt`, `ge` | Both borrowed | None |

Each trait is a language item (`mod.std.lang`). The operator calls the
member through the trait whatever the receiver's type declares under the
same name. An operand is not dereferenced: with `a: &T`, `a < b` compares
`&T`s, and `*a < *b` compares `T`s. `&&` and `||` call nothing.

## The shape of an operator trait

r[ops.trait.logic]
The arithmetic operators of logic code are traits of `std::logical`, each
with one logic function:

| Operator in logic | Trait | Member |
|---|---|---|
| `a + b` | `Sum<Rhs = Self>` | `sum(a: Self, b: Rhs) -> Output` |
| `a - b` | `Difference<Rhs = Self>` | `difference` |
| `a * b` | `Product<Rhs = Self>` | `product` |
| `a / b` | `Quotient<Rhs = Self>` | `quotient` |
| `a % b` | `Remainder<Rhs = Self>` | `remainder` |
| `-a` | `Negation` | `negation(a: Self) -> Output` |
| `a & b` | `Intersection<Rhs = Self>` | `intersection` |
| `a \| b` | `Union<Rhs = Self>` | `unite` (`union` is a keyword) |
| `a ^ b` | `SymmetricDifference<Rhs = Self>` | `symmetric_difference` |
| `a << n` | `ShiftLeft<Rhs = Self>` | `shift_left` |
| `a >> n` | `ShiftRight<Rhs = Self>` | `shift_right` |
| `!a` | `Complement` | `complement(a: Self) -> Output` |

```
pub trait Sum<Rhs = Self> {
    type Output;
    logic fn sum(a: Self, b: Rhs) -> Output;
}
```

`Nat` and `Int` implement the arithmetic traits with the meanings of
`logic.ops.total`, and `Nat - Nat` is `Int`. On bits, a `Nat` is the set
of positions of its one bits, and an `Int` the same in infinite two's
complement. `Nat` and `Int` implement `Intersection`, `Union` and
`SymmetricDifference` as those set operations, `ShiftLeft` as
`a * pow2(n)` and `ShiftRight` as the floor of `a / pow2(n)`, with a
`Nat` count. `Int` implements `Complement` as `-a - 1`; `Nat` does not,
since a complement of a `Nat` is not a `Nat`. A bounded integer type
`NatW` or `IntW` (`types.logical.snapshot.int`) implements
`Intersection`, `Union`, `SymmetricDifference`, `ShiftRight` and
`Complement` within its width, and not `ShiftLeft`, which can leave it.
`Bool` keeps its `!`. On any other logical type, the operator is a
call of the member: `a + b` is `Sum::sum(a, b)`, as `a == b` is the
type's `PartialEquiv` relation (`logic.eq.equiv`). A runtime value in
logic code stands for its model (`logic.capture`), so `self + rhs` with
runtime operands is the sum of their models. `std::logical` also has
`Widen<T>`, with `logic fn widen(a: Self) -> T`, implemented by every
logical type for itself as the identity and by `Nat` for `Int` as the
inclusion.

r[ops.trait.model]
A package may implement a trait for the model of a type it declares,
whether the type implements `Model` itself or has its structural model
(`types.logical.model.structural`): `impl Sum for ModelOf<Meters>`. It
may also give that model an inherent implementation of logic functions,
`impl ModelOf<Meters> { .. }` (through an alias where a path names it, `type MetersModel = ModelOf<Meters>;`), which shares the trait implementations'
context (`logic.unfold.context`) and so may open their bodies: this is
where an equation about a member is exported, since a trait
implementation declares only the trait's members (P0112). The
implementations are for that logical type, and no other package may
write one. This is how a type with a structural model gains logic operators.

r[ops.trait.shape]
Each operator trait with an obligation has the shape of `Add`. It states
when the operation is defined as a logic member over the operands'
models, and requires the models to have the logic operator, so that its
result is stated with it. Its runtime member takes an assurance
(`ops.assurance`) whose default is `Proved`, and gives back both the
bound and the result (`ops.trait.gives`):

```
pub trait Add<Rhs = Self>
where
    ModelOf<Self>: Sum<ModelOf<Rhs>>,
    ModelOf<Self::Output>: Widen<<ModelOf<Self> as Sum<ModelOf<Rhs>>>::Output>,
{
    type Output;
    // when `a + b` is defined
    logic fn add_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Output)
        needs(&A::Token, bound: A::Bound<{Self::add_ok(self, rhs)}>)
        gives(@(Self::add_ok(self, rhs)), @(widen(r) === self + rhs));
}
```

`Sub`, `Mul`, `Div`, `Rem`, `Neg`, `BitAnd`, `BitOr`, `BitXor`, `Shl`
and `Shr` have the same shape with `Difference`, `Product`, `Quotient`,
`Remainder`, `Negation`, `Intersection`, `Union`, `SymmetricDifference`,
`ShiftLeft` and `ShiftRight`. `widen`
is the identity unless the logic result is wider than the output's
model, as `u32 - u32`, whose model is `Nat` and whose logic difference
is an `Int`. A bound `T: Add<R>` implies the trait's `where` clauses, so
generic code writes only `T: Add<R>` and may use `+` on `T`'s models.

`Not` alone states its result with a logic member,
`not_value(a: ModelOf<Self>) -> ModelOf<Output>`, and gives
`@(r === Self::not_value(self))`: the model of an unsigned integer is a
`Nat`, which has no `Complement`, so `Not` cannot require one of its
models. `Neg` and `Not` have
no `Rhs`, and their members take `self` alone. An implementation states
its members' contracts as the trait does (`gen.trait.contract`), and
writes the assurance parameter without its default, which it takes from
the trait (P0116). An implementation whose operation
cannot fail defines its `_ok` member as `true`, and its operator then
owes nothing.

r[ops.trait.forms]
An operator on a non-primitive type is written in one of three forms,
which differ only in how the bound is met:

| Written | Means | The bound is met |
|---|---|---|
| `a + b` | `a.add<Proved>(b)` | As a hole, from the facts in scope (`logic.hole`) |
| `a.add<Asserted>(b)` | The member at `Asserted` | By a test, which aborts when it is false; needs `&Abort` |
| `a.add(b) # {bound: h}` | `a.add<Proved>(b)` | By `h`, a proof of `Add::add_ok(a, b)`; nothing is searched |

The third form passes the entry by name (`fn.contract.explicit.named`);
`&A::Token` is `&()` and is found as usual. `by` after the operator is an
error (`ops.by.ops`), whose help shows the third form.

r[ops.trait.prim]
`std` implements `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Shl`, `Shr`,
`BitAnd`, `BitOr`, `BitXor` and `Not`, and each of their `OpAssign`
traits, for every built-in integer type, and `Neg` for every signed one,
at `Rhs = Self` and `Output = Self`, except `Shl` and `Shr`, whose `Rhs`
is `u32`. The models are `Nat` and `Int`, whose logic operators are
built in, so the result is the operation's exact value, widened to
`Int` for an unsigned `-`. The `_ok` member of an operation with a row
in `ops.by.prop` is that row's proposition, and `true` for `&`, `|`,
`^`, `>>` and `!`. For `&`, `|`, `^`, `<<` and `>>` the logic
operators on `Nat` and `Int` give the result of `ops.int.bits` exactly:
on a signed operand the infinite two's complement result is the `W`-bit
one, and on an unsigned one the result is in range. `not_value` is
`pow2(W) - 1 - a` for an unsigned type and `!a` for a signed one.

These members are the integer types' methods with an assurance
(`ops.assurance`): a type has no other method of the same name
(P0219), so `a.add<Asserted>(b)` on two `u32`s calls `<u32 as Add>::add`.
The body of each member with a bound is the primitive in the
assurance's mode, so code generic in `T: Add` compiles, at `T = u32`, to
the primitive. A use of the operator on integer operands is the
primitive itself, never a call of the trait. The `_ok` members are
opaque outside their implementations (`logic.unfold.lookup`), so each
type's inherent implementation, in the same module, declares the public
lemmas `<op>_ok_eq(a, b) -> @(Self::<op>_ok(a, b) === p)`, where `p` is
the proposition, `<op>_assign_ok_eq` likewise, and `not_value_eq`:
`u32::add_ok_eq(a, b)`.

r[ops.trait.gives]
A member of `std` that takes an assurance gives back, when it returns,
the bound it was called with, at every assurance: at `Asserted` the test
passed, and at `Proved` the caller proved it. It also gives its exact
result. This is the library's rule that a function gives the facts its
body establishes about its result, applied to every operator trait
member, to the integer methods of `ops.assurance`, and to
implementations, which state the trait's `gives` (`gen.trait.contract`).

## Compound assignment

r[ops.trait.assign]
`x op= e`, where `x` is not of a built-in scalar type, calls the member
of the operation's `OpAssign` trait with `&mut x` as the receiver. Each
`OpAssign` trait has the shape of `AddAssign`, which states its own
bound and gives the final value with the logic operator:

```
pub trait AddAssign<Rhs = Self>
where
    ModelOf<Self>: Sum<ModelOf<Rhs>>,
    ModelOf<Self>: Widen<<ModelOf<Self> as Sum<ModelOf<Rhs>>>::Output>,
{
    logic fn add_assign_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    fn add_assign<A: Assurance = Proved>(&mut self, rhs: Rhs)
        needs(&A::Token, bound: A::Bound<{Self::add_assign_ok(self, rhs)}>)
        gives(@(Self::add_assign_ok(self, rhs)), @(widen(final!(self)) === self + rhs));
}
```

The traits are `AddAssign`, `SubAssign`, `MulAssign`, `DivAssign`,
`RemAssign`, `ShlAssign`, `ShrAssign`, `BitAndAssign`, `BitOrAssign` and
`BitXorAssign`, each requiring the logic trait its operator's trait
requires. An `OpAssign` trait does
not require the operator's trait, as in Rust. The three forms of
`ops.trait.forms` apply: `x += e`, `x.add_assign<Asserted>(e)`, and
`x.add_assign(e) # {bound: h}`. `x` is any place that may be borrowed
mutably, a field behind `&mut` included. A type that implements `Add`
and not `AddAssign` has no `+=`.

## Indexing

r[ops.index.trait]
Unless `v` is an array or a slice (`ops.by.ops`), `v[i]` is the place
`*v.index<Proved>(i)`, and, where a mutable place is needed,
`*v.index_mut<Proved>(i)`. The traits have an associated permission for
implementers that read through a reference (`gen.trait.perm`), and the
shape of `ops.trait.shape`:

```
pub trait Index<I> {
    type Output;
    type Needs: ?Discard + Fungible;
    logic fn in_bounds(v: ModelOf<Self>, i: ModelOf<I>) -> Prop;
    logic fn index_value(v: ModelOf<Self>, i: ModelOf<I>) -> ModelOf<Output>;
    fn index<A: Assurance = Proved>(&self, i: I) -> (r: &Output)
        needs(&Needs, &A::Token, bound: A::Bound<{Self::in_bounds(self, i)}>)
        gives(@(Self::in_bounds(self, i)), @(r === Self::index_value(self, i)));
}

pub trait IndexMut<I>: Index<I> {
    fn index_mut<A: Assurance = Proved>(&mut self, i: I) -> &mut <Self as Index<I>>::Output
        needs(&<Self as Index<I>>::Needs, &A::Token,
              bound: A::Bound<{Self::in_bounds(self, i)}>)
        gives(@(Self::in_bounds(self, i)));
}
```

In these signatures a reference stands for its referent's model
(`logic.capture`). The explicit form is `v.index(i) # {bound: h}`.
`IndexMut` states no frame: what the rest of `v` is after a write through
the result is the implementation's own contract. A method that returns
an `Option` and owes nothing, such as `get`, is an ordinary method of the
type and is not part of the trait.

## Comparison

r[ops.trait.compare]
`a == b` calls `PartialEq::eq(&a, &b)` and `a != b` calls
`PartialEq::ne(&a, &b)`, which `PartialEq` provides as `!self.eq(other)`
with `gives(@(r <==> !(self == other)))`. `a < b` calls
`PartialOrd::lt(&a, &b)`, and `le`, `gt`, `ge` likewise; each is a
member `PartialOrd` provides from `partial_cmp`. A program implements
`PartialEq` and `PartialOrd` by writing `eq` and `partial_cmp`. The
provided members are not overridden. Comparison owes nothing and takes
no assurance.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `ops.assurance` (RFC 0003, accepted) | `Assurance` states a bound with an associated proof type in place of the disjunction with `exempt()`, and a method gives back the bound it was called with. See below |
| `ops.index` | Replaced by `ops.index.trait`: the member `at` becomes `index`, with an assurance; the parameter `P` becomes the associated type `Needs`; `index_value` and `IndexMut` are added |
| `logic.ops.total` | Logic `&`, `\|`, `^`, `<<`, `>>` on `Nat` and `Int`, and `!` on `Int`, are added with the meanings of `ops.trait.logic`; each logic operator other than on `Nat`, `Int` and `Bool` is a call of its trait. `logic.prop.forms` is unchanged: these operators build values, not propositions |
| `types.logical.snapshot.int` | A bounded integer type has `&`, `\|`, `^`, `>>` and `!` within its width, as `ops.trait.logic` states. It still has no arithmetic |
| `mod.std.builtin`, `types.class` | A new built-in class `Proof` in `std::class`, beside `Copy`, `Discard` and `Logical`: see `types.class.proof` below |
| `ops.by.ops` (RFC 0036, accepted) | The explicit form of an operation that is a library member passes the bound by name, as `v.index(i) # {bound: h}` or `a.add(b) # {bound: h}`, not positionally as `v.index(i) # (h)`, since a positional `#` must supply every entry (`fn.contract.explicit.named`). P0323's help shows the named form |

The new rule `types.class.proof`: `Proof` is the class of proof types.
A type is `Proof` exactly when it is a proof type `@P`, or a type
parameter or associated type declared `Proof`. An associated type
declared `Proof` is checked at each implementation, as `Discard` is
(`gen.assoc.discard`): an implementation whose value is not `Proof` is an
error. A contract entry whose type is `Proof` is a proof entry
(`fn.contract`), whether it is written `@(..)` or not, so it is erased,
filled as a hole, or passed by name. `Proof` is never derived and a user
type cannot implement it.

The revised `ops.assurance`:

```
trait Assurance {
    type Token: ?Discard + Fungible;          // what handling a failure needs
    type Bound<p: Prop>: Proof;               // a proof type: what a call owes for the bound p
    // a bound owed for `p` serves for anything `p` implies
    logic fn weaken<p: Prop, q: Prop>(b: Self::Bound<p>, h: @(p ==> q)) -> Self::Bound<q>;
    // what a body does where its bound is false
    fn fail<p: Prop>(b: Self::Bound<p>, h: @(!p)) -> ! needs(&Token);
}
```

A proposition given as `Bound`'s argument is written in braces when it is
more than a name, as any expression in a generic argument list:
`A::Bound<{x + x < pow2(32)}>`. `Proved` implements it with `Token = ()` and `Bound<p> = @p`, so its
`fail` cannot be reached: `b` and `h` contradict each other. `Asserted`
implements it with `Token = Abort` and `Bound<p> = @true`, which any
caller holds, and its `fail` calls `abort`. `Bound<p>` is declared
`Proof`, so every implementation's value must be a proof type
(`types.class.proof`), and generic code and the core know an entry of
type `A::Bound<{..}>` is a proof entry: it is erased, and filled as a
hole or passed by name like any `@(..)` entry. `exempt()`, `fail()`'s old
signature and the lemma `Asserted::exempted` are withdrawn. Each
operation of `ops.no-test` has a method on its type with an assurance as
a type parameter, which is the member of its operator trait
(`ops.trait.prim`). It needs `&A::Token` and `A::Bound<p>`, where `p` is
the trait's `_ok` member, which `std` states and exports as the bound,
fails where `p` is false, and gives `p`:

```
fn add<A: Assurance>(self, rhs: u32) -> (r: u32)
    needs(&A::Token, bound: A::Bound<{Self::add_ok(self, rhs)}>)
    gives(@(Self::add_ok(self, rhs)), @(widen(r) === self + rhs))
```

At `A = Proved` the entry is `@(<u32 as Add>::add_ok(a, b))`, found as a
hole once `u32::add_ok_eq(a, b)` is in scope, or passed as
`# {bound: h}`. At `A = Asserted` it is `@true`, and the call
owes only `&Abort`. In code generic over `A`, the function's own bound is
passed on, through `A::weaken` where the callee's bound is a consequence
of it.

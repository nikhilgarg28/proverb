# 38. Proposed: operator traits (RFC 0037)

**Every rule in this chapter is proposed by
[RFC 0037](../design/rfcs/0037-operator-traits.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 6 beside `ops.assurance`
([18-proposed-fungible-contracts](18-proposed-fungible-contracts.md)),
and `ops.index` is replaced by `ops.index.trait`.

## Which operator calls which member

r[ops.trait]
An operator whose operands are all of built-in integer types is a
primitive of the core (`ops.by.ops`). Any other use of an operator in
runtime code is a call of a member of a trait of `std::ops` or
`std::cmp`, with the left operand as the receiver:

| Operator | Trait | Member | Obligation |
|---|---|---|---|
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b` | `Add`, `Sub`, `Mul`, `Div`, `Rem` | `add`, `sub`, `mul`, `div`, `rem` | Yes (`ops.trait.shape`) |
| `a << b`, `a >> b` | `Shl`, `Shr` | `shl`, `shr` | Yes |
| `a & b`, `a \| b`, `a ^ b` | `BitAnd`, `BitOr`, `BitXor` | `bitand`, `bitor`, `bitxor` | Yes |
| `-a`, `!a` | `Neg`, `Not` | `neg`, `not` | Yes |
| `v[i]`, `v[a..b]` | `Index`, `IndexMut` | `index`, `index_mut` | Yes (`ops.index.trait`) |
| `a == b`, `a != b` | `PartialEq` | `eq`, `ne` | No |
| `a < b`, `a <= b`, `a > b`, `a >= b` | `PartialOrd` | `lt`, `le`, `gt`, `ge` | No |

Each trait is a language item (`mod.std.lang`). The operator calls the
member through the trait whatever the receiver's type declares under the
same name. `&&` and `||` call nothing. The logic's operators (`===`,
`==>`, arithmetic on `Nat` and `Int`) are not runtime operators and call
nothing.

## The shape of an operator trait

r[ops.trait.shape]
Each operator trait with an obligation has the shape of `Add`. It states
when the operation is defined and what its result is, as logic members,
and its runtime member takes an assurance (`ops.assurance`) whose default
is `Proved`:

```
pub trait Add<Rhs = Self> {
    type Out;
    // when `a + b` is defined
    logic fn add_ok(a: Self, b: Rhs) -> Prop;
    // what it is
    logic fn add_value(a: Self, b: Rhs) -> Out;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Out)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(Self::add_ok(self, rhs) && r === Self::add_value(self, rhs)));
    // the operation with its bound given explicitly
    fn add_by(self, rhs: Rhs, h: @(Self::add_ok(self, rhs))) -> (r: Out)
        gives(@(r === Self::add_value(self, rhs)))
    { self.add<Proved>(rhs) # {bound: Proved::given(h)} }
}
```

In logic, a runtime value stands for its model. `Neg` and `Not` have no
`Rhs` and their members take `self` alone. An implementation whose
operation cannot fail defines its `_ok` member as `true`, and its
operator then owes nothing.

r[ops.trait.forms]
An operator on a non-primitive type is written in one of three forms,
which differ only in how the bound is met:

| Written | Means | The bound is met |
|---|---|---|
| `a + b` | `a.add<Proved>(b)` | As a hole, from the facts in scope (`logic.hole`) |
| `a.add<Asserted>(b)` | The member at `Asserted` | By a test, which aborts when it is false; needs `&Abort` |
| `a.add_by(b, h)` | The provided member | By `h`, a proof of `Add::add_ok(a, b)`; nothing is searched |

`by` after the operator is an error (`ops.by.ops`), whose help names the
`_by` member.

r[ops.trait.prim]
`std` implements each operator trait of the first table for every
built-in integer type at `Rhs = Self` and `Out = Self` (and `Shl`, `Shr`
at `Rhs = u32`). The `_ok` member is the proposition `ops.by.prop` gives
the primitive, and the `_value` member is its exact result. Each member's
body calls the method of the integer type with the same assurance
(`ops.assurance`), whose body is a primitive. So code generic in `T: Add`
compiles, at `T = u32`, to the primitive. A use of the operator on
integer operands is the primitive itself, never a call of the trait.

## Compound assignment

r[ops.trait.compound]
`x op= e`, where `x` is not of a built-in integer type, means
`x = x op e`, with `x` evaluated as a place once. Its bound is the
operator's. No trait of its own is called.

## Indexing

r[ops.index.trait]
Unless `v` is an array or a slice (`ops.by.ops`), `v[i]` is the place
`*v.index<Proved>(i)`, and, where a mutable place is needed,
`*v.index_mut<Proved>(i)`. The traits have a permission
parameter for implementers that read through a reference, and the shape
of `ops.trait.shape`:

```
pub trait Index<I, P = ()> {
    type Out;
    logic fn in_bounds(v: Self, i: I) -> Prop;
    fn index<A: Assurance = Proved>(&self, i: I) -> &Out
        needs(&P, &A::Token, bound: @(A::exempt() || Self::in_bounds(self, i)))
        gives(@(Self::in_bounds(self, i)));
    fn index_by(&self, i: I, h: @(Self::in_bounds(self, i))) -> &Out
        needs(&P)
    { self.index<Proved>(i) # {bound: Proved::given(h)} }
}

pub trait IndexMut<I, P = ()>: Index<I, P> {
    fn index_mut<A: Assurance = Proved>(&mut self, i: I) -> &mut Out
        needs(&P, &A::Token, bound: @(A::exempt() || Self::in_bounds(self, i)))
        gives(@(Self::in_bounds(self, i)));
    fn index_mut_by(&mut self, i: I, h: @(Self::in_bounds(self, i))) -> &mut Out
        needs(&P)
    { self.index_mut<Proved>(i) # {bound: Proved::given(h)} }
}
```

A method that returns an `Option` and owes nothing, such as `get`, is an
ordinary method of the type and is not part of the trait.

## The lemma that gives a proved bound

r[ops.trait.given]
`std` declares on `Proved` the lemma
`logic fn given(h: @p) -> @(Proved::exempt() || p)`, proved from the
definition of `||`. It is how a proof of a bound alone is passed to an
entry that takes an assurance's disjunction.

## Comparison

r[ops.trait.compare]
`a == b` calls `PartialEq::eq(&a, &b)` and `a != b` calls
`PartialEq::ne`, which `PartialEq` provides as `!self.eq(other)`. `a < b`
calls `PartialOrd::lt(&a, &b)`, and `le`, `gt`, `ge` likewise; each is a
member `PartialOrd` provides from `partial_cmp`. Comparison owes nothing
and takes no assurance. Both operands are borrowed.

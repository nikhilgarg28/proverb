# 38. Proposed: operator traits (RFC 0037)

**Every rule in this chapter is proposed by
[RFC 0037](../design/rfcs/0037-operator-traits.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 6 beside `ops.assurance`
([18-proposed-fungible-contracts](18-proposed-fungible-contracts.md)),
and `ops.index` is replaced by `ops.index.trait`.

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
| `v[i]`, `v[a..b]` | `Index`, `IndexMut` | `index`, `index_mut` | `v` borrowed, `i` by value | `ops.index.trait` |
| `a == b`, `a != b` | `PartialEq` | `eq`, `ne` | Both borrowed | None |
| `a < b`, `a <= b`, `a > b`, `a >= b` | `PartialOrd` | `lt`, `le`, `gt`, `ge` | Both borrowed | None |

Each trait is a language item (`mod.std.lang`). The operator calls the
member through the trait whatever the receiver's type declares under the
same name. An operand is not dereferenced: with `a: &T`, `a < b` compares
`&T`s, and `*a < *b` compares `T`s. `&&` and `||` call nothing. The
logic's operators (`===`, `==>`, arithmetic on `Nat` and `Int`) are not
runtime operators and call nothing.

## The shape of an operator trait

r[ops.trait.shape]
Each operator trait with an obligation has the shape of `Add`. It states,
as logic members over the operands' models, when the operation is
defined and what its result is. Its runtime member takes an assurance
(`ops.assurance`) whose default is `Proved`:

```
pub trait Add<Rhs = Self> {
    type Out;
    // when `a + b` is defined
    logic fn add_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    // what it is
    logic fn add_value(a: ModelOf<Self>, b: ModelOf<Rhs>) -> ModelOf<Out>;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Out)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(r === Self::add_value(self, rhs)));
    // the operation with its bound given explicitly
    fn add_by(self, rhs: Rhs, h: @(Self::add_ok(self, rhs))) -> (r: Out)
        gives(@(r === Self::add_value(self, rhs)))
    { self.add<Proved>(rhs) # {bound: Proved::given(Self::add_ok(self, rhs), h)} }
}
```

`Neg` and `Not` have no `Rhs`, and their members take `self` alone. An
implementation states its members' signatures as the trait does, the
default `= Proved` included (`gen.trait.contract`). `add_by` is provided
and is not overridden. An implementation whose operation cannot fail
defines its `_ok` member as `true`, and its operator then owes nothing.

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
`std` implements `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Shl`, `Shr`,
`BitAnd`, `BitOr`, `BitXor` and `Not` for every built-in integer type,
and `Neg` for every signed one, at `Rhs = Self` and `Out = Self`, except
`Shl` and `Shr`, whose `Rhs` is `u32`. The `_ok` member of an operation
with a row in `ops.by.prop` is that row's proposition, and `true` for
`&`, `|`, `^`, `>>` and `!`. The `_value` member is the operation's exact
result in logic (`ops.result-facts`, `ops.int.bits`). Each implementation also declares the public lemma
`<op>_ok_eq(a, b) -> @(Self::<op>_ok(a, b) === p)`, where `p` is that
proposition, so that code which cannot open the body (`logic.unfold.lookup`)
can rewrite with it. Each runtime member calls the method of the integer
type with the same assurance (`ops.assurance`), whose body is a
primitive. So code generic in `T: Add` compiles, at `T = u32`, to the
primitive. A use of the operator on integer operands is the primitive
itself, never a call of the trait.

## Compound assignment

r[ops.trait.compound]
`x op= e`, where `x` is not of a built-in scalar type, means
`x = x op e`, with the place `x` evaluated once. Its bound is the
operator's. No trait of its own is called. It moves the value out of `x`
and assigns the result, so `x` is a place that may be moved out of and
assigned: a local, or a place of a `Copy` type.

## Indexing

r[ops.index.trait]
Unless `v` is an array or a slice (`ops.by.ops`), `v[i]` is the place
`*v.index<Proved>(i)`, and, where a mutable place is needed,
`*v.index_mut<Proved>(i)`. The traits have an associated permission for
implementers that read through a reference (`gen.trait.perm`), and the
shape of `ops.trait.shape`:

```
pub trait Index<I> {
    type Out;
    type Needs: ?Discard + Fungible;
    logic fn in_bounds(v: ModelOf<Self>, i: ModelOf<I>) -> Prop;
    logic fn index_value(v: ModelOf<Self>, i: ModelOf<I>) -> ModelOf<Out>;
    fn index<A: Assurance = Proved>(&self, i: I) -> (r: &Out)
        needs(&Needs, &A::Token, bound: @(A::exempt() || Self::in_bounds(self, i)))
        gives(@(r === Self::index_value(self, i)));
    fn index_by(&self, i: I, h: @(Self::in_bounds(self, i))) -> (r: &Out)
        needs(&Needs)
        gives(@(r === Self::index_value(self, i)))
    { self.index<Proved>(i) # {bound: Proved::given(Self::in_bounds(self, i), h)} }
}

pub trait IndexMut<I>: Index<I> {
    fn index_mut<A: Assurance = Proved>(&mut self, i: I) -> &mut <Self as Index<I>>::Out
        needs(&<Self as Index<I>>::Needs, &A::Token,
              bound: @(A::exempt() || Self::in_bounds(self, i)));
    fn index_mut_by(&mut self, i: I, h: @(Self::in_bounds(self, i))) -> &mut <Self as Index<I>>::Out
        needs(&<Self as Index<I>>::Needs)
    { self.index_mut<Proved>(i) # {bound: Proved::given(Self::in_bounds(self, i), h)} }
}
```

In these signatures a reference stands for its referent's model
(`logic.capture`). `IndexMut` states no frame: what the rest of `v` is
after a write through the result is the implementation's own contract.
A method that returns an `Option` and owes nothing, such as `get`, is an
ordinary method of the type and is not part of the trait.

## The lemma that gives a proved bound

r[ops.trait.given]
`std` declares on `Proved` the lemma
`logic fn given(p: Prop, h: @p) -> @(Proved::exempt() || p)`, proved by
introducing the right side of `||`. It is how a proof of a bound alone
is passed to an entry that takes an assurance's disjunction.

## Comparison

r[ops.trait.compare]
`a == b` calls `PartialEq::eq(&a, &b)` and `a != b` calls
`PartialEq::ne(&a, &b)`, which `PartialEq` provides as `!self.eq(other)`
with `gives(@(r <==> !(self == other)))`. `a < b` calls
`PartialOrd::lt(&a, &b)`, and `le`, `gt`, `ge` likewise; each is a
member `PartialOrd` provides from `partial_cmp`. The provided members are
not overridden. Comparison owes nothing and takes no assurance.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `ops.index` | Replaced by `ops.index.trait`: the member `at` becomes `index`, with an assurance; the parameter `P` becomes the associated type `Needs`; `index_value`, `index_by` and `IndexMut` are added |
| `ops.by.ops` (RFC 0036, accepted) | The explicit form of an operation that is a library member is that trait's `_by` member, as `v.index_by(i, h)` or `a.add_by(b, h)`, not `v.index(i) # (h)`. A positional `#` must supply every entry (`fn.contract.explicit.named`), and the `bound` entry is a disjunction with the assurance's `exempt()`. P0323's help names the `_by` member |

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

r[ops.trait.shape]
Each operator trait with an obligation has the shape of `Add`. It states,
as logic members over the operands' models, when the operation is
defined and what its result is. Its runtime member takes an assurance
(`ops.assurance`) whose default is `Proved`, and gives back both the
bound and the result:

```
pub trait Add<Rhs = Self> {
    type Output;
    // when `a + b` is defined
    logic fn add_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    // what it is; logic `a + b` means this (`ops.trait.logic`)
    logic fn add_value(a: ModelOf<Self>, b: ModelOf<Rhs>) -> ModelOf<Output>;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Output)
        needs(&A::Token, bound: A::Bound<{Self::add_ok(self, rhs)}>)
        gives(@(Self::add_ok(self, rhs)), @(r === self + rhs));
}
```

`Neg` and `Not` have no `Rhs`, and their members take `self` alone. The
members of the other traits are named after the operation as `Add`'s
are: `sub_ok` and `sub_value`, `shl_ok` and `shl_value`, and so on. An
implementation states its members' signatures as the trait does, the
default `= Proved` included (`gen.trait.contract`). An implementation
whose operation cannot fail defines its `_ok` member as `true`, and its
operator then owes nothing.

r[ops.trait.logic]
In logic code, an operator of the table in `ops.trait` whose left operand
has a runtime type `T` that is not a built-in scalar type means the
`_value` member of `T`'s implementation, chosen by `T` and the right
operand's runtime type: `a + b` is `<T as Add<R>>::add_value(a, b)`. On
operands of built-in integer types it keeps its meaning on their models,
`Nat` and `Int` (`logic.ops.total`). On a value whose type is only a
logical type, such as a parameter of type `ModelOf<T>`, there is no
runtime type to find the trait by, and the `_value` member is written by
name. So `r === self + rhs` in `ops.trait.shape` states that the result
is `add_value(self, rhs)`, and the trait agrees with itself by
construction.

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
is `u32`. The `_ok` member of an operation with a row in `ops.by.prop`
is that row's proposition, and `true` for `&`, `|`, `^`, `>>` and `!`.
The `_value` member is the operation's exact result in logic
(`ops.result-facts`, `ops.int.bits`). Each implementation also declares
the public lemmas `<op>_ok_eq(a, b) -> @(Self::<op>_ok(a, b) === p)`,
where `p` is that proposition, and `<op>_value_eq(a, b) ->
@(Self::<op>_value(a, b) === v)`, where `v` is the result in `Nat` or
`Int`, so that code which cannot open the bodies
(`logic.unfold.lookup`) can rewrite with them. Each runtime member calls
the method of the integer type with the same assurance
(`ops.assurance`), whose body is a primitive. So code generic in
`T: Add` compiles, at `T = u32`, to the primitive. A use of the operator
on integer operands is the primitive itself, never a call of the trait.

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
bound and gives the final value through the operator's logic meaning
(`ops.trait.logic`):

```
pub trait AddAssign<Rhs = Self>: Add<Rhs, Output = Self> {
    logic fn add_assign_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    fn add_assign<A: Assurance = Proved>(&mut self, rhs: Rhs)
        needs(&A::Token, bound: A::Bound<{Self::add_assign_ok(self, rhs)}>)
        gives(@(Self::add_assign_ok(self, rhs)), @(final(self) === self + rhs));
}
```

The traits are `AddAssign`, `SubAssign`, `MulAssign`, `DivAssign`,
`RemAssign`, `ShlAssign`, `ShrAssign`, `BitAndAssign`, `BitOrAssign` and
`BitXorAssign`. Each requires the operator's trait at `Output = Self`, so
that `self + rhs` in its `gives` has a meaning, and has a bound of its
own, which an implementation may make weaker than the operator's. The
three forms of `ops.trait.forms` apply: `x += e`,
`x.add_assign<Asserted>(e)`, and `x.add_assign(e) # {bound: h}`. `x` is
any place that may be borrowed mutably, a field behind `&mut` included.
A type that implements `Add` and not `AddAssign` has no `+=`.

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
| `ops.by.ops` (RFC 0036, accepted) | The explicit form of an operation that is a library member passes the bound by name, as `v.index(i) # {bound: h}` or `a.add(b) # {bound: h}`, not positionally as `v.index(i) # (h)`, since a positional `#` must supply every entry (`fn.contract.explicit.named`). P0323's help shows the named form |

The revised `ops.assurance`:

```
trait Assurance {
    type Token: ?Discard + Fungible;          // what handling a failure needs
    type Bound<p: Prop>;                      // a proof type: what a call owes for the bound p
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
caller holds, and its `fail` calls `abort`. `Bound<p>` is a proof type in
every implementation, so the entry is erased. `exempt()`, `fail()`'s old
signature and the lemma `Asserted::exempted` are withdrawn. Each
operation of `ops.no-test` has a method on its type with an assurance as
a type parameter, which needs `&A::Token` and `A::Bound<p>`, where `p` is
the bound, calls `fail` where `p` is false, and gives `p`:

```
fn add<A: Assurance>(self, b: u32) -> (r: u32)
    needs(&A::Token, bound: A::Bound<{self + b < pow2(32)}>)
    gives(@(self + b < pow2(32)), @(r === self + b))
```

At `A = Proved` the entry is `@(self + b < pow2(32))`, found as a hole or
passed as `# {bound: h}`. At `A = Asserted` it is `@true`, and the call
owes only `&Abort`. In code generic over `A`, the function's own bound is
passed on, through `A::weaken` where the callee's bound is a consequence
of it.

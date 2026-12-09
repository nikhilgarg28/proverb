# RFC 0037: Operator traits

- **Status:** proposed
- **Issue:** issues/operator-traits.md
- **Supersedes:** none

## Summary

An operator on a type that is not a built-in integer calls a member of a
trait of `std`: `a + b` calls `Add::add`, `x += e` calls
`AddAssign::add_assign`, `v[i]` calls `Index::index`, `a < b` calls
`PartialOrd::lt`. Each trait with an obligation follows the pattern RFC
0003 set for the integer methods. It states when the operation is
defined (`add_ok`) as a logic member, and states its result with the
logic's own `+`. Logic operators are traits of `std::logical` (`Sum`,
`Difference`, `Product`, `Quotient`, `Remainder`, `Negation`,
`Intersection`, `Union`, `SymmetricDifference`, `ShiftLeft`,
`ShiftRight`, `Complement`), which `Nat` and `Int` implement and a
type's model may implement. The logic gains the bit operators. Its runtime
member takes an assurance whose default is `Proved`, and gives back the
bound and the result:

| Written | The bound is met |
|---|---|
| `a + b` | From the facts in scope, as a hole |
| `a.add<Asserted>(b)` | By a test that aborts; needs `&Abort` |
| `a.add(b) # {bound: h}` | By `h`; nothing is searched |

To make the third form need no new member name, this RFC amends RFC
0003's `Assurance`: the bound entry is `@(A::bound(p))`, where the logic
member `bound` is `p` at `Proved` and `true` at `Asserted`, in place of
the disjunction `A::exempt() || p`. It also amends RFC 0003's integer
methods to give back their bound.

`std` implements the traits for every integer type, with bodies that end
at the core's primitives, so code generic over `T: Add` compiles at
`T = u32` to the primitive. An operator on two integers is still the
primitive itself, and takes `by` (RFC 0036).

This RFC adds chapter 38 (`ops.trait`, `ops.trait.shape`,
`ops.trait.logic`, `ops.trait.model`, `ops.trait.forms`, `ops.trait.prim`,
`ops.trait.gives`, `ops.trait.assign`, `ops.index.trait`,
`ops.trait.compare`). On acceptance `ops.index.trait` replaces
`ops.index`, RFC 0003's `ops.assurance` is revised (`bound`, `weaken`,
the new `fail`, methods give their bound), and RFC 0036's `ops.by.ops`
names `v.index(i) # {bound: h}` as the explicit form. It depends on RFC
0003 (accepted, PR #114), RFC 0036 (accepted, PR #142) and RFC 0018
(language items). Accepting it authorizes the chapter, its 18 package
examples, and the rewrite of RFC 0003's five examples that use an assurance to
`bound`. Nothing has run.

## Motivation

RFC 0003 left operators on other types out: "No arithmetic operator is
[bound to an interface that a program implements]". Without that, generic
numeric code cannot be written, and every user number type (a fixed-point
type, a checked index, a `Duration`) needs named methods. The owner
decided on 2026-12-09 that `+` on a non-primitive type goes through
`std::ops::Add`, whose implementations end at the primitive `+`, and that
every such operator has the same three forms as the integers: a natural
form that proves, an asserted form, and an explicit proof.

```
fn sum<T: Add<Output = T>>(a: T, b: T) -> (r: T)
    needs(@(T::add_ok(a, b)))
    gives(@(r === a + b))
{
    a + b
}
```

## Design

The rules are in
[spec/38-proposed-operator-traits.md](../../spec/38-proposed-operator-traits.md).

**Which member.** Each runtime operator names one trait member
(`ops.trait`). Integer operands are the primitive (`ops.by.ops`), never
the trait. The traits are language items, found by `Lang` value, not by
path (`mod.std.lang`, RFC 0018).

**The shape.** `Add` is the pattern (`ops.trait.shape`):

```
pub trait Add<Rhs = Self>
where
    ModelOf<Self>: Sum<ModelOf<Rhs>>,
    ModelOf<Self::Output>: Widen<<ModelOf<Self> as Sum<ModelOf<Rhs>>>::Output>,
{
    type Output;
    logic fn add_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Output)
        needs(&A::Token, bound: @(A::bound(Self::add_ok(self, rhs))))
        gives(@(Self::add_ok(self, rhs)), @(widen(r) === self + rhs));
}
```

**Logic operators** (`ops.trait.logic`, `ops.trait.model`). In logic,
`a + b` on `Nat` or `Int` is built in, and on any other logical type is
`Sum::sum(a, b)`, as `a == b` is the type's `PartialEquiv` relation
(`logic.eq.equiv`). The arithmetic operators each have such a trait,
named for the result: `Sum`, `Difference`, `Product`, `Quotient`,
`Remainder`, `Negation`. `Add` requires its operands' models to have
`Sum`, and a bound `T: Add` implies that requirement, so generic code
writes only `T: Add` and may use `+` on `T`'s models. The math is kept
apart from the runtime operation, works on purely logical types (a
`Rational`, a matrix) and on bare models, and laws such as
associativity can later be stated once on the logical type. A type
implements `Model` to choose its model, or keeps its structural model;
either way its own package may implement `Sum` for `ModelOf<T>`. A
field-wise `#[model(derive(Sum))]` can come later.

`widen` covers one mismatch: `u32 - u32` is a `u32` whose model is
`Nat`, but logic `Nat - Nat` is an `Int`. `Widen<T>` is the identity on
every type and the inclusion of `Nat` in `Int`, so the trait states
`widen(r) === self - rhs`. At a concrete type where the two are the
same, a caller writes `r === a + b`.

The logic gains `&`, `|`, `^`, `<<` and `>>` on `Nat` and `Int`, as set
operations on bit positions (infinite two's complement for `Int`), and
`!` on `Int` (`-a - 1`) and on the bounded types within their width. A
`Nat` has no complement. Since the model of `u32` is `Nat`, `Not` alone
keeps a named member, `not_value`, for its result; the other bit and
shift traits require their logic traits as `Add` does.

**Assurance with a bound member.** RFC 0003's entry was
`@(A::exempt() || p)`. A caller with a proof `h` of `p` could not pass it
directly: it had to build the disjunction. The revised `Assurance` has
a logic member `bound(p: Prop) -> Prop`, `p` at `Proved` and `true` at
`Asserted`, and a member owes `@(A::bound(p))`. The entry is written
`@(..)`, so it is a proof entry by its syntax, in generic code too, with
no new class. `Proved` and `Asserted` are language items, and their
`bound` is transparent, so at `Proved` the entry is exactly `@p`: a hole
searches for it, and
`# {bound: h}` passes it. At `Asserted` it is `@true`, so the call owes
only `&Abort`, and the `prove!(Asserted::exempt())` line RFC 0003's
examples needed is gone. Generic code over `A` passes its own bound on,
through `A::weaken(bound, h)` where the callee's bound follows from its
own. `fail` takes the bound and a proof that `p` is false: at `Proved`
the two contradict each other, so it cannot be reached; at `Asserted` it
aborts. The entry is a proof, so it erases.

**Functions give their bound** (`ops.trait.gives`). A member that takes
an assurance gives back, when it returns, the bound it was called with:
at `Asserted` the test passed. The same holds for RFC 0003's integer
methods. This follows the owner's principle that functions give every
fact their body establishes about their result.

**Integer implementations** (`ops.trait.prim`). They are RFC 0003's
methods with an assurance: a type may not have an inherent method and a
trait member of one name (P0219), so `u32`'s `add<A>` is
`<u32 as Add>::add`, whose body is the primitive in `A`'s mode:

```
impl Add for u32 {
    type Output = u32;
    logic fn add_ok(a: Nat, b: Nat) -> Prop { a + b < pow2(32) }
    fn add<A: Assurance>(self, rhs: u32) -> (r: u32)
        needs(&A::Token, bound: @(A::bound(Self::add_ok(self, rhs))))
        gives(@(Self::add_ok(self, rhs)), @(widen(r) === self + rhs))
    { .. }
}

impl u32 {
    pub logic fn add_ok_eq(a: Nat, b: Nat) -> @(<u32 as Add>::add_ok(a, b) === (a + b < pow2(32))) {
        unfold!(<u32 as Add>::add_ok(a, b))
    }
}
```

**Opaque bodies.** An implementation's logic bodies are opaque outside
it (`logic.unfold.lookup`, RFC 0008): `unfold!` opens them only in the
implementation's context, which an inherent implementation of the same
type in the same module shares. A trait implementation declares only
the trait's members (P0112), so equations are exported from the inherent
implementation, and for a model from `impl ModelOf<T> { .. }`
(`ops.trait.model`). A caller therefore states its needs as
`Meters::add_ok(a, b)`, or rewrites with an equation the implementation
exports. `std` exports `<op>_ok_eq`, and `not_value_eq`, for every
integer implementation.

**Compound assignment** (`ops.trait.assign`) has ten `OpAssign` traits,
as Rust. `x += e` calls `AddAssign::add_assign(&mut x, e)`, which has its
own bound and gives `final!(self) === self + rhs`. `AddAssign` requires
`Add<Rhs, Output = Self>` so that the `+` in its `gives` has a meaning.
It works on any place that may be borrowed mutably, including a large
value behind `&mut`.

**Indexing** (`ops.index.trait`) has the same shape. Its permission
parameter `P` from `ops.index` becomes an associated `type Needs`, the
pattern of `gen.trait.perm`: a parameter that occurs only in `needs` is
explicit (`fn.contract.determined`), so `v[i]` could never have chosen
it. `Needs` is for permissions, found by type. Bounds are propositions
about the arguments, so they go through `A::bound(p)`, as for the
operators. `v[i]` is the place
`*v.index<Proved>(i)`. `v.index<Asserted>(i)` tests, and
`v.index(i) # {bound: h}` takes the proof. `at` is gone. A total method
such as `get(i) -> Option<&T>` is ordinary code of the type. `IndexMut`
states no frame.

**Comparison** (`ops.trait.compare`) calls `eq`, `ne`, `lt`, `le`, `gt`
and `ge`, which owe nothing and borrow both operands. Programs implement
`PartialEq` and `PartialOrd` by writing `eq` and `partial_cmp`, as in
Rust. `ne` states its result from `eq`'s. `lt` and the rest are provided
from `partial_cmp` and are not overridden, because `gen.std` gives
`PartialOrd` no named order on the model to state an override's contract
against. That is a gap in `gen.std`, not in this RFC.

**Operands are not dereferenced.** `a < b` with `a: &T` compares `&T`s.
`ops.deref.dot` applies only left of a dot.

**Against Rust.** Rust's `Add::add` and `Index::index` cannot fail
except by panicking, and nothing states when they would. Here the bound
is a logic member, and the natural form proves it. The panic of Rust's
`v[i]` becomes the explicit `v.index<Asserted>(i)`, which needs `&Abort`.

## Rules

| Rule | Examples |
|---|---|
| `ops.trait` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json`, `litmus-packages/operator-traits/integer-operator-is-primitive.accept.json`, `litmus-packages/operator-traits/compound-assignment.accept.json` |
| `ops.trait.shape` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json` |
| `ops.trait.logic` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json` |
| `ops.trait.model` | `litmus-packages/operator-traits/user-operator.accept.json` |
| `ops.trait.forms` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/user-operator-no-fact.reject.json`, `litmus-packages/operator-traits/user-operator-asserted.accept.json`, `litmus-packages/operator-traits/user-operator-asserted-without-abort.reject.json`, `litmus-packages/operator-traits/user-operator-explicit.accept.json`, `litmus-packages/operator-traits/user-operator-by.reject.json`, `litmus-packages/operator-traits/index-explicit.accept.json` |
| `ops.trait.prim` | `litmus-packages/operator-traits/generic-operator-at-integer.accept.json`, `litmus-packages/operator-traits/integer-operator-is-primitive.accept.json` |
| `ops.trait.gives` | `litmus-packages/operator-traits/user-operator-gives-bound.accept.json` |
| `ops.trait.assign` | `litmus-packages/operator-traits/compound-assignment.accept.json`, `litmus-packages/operator-traits/compound-assignment-no-fact.reject.json`, `litmus-packages/operator-traits/compound-assignment-without-trait.reject.json` |
| `ops.index.trait` | `litmus-packages/operator-traits/index-proved.accept.json`, `litmus-packages/operator-traits/index-no-fact.reject.json`, `litmus-packages/operator-traits/index-asserted.accept.json`, `litmus-packages/operator-traits/index-explicit.accept.json` |
| `ops.trait.compare` | `litmus-packages/operator-traits/comparison.accept.json` |
| `ops.assurance` | `litmus-packages/ops-assurance/asserted-method.accept.json`, `litmus-packages/ops-assurance/asserted-without-abort.reject.json`, `litmus-packages/ops-assurance/assurance-not-written.reject.json`, `litmus-packages/ops-assurance/generic-over-assurance.accept.json` |

`ops.trait.prim`, `ops.trait.gives` and `ops.trait.compare` have no
rejected example: each states what `std` declares or gives, and a
program cannot replace `std`. `ops.trait`, `ops.trait.shape` and
`ops.trait.logic` say which member an operator calls and what it means,
and `ops.trait.model` only permits an implementation;
a program is rejected through them only by the member's bound, which
`ops.trait.forms`' rejected examples show. The four `ops.assurance`
examples are RFC 0003's, rewritten to `bound`, and so is RFC 0003's
`litmus-packages/fn-determined/default-taken.accept.json`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Twenty-three operator traits in `std::ops` (thirteen operators and ten `OpAssign`) and thirteen logic traits in `std::logical` (`Sum`, `Difference`, `Product`, `Quotient`, `Remainder`, `Negation`, `Intersection`, `Union`, `SymmetricDifference`, `ShiftLeft`, `ShiftRight`, `Complement`, `Widen`); the logic gains bit and shift operators, each a language item; a package may implement traits for its types' models; `Index` gains `index_value` and an associated `Needs` in place of its parameter `P`; `PartialEq` gains `ne` and `PartialOrd` gains `lt`, `le`, `gt`, `ge` as provided members. `Assurance` gains `bound` and `weaken`, loses `exempt`, and `fail` takes the bound and its negation. Type checking types an operator on a non-integer operand, in runtime code, as a call of the member, and a logic operator on a logical type other than `Nat` and `Int` as a call of the logic trait's member |
| Contracts, logic and proofs | Each operator trait has a logic `_ok` member (and `Not` a `not_value` member), and each logic trait one member, all opaque outside their implementation (RFC 0008). An operator's bound is a hole like any call's `needs` entry, at `@(A::bound(p))`, which is `@p` at `Proved`. The integer `_ok_eq` and `not_value_eq` lemmas and each `weaken` are proved, not trusted |
| Ownership and permissions | Operands are taken by value, except that comparison borrows both, indexing borrows `v` and compound assignment borrows `x` mutably, as in Rust. `Index::Needs` is found by type, as any permission |
| Erasure and runtime behavior | A trait call is an ordinary call: specialized or through a dictionary (`gen.compile`). The bound is a proof entry and erases. At `Proved` the integer implementations compile to the primitive with no test |
| Modules, compilation and caching | None beyond RFC 0018's table |
| C interoperability | None |
| Diagnostics | A missing bound names the `_ok` member and suggests the three forms. `by` after an operator on a non-primitive type is RFC 0036's P0323, whose help shows `# {bound: h}`. `x += e` on a type without `AddAssign` names the trait |
| Trust model and Lean model | No new trust. The Lean model needs nothing new: these are trait members with contracts, and `bound` is a logic member (`gen.trait.logic`) |

## Alternatives

- **Keep operators to built-in types** (RFC 0003's text). Generic numeric
  code and user number types then have no operators.
- **Rust's traits, with no bound.** An `Add` whose `add` cannot state a
  precondition either can never fail, which is false for every bounded
  type, or fails silently.
- **`by` on every operator** (RFC 0036's B2 (b)). The owner narrowed
  `by` to the core's primitives.
- **An associated proof type `type Bound<p: Prop>: Proof`** (this RFC's
  third draft, built on the types side). It needed a new built-in class
  `Proof` so that generic code knew `A::Bound<{p}>` was a proof. The
  owner chose a logic member instead: `@(A::bound(p))` is a proof by its
  syntax, and `@p` stays the only way to write a proof type.
- **Keep RFC 0003's `exempt() || p`, with a `_by` member per trait**
  taking the bound alone (this RFC's first draft). It doubles every
  member and needs a lemma to build the disjunction. `bound` makes the
  ordinary member take the proof directly.
- **A logic member on each operator trait** (`add_value`), with logic
  `a + b` on a runtime-typed operand meaning it (this RFC's second draft).
  One trait per operator, but `+` then works only on values with a
  runtime type, not on purely logical types or bare models, and laws are
  restated per runtime type.
- **Compound assignment as `x = x op e`**, no trait (the first draft).
  It moves out of `x`, so it fails for a non-`Copy` value behind `&mut`.

## Prior art

Rust's `std::ops` gives the names and the `Rhs`/`Output` shape. Verus and
Prusti specify Rust's operators on integers but not through the traits.
Dafny has no operator overloading. The assurance parameter is RFC 0003's.

## Unresolved questions

The decisions are in [operator-traits](../../issues/operator-traits.md).
The owner decided all of them on 2026-12-09. The operators' language items are rows of RFC
0018's table, added there.

Implementation, after acceptance: std declares the traits, `Assurance`,
`Proved`, `Asserted` and the integer implementations (std thread); type
checking types operators on non-integer operands as member calls, and
logic operators on other logical types as logic trait calls (types); elaboration
fills the `bound` entry at its normalized type (elaboration).
Verification: the package examples become compiler tests as the stages
reach them.

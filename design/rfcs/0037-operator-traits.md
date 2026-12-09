# RFC 0037: Operator traits

- **Status:** draft
- **Issue:** issues/operator-traits.md
- **Supersedes:** none

## Summary

An operator on a type that is not a built-in integer calls a member of a
trait of `std`: `a + b` calls `Add::add`, `v[i]` calls `Index::index`,
`a < b` calls `PartialOrd::lt`. Each trait with an obligation follows the
pattern RFC 0003 set for the integer methods. It states when the
operation is defined (`add_ok`) and what it gives (`add_value`) as logic
members. Its runtime member takes an assurance whose default is `Proved`,
and a provided member takes the proof explicitly:

| Written | The bound is met |
|---|---|
| `a + b` | From the facts in scope, as a hole |
| `a.add<Asserted>(b)` | By a test that aborts; needs `&Abort` |
| `a.add_by(b, h)` | By `h`; nothing is searched |

`std` implements the traits for every integer type, with bodies that end
at the core's primitives, so code generic over `T: Add` compiles at
`T = u32` to the primitive. An operator on two integers is still the
primitive itself, and takes `by` (RFC 0036).

This RFC adds chapter 38 (`ops.trait`, `ops.trait.shape`,
`ops.trait.forms`, `ops.trait.prim`, `ops.trait.compound`,
`ops.index.trait`, `ops.trait.given`, `ops.trait.compare`). On
acceptance `ops.index.trait` replaces `ops.index`, whose member `at`
becomes `index` with an assurance. It depends on RFC 0003 (accepted, PR
#114), RFC 0036 (PR #142) and RFC 0018 (language items). Accepting it
authorizes the chapter and its 15 package examples. Nothing has run.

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
fn sum<T: Add<Out = T>>(a: T, b: T) -> (r: T)
    needs(@(T::add_ok(a, b)))
    gives(@(r === T::add_value(a, b)))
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
pub trait Add<Rhs = Self> {
    type Out;
    logic fn add_ok(a: Self, b: Rhs) -> Prop;
    logic fn add_value(a: Self, b: Rhs) -> Out;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Out)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(Self::add_ok(self, rhs) && r === Self::add_value(self, rhs)));
    fn add_by(self, rhs: Rhs, h: @(Self::add_ok(self, rhs))) -> (r: Out)
        gives(@(r === Self::add_value(self, rhs)))
    { self.add<Proved>(rhs) # {bound: Proved::given(h)} }
}
```

The `gives` holds after `add` returns at either assurance: at `Asserted`
a false bound aborts, so a return means it held. `add_by` exists because
the entry `bound` is a disjunction with `Proved::exempt()`; a proof of the
bound alone becomes one through the lemma `Proved::given`
(`ops.trait.given`), and `add_by` does that once for every caller.

**Integer implementations** (`ops.trait.prim`):

```
impl Add for u32 {
    type Out = u32;
    logic fn add_ok(a: u32, b: u32) -> Prop { a + b < pow2(32) }
    logic fn add_value(a: u32, b: u32) -> u32 { a + b }
    fn add<A: Assurance = Proved>(self, rhs: u32) -> (r: u32)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(Self::add_ok(self, rhs) && r === Self::add_value(self, rhs)))
    { u32::add<A>(self, rhs) }      // the inherent method of `ops.assurance`
}
```

`add_value` is a logic fn whose result type is `u32`'s model; `a + b`
there is the logic's sum, defined because `add_ok` is assumed where it is
used. The `_ok` members are exactly the propositions of `ops.by.prop`.

**Indexing** (`ops.index.trait`) has the same shape, with the permission
parameter `ops.index` already gives `Index` for implementers that read
through a reference. `v[i]` is the place `*v.index<Proved>(i)`.
`v.index<Asserted>(i)` tests, and `v.index_by(i, h)` takes the proof.
`at` is gone. A total method such as `get(i) -> Option<&T>` is ordinary
code of the type, as in Rust; it owes nothing and aborts never.

**Compound assignment** (`ops.trait.compound`) is `x = x op e`: no
`AddAssign`. **Comparison** (`ops.trait.compare`) calls `eq`, `ne`,
`lt`, `le`, `gt`, `ge`, which owe nothing.

**Against Rust.** Rust's `Add::add` and `Index::index` cannot fail
except by panicking, and nothing states when they would. Here the bound
is a logic member, the natural form proves it, and the panic of Rust's
`v[i]` is the explicit `v.index<Asserted>(i)`, which needs `&Abort`.

## Rules

| Rule | Examples |
|---|---|
| `ops.trait` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json`, `litmus-packages/operator-traits/integer-operator-is-primitive.accept.json` |
| `ops.trait.shape` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json` |
| `ops.trait.forms` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/user-operator-no-fact.reject.json`, `litmus-packages/operator-traits/user-operator-asserted.accept.json`, `litmus-packages/operator-traits/user-operator-by-member.accept.json`, `litmus-packages/operator-traits/user-operator-by.reject.json` |
| `ops.trait.prim` | `litmus-packages/operator-traits/generic-operator-at-integer.accept.json`, `litmus-packages/operator-traits/integer-operator-is-primitive.accept.json` |
| `ops.trait.compound` | `litmus-packages/operator-traits/compound-assignment.accept.json`, `litmus-packages/operator-traits/compound-assignment-no-fact.reject.json` |
| `ops.index.trait` | `litmus-packages/operator-traits/index-proved.accept.json`, `litmus-packages/operator-traits/index-no-fact.reject.json`, `litmus-packages/operator-traits/index-asserted.accept.json`, `litmus-packages/operator-traits/index-by-member.accept.json` |
| `ops.trait.given` | `litmus-packages/operator-traits/user-operator-by-member.accept.json`, `litmus-packages/operator-traits/index-by-member.accept.json` |
| `ops.trait.compare` | `litmus-packages/operator-traits/comparison.accept.json` |

`ops.trait.prim`, `ops.trait.given` and `ops.trait.compare` have no
rejected example: each states what `std` declares or calls, and a program
cannot replace `std`. `ops.trait` and `ops.trait.shape` say which member
an operator calls and what that member states; a program is rejected
through them only by the member's bound, which `ops.trait.forms`'
rejected examples show.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Thirteen operator traits in `std::ops`, each a language item; `PartialEq` gains `ne` and `PartialOrd` gains `lt`, `le`, `gt`, `ge` as provided members. Type checking types an operator on a non-integer operand as a call of the member, choosing the implementation by the left operand's type and `Rhs` |
| Contracts, logic and proofs | Each trait has two logic members. An operator's bound is a hole like any call's `needs` entry. `Proved::given` is a lemma, proved, not trusted |
| Ownership and permissions | Operands are taken by value except for comparison and indexing, which borrow, as in Rust. `Index`'s `P` is found as any permission |
| Erasure and runtime behavior | A trait call is an ordinary call: specialized or through a dictionary (`gen.compile`). At `Proved` the integer implementations compile to the primitive with no test |
| Modules, compilation and caching | None beyond RFC 0018's table |
| C interoperability | None |
| Diagnostics | A missing bound names the `_ok` member and suggests the three forms. `by` after an operator on a non-primitive type is RFC 0036's P0323, whose help names the `_by` member |
| Trust model and Lean model | No new trust. The Lean model needs nothing new: these are trait members with contracts |

## Alternatives

- **Keep operators to built-in types** (RFC 0003's text). Generic numeric
  code and user number types then have no operators.
- **Rust's traits, with no bound.** An `Add` whose `add` cannot state a
  precondition either can never fail, which is false for every bounded
  type, or fails silently.
- **`by` on every operator** (RFC 0036's B2 (b)). The owner narrowed
  `by` to the core's primitives; the `_by` member is the explicit slot
  here.
- **The decisions O1 to O8** of the issue list the other options for
  each choice.

## Prior art

Rust's `std::ops` gives the names and the `Rhs`/`Output` shape. Verus and
Prusti specify Rust's operators on integers but not through the traits.
Dafny has no operator overloading. The assurance parameter is RFC 0003's.

## Unresolved questions

The decisions O1 to O8 are in
[operator-traits](../../issues/operator-traits.md), each with a
recommendation. They block this RFC and std's `ops` module. The
operators' language items are rows of RFC 0018's table, added there.

Implementation, after acceptance: std declares the traits and the integer
implementations (std thread); type checking types operators on
non-integer operands as member calls (types); elaboration needs nothing
new beyond calls with contracts. Verification: the package examples
become compiler tests as the stages reach them.

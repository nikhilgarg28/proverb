# RFC 0037: Operator traits

- **Status:** proposed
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
becomes `index` with an assurance, and RFC 0036's `ops.by.ops` is
amended so that the explicit form it names is the `_by` member
(`v.index_by(i, h)`), not `v.index(i) # (h)`. It depends on RFC 0003 (accepted, PR
#114), RFC 0036 (accepted, PR #142) and RFC 0018 (language items). Accepting it
authorizes the chapter and its 16 package examples. Nothing has run.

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
    logic fn add_ok(a: ModelOf<Self>, b: ModelOf<Rhs>) -> Prop;
    logic fn add_value(a: ModelOf<Self>, b: ModelOf<Rhs>) -> ModelOf<Out>;
    fn add<A: Assurance = Proved>(self, rhs: Rhs) -> (r: Out)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(r === Self::add_value(self, rhs)));
    fn add_by(self, rhs: Rhs, h: @(Self::add_ok(self, rhs))) -> (r: Out)
        gives(@(r === Self::add_value(self, rhs)))
    { self.add<Proved>(rhs) # {bound: Proved::given(Self::add_ok(self, rhs), h)} }
}
```

The logic members are over the operands' models, as `ops.index` already
wrote. `add_by` exists because the entry `bound` is a disjunction with
`Proved::exempt()`. The lemma `Proved::given` (`ops.trait.given`) turns a
proof of the bound alone into that disjunction, and `add_by` does it once
for every caller. `add`'s `gives` states the result only, as
`ops.assurance` does for the integer methods. That an `Asserted` call
that returned had a true bound is not given (O10).

**Integer implementations** (`ops.trait.prim`):

```
impl Add for u32 {
    type Out = u32;
    logic fn add_ok(a: Nat, b: Nat) -> Prop { a + b < pow2(32) }
    logic fn add_value(a: Nat, b: Nat) -> Nat { a + b }
    fn add<A: Assurance = Proved>(self, rhs: u32) -> (r: u32)
        needs(&A::Token, bound: @(A::exempt() || Self::add_ok(self, rhs)))
        gives(@(r === Self::add_value(self, rhs)))
    { .. }                                   // calls `u32::add<A>` (`ops.assurance`)
    pub logic fn add_ok_eq(a: Nat, b: Nat) -> @(Self::add_ok(a, b) === (a + b < pow2(32))) { .. }
}
```

**Opaque bodies.** An implementation's logic bodies are opaque outside
it (`logic.unfold.lookup`, RFC 0008). A caller therefore states its
needs as `Meters::add_ok(a, b)`, or rewrites with an equation the
implementation exports. `std` exports `<op>_ok_eq` for every integer
implementation, so that generic code at `T = u32` can be met from
`a + b < pow2(32)` (O9).

**Indexing** (`ops.index.trait`) has the same shape. Its permission
parameter `P` from `ops.index` becomes an associated `type Needs`, the
pattern of `gen.trait.perm`. A parameter that occurs only in `needs` is
explicit (`fn.contract.determined`), so `v[i]` could never have chosen
it. `v[i]` is the place `*v.index<Proved>(i)`. `v.index<Asserted>(i)`
tests, and `v.index_by(i, h)` takes the proof. `at` is gone. A total
method such as `get(i) -> Option<&T>` is ordinary code of the type, as in
Rust: it owes nothing and never aborts. `Index` gains `index_value`, so
generic code knows what `v[i]` is. `IndexMut` states no frame.

**Compound assignment** (`ops.trait.compound`) is `x = x op e`, with no
`AddAssign`. It moves out of `x`, so `x` is a local or a place of a
`Copy` type (O5).

**Comparison** (`ops.trait.compare`) calls `eq`, `ne`, `lt`, `le`, `gt`
and `ge`, which owe nothing and borrow both operands. `ne` states its
result from `eq`'s. `lt` and the rest are provided from `partial_cmp`,
are not overridden, and state nothing more than `partial_cmp` does.
`gen.std` gives `PartialOrd` no named order on the model, so there is
nothing to state yet. That is a gap in `gen.std`, not in this RFC.

**Operands are not dereferenced.** `a < b` with `a: &T` compares `&T`s.
`ops.deref.dot` applies only left of a dot.

**Against Rust.** Rust's `Add::add` and `Index::index` cannot fail
except by panicking, and nothing states when they would. Here the bound
is a logic member, and the natural form proves it. The panic of Rust's
`v[i]` becomes the explicit `v.index<Asserted>(i)`, which needs `&Abort`.

## Rules

| Rule | Examples |
|---|---|
| `ops.trait` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json`, `litmus-packages/operator-traits/integer-operator-is-primitive.accept.json` |
| `ops.trait.shape` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/generic-operator.accept.json` |
| `ops.trait.forms` | `litmus-packages/operator-traits/user-operator.accept.json`, `litmus-packages/operator-traits/user-operator-no-fact.reject.json`, `litmus-packages/operator-traits/user-operator-asserted.accept.json`, `litmus-packages/operator-traits/user-operator-asserted-without-abort.reject.json`, `litmus-packages/operator-traits/user-operator-by-member.accept.json`, `litmus-packages/operator-traits/user-operator-by.reject.json` |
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
| Types and interfaces | Thirteen operator traits in `std::ops`, each a language item; `Index` gains `index_value` and an associated `Needs` in place of its parameter `P`; `PartialEq` gains `ne` and `PartialOrd` gains `lt`, `le`, `gt`, `ge` as provided members. Type checking types an operator on a non-integer operand as a call of the member, choosing the implementation by the left operand's type and `Rhs` |
| Contracts, logic and proofs | Each trait has two logic members, opaque outside their implementation (RFC 0008). An operator's bound is a hole like any call's `needs` entry. `Proved::given` and the integer `_ok_eq` lemmas are proved, not trusted |
| Ownership and permissions | Operands are taken by value, except that comparison borrows both and indexing borrows `v`, as in Rust. `Index::Needs` is found by type, as any permission. Compound assignment moves out of its place |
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
- **The decisions O1 to O10** of the issue list the other options for
  each choice.

## Prior art

Rust's `std::ops` gives the names and the `Rhs`/`Output` shape. Verus and
Prusti specify Rust's operators on integers but not through the traits.
Dafny has no operator overloading. The assurance parameter is RFC 0003's.

## Unresolved questions

The decisions O1 to O10 are in
[operator-traits](../../issues/operator-traits.md), each with a
recommendation. They block this RFC and std's `ops` module. The
operators' language items are rows of RFC 0018's table, added there.

Implementation, after acceptance: std declares the traits and the integer
implementations (std thread); type checking types operators on
non-integer operands as member calls (types); elaboration needs nothing
new beyond calls with contracts. Verification: the package examples
become compiler tests as the stages reach them.

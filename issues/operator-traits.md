# Operator traits

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0037; std's `ops` and `cmp` modules; operators on non-primitive types in type checking and elaboration
- **Rules:** `ops.trait`, `ops.trait.shape`, `ops.trait.logic`, `ops.trait.model`, `ops.trait.forms`, `ops.trait.prim`, `ops.trait.gives`, `ops.trait.assign`, `ops.index.trait`, `ops.trait.compare`, `ops.assurance` (revised)

## Scope

RFC 0003 makes every built-in operation proved and gives the integer types
methods that take an assurance. RFC 0036 gives the core's primitives a
proof slot, `by`. Nothing yet says what an operator means on any other
type. [RFC 0037](../design/rfcs/0037-operator-traits.md) binds each
operator to a trait member of `std` that follows the same pattern.

## Decision

| # | Question | Options | Decided |
|---|---|---|---|
| O1 | Which traits take an assurance | (a) every operator trait, including `&`, `\|`, `^`, `>>`, `!`, whose integer implementations owe `true`; comparisons take none; (b) only those whose integer operation can fail | (a) |
| O2 | What a trait says of the result | (a) the logic's own operator, through logic traits of `std::logical` named for the result (`Sum`, `Difference`, `Product`, `Quotient`, `Remainder`, `Negation`) that `Add` requires of its models, with `widen` for `Nat - Nat = Int`; (b) a logic member on each operator trait (`add_value`), meant by logic `a + b` on a runtime-typed operand; (c) a relation; (d) nothing | (a): `+` then works on every logical value, and laws can be stated once. The logic gains `&`, `\|`, `^`, `<<`, `>>` (traits `Intersection`, `Union`, `SymmetricDifference`, `ShiftLeft`, `ShiftRight`) and `!` (`Complement`); only `Not` keeps a `not_value` member, since the model of an unsigned integer is a `Nat`, which has no complement |
| O3 | How an explicit proof is given | (a) RFC 0003's `Assurance` gets `type Bound<p: Prop>` (`@p` at `Proved`, `@true` at `Asserted`), so `a.add(b) # {bound: h}`; (b) a `_by` member per trait over the old disjunction | (a), amending RFC 0003 |
| O4 | Operand types | (a) `Add<Rhs = Self>` with an associated output type, as Rust; (b) `Self` only | (a) |
| O5 | Compound assignment | (a) ten `OpAssign` traits, as Rust, taking `&mut self`; (b) `x = x op e`, no trait | (a): it is compatible, and serves a non-`Copy` value behind `&mut` |
| O6 | The associated type's name | (a) `Output`, as Rust; (b) `Out` | (a) |
| O7 | `Index`'s permission | (a) an associated `type Needs: ?Discard + Fungible` (`gen.trait.perm`); (b) `ops.index`'s parameter `P`, which is undetermined; (c) none | (a). `Needs` is for permissions, found by type; bounds use `A::bound(p)` |
| O8 | Comparison members | (a) programs write `eq` and `partial_cmp`; `ne`, `lt`, `le`, `gt`, `ge` are provided and not overridden; (b) overridable, which needs a model order in `gen.std` | (a) now |
| O9 | Implementation logic bodies are opaque outside the implementation (RFC 0008) | (a) each implementation exports equation lemmas, `std` does so for the integers (`add_ok_eq`, `add_value_eq`), and `unfold!` is used inside the implementation; (b) a new transparency rule | (a) |
| O10 | Whether a member gives its bound | (a) yes, at every assurance, and RFC 0003's integer methods too (`ops.trait.gives`); (b) the result only | (a): functions give the facts their body establishes |
| O11 | The names of the logic traits | (a) nouns for the result (`Sum`, `Difference`, ...); (b) `LogicAdd`, ... | (a) |

## Log

### 2026-12-09

The owner decided the principle: a primitive takes its proof with `by`
(RFC 0036); every other operator goes through a std trait whose natural
form is `Proved` and finds its proof in scope, with members of reasonable
names for the asserted form and for an explicit proof. For `Index`, the
member is `index` (as Rust), `at` goes, and a total `get` returning an
`Option` stays as an ordinary method.

### 2026-12-09, review

A fresh-session review found four blockers and eight should-fix
findings. All are fixed in RFC 0037:
- The examples relied on opening implementation logic bodies, which
  RFC 0008 forbids outside the implementation. Callers now state
  `T::add_ok`, the implementations unfold their own bodies, and std
  exports `_ok_eq` lemmas (O9).
- `add`'s `gives` claimed the bound at `Asserted`, which RFC 0003's
  methods do not give (O10).
- Logic members are now typed over `ModelOf`.
- `Index`'s `P` was undetermined, and is now an associated `Needs` (O7).
- Compound assignment is limited to places that may be moved out of
  (O5).
- Primitives are deferred to chapter 6 and `ops.by.ops`. `Neg` is signed
  only, and the infallible operations owe `true`.
- Operands are not dereferenced, and the comparison example now uses
  `Option<u32>`.
- `ne` has a contract; `lt` and the rest are not overridden (O8).
- `Index` gains `index_value`.
- The examples use `prove!`, and there is a rejected example without
  `&Abort`.

RFC 0036's `v.index(i) # (h)` should read `v.index_by(i, h)`; its author
was told. The fixes have not had a second review.

### 2026-12-09, owner's answers

The owner took O1, O4, O7 and O8, and chose `Output` (O6), the `OpAssign`
traits (O5), and that members give their bound (O10), as a principle
that functions give more proof information. For O3 the owner asked for
the explicit proof without a new member name, and took the `Bound<p>`
amendment of RFC 0003. For O2 the owner asked for logic `+` to mean the
trait's own member rather than a separate logic trait. Both RFC 0003
amendments are in chapter 38's revision table, and RFC 0003's five
assurance examples are rewritten to `Bound`. The owner asked for a better
name than `add_value` (O11). The revision has not had a second review.

### 2026-12-09, logic operators

The owner chose separate logic traits (O2 (a)) over a member on each
operator trait. A bound `T: Add` implies `Add`'s requirement on the
models. A package may implement traits for its own types' models,
structural ones included (`ops.trait.model`), and may implement `Model`
itself. The owner named the traits for the result (O11). Rust's
`std::iter::Sum` and `Product` use the same names; std's iterator traits
will need other names.

The owner then asked for the bit and shift operators in the logic too:
`Nat` implements all but `!`, `Int` all, and the bounded types `!` and
the others that stay within the width. `Not` keeps `not_value`, the
recommendation given to the owner, since `ModelOf<u16>` is `Nat`; the
alternative, bounded models for the integer types, reaches much
further.


### 2026-12-09, tentative acceptance

The owner accepted RFC 0037 tentatively at 09:19Z and asked for it to be
built, with the RFC to be revisited once the implementation shows how it
came through and how it reads. Its status stays `proposed` until then.
The first build probe found that an implementation member may not
restate its trait's generic default (P0116), so the chapter and the
examples now write `fn add<A: Assurance>` in implementations.

### 2026-12-09, decisions while building (for the owner's review)

The owner authorized agents overnight to take their own recommendation on
a reversible question and log it. These came from building std against
the chapter:
- **An implementation member does not restate the trait's default** for
  its assurance parameter (P0116 forbids it). Chapter and examples
  changed.
- **The integer types' assurance methods are the operator-trait
  members.** A type may not have an inherent method and a trait member of
  one name (P0219), so `u32::add<A>` (RFC 0003) and `<u32 as Add>::add`
  cannot both exist. The trait member's bound is `Self::add_ok(self, rhs)`,
  opaque outside the implementation, so a caller at `Proved` brings
  `u32::add_ok_eq(a, b)` into scope. `a + b` itself is the primitive with
  `by` and is unaffected. Alternative for the revisit: name RFC 0003's
  methods differently, or let an implementation's logic member be
  transparent at concrete calls.
- **Equation lemmas live in an inherent implementation.** A trait
  implementation may declare only the trait's members (P0112). An
  inherent implementation of the same type in the same module shares its
  context (`logic.unfold.context`), so it can open the bodies. For a
  model, `ops.trait.model` now also allows `impl ModelOf<T> { .. }`.
- **`Union`'s member is `unite`**, since `union` is a keyword.
- Trait-method calls on integers, like `a.add<Asserted>(b)`, need `Add` in
  scope. `std::ops` traits are not in the prelude (`mod.prelude`). Adding
  them is a separate change to chapter 16.
- **`type Bound<p: Prop>: Proof`** (2026-12-09 16:1xZ). The typer classes a contract entry as a proof only when it is written `@(..)`. Nothing made `A::Bound<{p}>` a proof type for an abstract `A`, so generic code and the core could not erase it. A new built-in class `Proof` in `std::class` fixes that (`types.class.proof`). Each implementation's value is checked to be a proof type, the same way as `gen.assoc.discard`, and an entry whose type is `Proof` is a proof entry. The alternative was an implicit rule that any associated type with a `Prop` parameter is a proof type, rejected because it is invisible and unchecked. Agent 2 recommended the class; I took that recommendation overnight under the standing OK, pending the owner's review.
- **Withdrawn: the `Proof` class. `bound` is a logic member** (owner, 2026-12-09 16:57Z). `type Bound<p: Prop>: Proof` and `types.class.proof` are withdrawn. `Assurance` has `logic fn bound(p: Prop) -> Prop` (`Proved`: `p`; `Asserted`: `true`). Members owe `bound: @(A::bound(p))`, which is a proof entry because of its syntax. `@p` remains the only way to write a proof type. `weaken<p, q>(b: @(Self::bound(p)), h: @(p ==> q)) -> @(Self::bound(q))` and `fail<p>(b: @(Self::bound(p)), h: @(!p))` take proofs. Decided while building, under the standing OK, pending review: `Proved` and `Asserted` are language items, and their `bound` is transparent. Then `a + b` at `Proved` owes exactly `@p`, with no lemma to unfold. Without this, every call site would need an `unfold!` or a `Proved::bound_eq` lemma in scope, since logic members are opaque outside their impl (RFC 0008). The 17 package examples are rewritten to `@(A::bound(..))`.

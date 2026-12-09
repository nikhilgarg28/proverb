# Operator traits

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0037; std's `ops` and `cmp` modules; operators on non-primitive types in type checking and elaboration
- **Rules:** `ops.trait`, `ops.trait.shape`, `ops.trait.forms`, `ops.trait.prim`, `ops.trait.compound`, `ops.index.trait`, `ops.trait.given`, `ops.trait.compare`

## Scope

RFC 0003 makes every built-in operation proved and gives the integer types
methods that take an assurance. RFC 0036 gives the core's primitives a
proof slot, `by`. Nothing yet says what an operator means on any other
type. [RFC 0037](../design/rfcs/0037-operator-traits.md) binds each
operator to a trait member of `std` that follows the same pattern.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| O1 | Which traits take an assurance | (a) every operator trait, including `&`, `\|`, `^`, `>>`, `!`, whose integer implementations owe `true`; comparisons take none; (b) only those whose integer operation can fail | (a): one rule for every operator, and a user type's `&` may well have a bound |
| O2 | What a trait says of the result | (a) a logic member giving the exact result, `add_value(a, b)`, and `gives(@(r === add_value(a, b)))`, `Index` included (`index_value`); (b) a relation, `add_rel(a, b, r)`; (c) nothing | (a): generic code can then prove things about sums, and `linear` sees an equation |
| O3 | How an explicit proof is given | (a) a provided member per trait, `a.add_by(b, h)`, `v.index_by(i, h)`, with `h` a proof of the bound alone; (b) only the call with named entries, `a.add(b) # {bound: Proved::given(Meters::add_ok(a, b), h)}` | (a): the entry is a disjunction with `Proved::exempt()`, so (b) makes every writer wrap the proof |
| O4 | Operand types | (a) `Add<Rhs = Self>` with an associated `Out`, as Rust; (b) `Self` only, `Out = Self` | (a): needed for `Instant - Instant = Duration` and for shifts by `u32` |
| O5 | Compound assignment | (a) `x op= e` is `x = x op e`, no trait of its own, so `x` is a local or a place of a `Copy` type; (b) `AddAssign` and the rest, which also serve a non-`Copy` value behind `&mut` | (a): fewer traits now; an in-place trait can come later for large values |
| O6 | The associated type's name | (a) `Out`, as `ops.index` already writes; (b) `Output`, as Rust | (a): one spelling in std |
| O7 | `Index`'s permission | (a) an associated `type Needs: ?Discard + Fungible` (`gen.trait.perm`); (b) `ops.index`'s parameter `P`, which occurs only in `needs` and is therefore explicit (`fn.contract.determined`), so `v[i]` would always use `P = ()`; (c) none | (a) |
| O8 | Comparison members | (a) `ne`, `lt`, `le`, `gt`, `ge` are provided members of `PartialEq` and `PartialOrd`, not overridden, which operators call; (b) overridable, which needs a model order for `PartialOrd` to state their contracts, and `gen.std` has none; (c) operators call `eq` and `partial_cmp` directly | (a) now; (b) once `gen.std` names `PartialOrd`'s order |
| O9 | Implementation logic bodies are opaque outside the implementation (RFC 0008), so a caller cannot see that `u32::add_ok(a, b)` is `a + b < pow2(32)` | (a) each implementation exports an equation lemma, and `std` does so for the integers (`add_ok_eq`); callers rewrite with it; (b) a new rule that an operator trait's logic members are transparent where the implementation is visible | (a): no new rule, and it is what RFC 0008 already asks of any opaque definition |
| O10 | Whether `add` gives its bound | (a) no: `gives` states the result only, as `ops.assurance` does for the integer methods; (b) yes, `gives(@(add_ok && r === ..))`, which needs `ops.assurance`'s methods (accepted text) to give their bound too | (a) now; (b) is a small change to RFC 0003's methods if generic code wants it |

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

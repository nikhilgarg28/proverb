# How trait values appear in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-10, accepting RFC 0022 (PR #169)
- **Blocks:** rebasing build PR #107's core onto the conformed core ([core-conformance](core-conformance.md)); does not block core conformance itself
- **Rules:** `gen.any.keys`, `core.any.type`, `core.any.construct`, `core.any.witness`, `core.any.open`, `core.any.close`, `core.any.exit`, `core.any.held`, `core.any.dyn`, `core.syntax.none`

## Question

RFC 0012 says the core has "an existential type with an introduction and a
statement that eliminates it by binding type variables for a block", and no
more. RFC 0022 proposes the forms. Four choices are the owner's.

### C1. The form of the elimination

- **(a) One block-scoped open of a place** (recommended):
  `open p as <S..> { s }`, closed by `pack p`. By value is moving `p@any` out;
  `&` and `&mut` are opening a place that is only readable or writable. The
  body never falls through, so the scope rule is the scoping of join points.
- **(b) #107's two forms:** `existOpen` on an operand, by value, and
  `existOpenAt` on a place with a mode and a payload hold. Works today but
  is two forms for one job and brings a mode and a special hold into a core
  without references.
- **(c) Open an operand only,** with borrowed destructures as library
  functions. Not expressible: such a function is generic over the trait value
  type's shape.

### C2. Equality of trait value types in the core

- **(a) Up to renaming of binders, bounds as sets** (recommended), as
  `gen.any.type` says of source types.
- **(b) Syntactic,** with elaboration choosing binder names (what #107
  does). Correctness then rests on an unchecked convention of elaboration,
  and serialized core input written another way is wrongly rejected.

On 2026-12-07 the owner left this to the agent's judgement, keeping (b) if
unsure (see the log). RFC 0022 departs from that deliberately and
recommends (a), so the choice is put back to the owner.

### C3. Logical trait values (`gen.any.held`)

- **(a) Through a place** (recommended): construct by a resource step; take
  apart by `put` into a place, `open`, `take` from `p@any`. No second
  elimination form.
- **(b) A second open on a permission variable,** `open k as <S>(k2) { s }`.
  Shorter erased code, a second form with its own rules.

### C4. Lifetime parameters as keys (`gen.any.keys`)

`gen.any.keys` counts `using` keys, not a generic function's lifetime
parameters, so `fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow`
can hide `Keep<k>`, and a caller can instantiate `k` with a `using` key:
the decided case `key-through-signature.reject` with the construction moved
behind a generic function. See
[trait-values-key-parameters](trait-values-key-parameters.md).

- **(a) Count lifetime parameters as keys** (recommended): the revision in
  `spec/25-proposed-core-trait-values.md`. A generic function can still hide
  a type mentioning `k` if the trait value type mentions `k`, for example by
  `Needs = Alive(k)`.
- **(b) Make lifetime parameters non-`Prebuilt` instead.** Rejects the same
  programs through `gen.any.prebuilt`, but conflates two rules the spike keeps
  apart.

## Log

### 2026-12-07, owner, project thread (C2)

Asked whether the core should compare trait value types up to renaming of
binders, the owner answered: "I don't know about this - defer to your
judgement? If unsure, better to keep it the way it is - can be changed
later."

### 2026-12-08, RFC 0022 (draft)

Opened with RFC 0022 after the core conformance task made chapter 13 the
target for the core. The owner ranked trait values fourth (after the audit
fixes, the rest of the handoff and std), so #107 is not rebased until the
core rework lands; this issue settles the shape it is rebased into. An
independent review of the draft found the gap behind C4.

### 2026-12-10, owner, project thread

On a decision card listing the three recommendations ("One open on a place
closed by pack; binders stored by position with bounds in checked canonical
order, so type equality is plain equality; logical trait values go through a
place"), the owner chose "Take all three recommendations". So C1 is (a); C2
is equality up to renaming, obtained by positions and one checked order of
bounds, with no separate comparison; C3 is (a). C4 was settled by RFC 0053
(accepted the same day) with a general rule on open names instead of either
option here. Build PR #107 was closed at the owner's decision; the build
starts fresh on the chapter 13 pipeline.

### 2026-12-10, owner, project thread (bound order)

A fresh review found that ordering bounds by printed form is not stable
under substitution (`S: Into<X> + Into<Y>` at `X = Y`). On a decision card
the owner chose "One bound per trait, order by trait": a binder names each
trait at most once and bounds sort by trait declaration, with a bundling
trait as the workaround for repeats ("Sounds good let's lock it in").

### 2026-12-10, owner, project thread (run time)

On a decision card the owner chose "Core carries types, erasure makes
tables": a core trait value holds its witnesses, `open` binds them in the
frame like type arguments, and tables appear only in erasure ("Let's do A").

### 2026-12-10, owner, project thread (borrow into the payload)

On a decision card the owner chose "Allow it, closed when the borrow ends":
an accessor may return a borrow into a trait value's payload whose type
mentions no opened name, and the open is closed when the caller releases it
("yep", after asking for the downside: one more kind of pending restoration
in the accessor rules and the Lean model).

### 2026-12-10, owner, project thread (logical trait values in the kernel)

On a decision card the owner chose "Always held, opaque to the kernel": a
logical trait value is always a linear variable of `L` going through
put/open/take, even when it holds no permission, and the kernel sees only an
opaque type ("sure").

### 2026-12-10, owner, project thread (acceptance)

The owner accepted RFC 0022 ("yep to both macro and dyn question", answering
whether to accept it). Its rules are chapter 25; its revisions to chapters
13 and 23 are applied. This issue is closed.

### 2026-12-10, owner, project thread (the open statement writes its type)

Found in the Lean build (PR 172): the model's `open` carries the type of the
place it opens, so the opened names and their bounds are in scope before the
body is checked, with no second pass. Asked whether this is core only and
what it costs (one interned type per `open`, one equality check, one more
field for the Lean and Rust checkers to agree on), the owner agreed to keep
it and to amend chapter 25's syntax ("sounds good"). `core.any.open` and the
core's syntax now write `open p: U as <S.., a..> { s }`. RFC 0022's text is
left as accepted; this entry and the changelog record the change.

### 2026-12-10, owner, project thread (kernel constant and logical snapshots)

Two decision cards from the Lean build (PR 172). The kernel's opaque type of
a run-time trait value type is an opaque definition whose body is never
unfolded, not a trusted constant ("Opaque definition, no new trust"). The
snapshot of a logical trait value has the unit type, as every permission's
does, and not the opaque type ("Unit, like every permission");
`core.any.held` and `core.any.kernel` are amended to say so.

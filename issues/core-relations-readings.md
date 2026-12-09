# Readings the chapter 13 relations had to take

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing yet; each reading is the least committal one, and the executable checker of `core-conformance` step 2 will follow whatever is decided
- **Rules:** `core.check.closure`, `core.syntax.places`, `core.check.case`, `core.check.join`, `core.check.step`, `core.check.call`, `core.syntax.statements`, `core.check.accessor.pass`, `core.check.accessor-def`, `core.check.return`, `core.check.end`, `core.check.pack`, `core.check.put`, `core.syntax.steps`, `logic.fn.step.calls`, `core.check.trait`, `core.check.hold.exit`

## Question

Writing "Checking statements" of chapter 13 as Lean relations
(`lean/Proverb/CoreSpec`, [core-conformance](core-conformance.md) step 1)
met ten places where the text allows more than one rule, and five more
when the checker was run over the proof kernel. The relation takes
one reading of each, listed in `lean/LOG.md`. Each needs the owner's answer
before the reading is relied on.

1. **Closures and the tuple of places.** `core.check.closure` gives a
   closure no type and does not say how the places it mentions are checked
   at the call it is passed to. `(p, ..)` is in `core.syntax.places` with no
   rule that uses it. The relation has neither form.
   [undesigned-areas](undesigned-areas.md) already lists closures in the
   core. Options: leave both out of the core until designed; or specify
   them.

2. **`case M p` with `M = val`.** The grammar allows it and
   `core.check.case` does not say what the place holds after an arm moves
   part of the payload out. The relation gives `case` on a place for `&` and
   `&mut` only; by value there is `case o`. Options: remove `val` from
   `case M p`; or say that a by-value arm leaves the place moved-out.

3. **A by-value arm that binds nothing.** "The scrutinee operand is moved
   only in arms that bind a payload field by value." Read literally, in
   `case move p of { None => s | Some(x) => s' }` the place `p` is still
   whole in the `None` arm. The relation does exactly that. Options: keep
   it; or move the operand in every arm of a `case move p`.

4. **Which locals merge as unavailable.** `core.check.join` lets an owned,
   unborrowed plain local differ across jumps and merge as unavailable, and
   the join's syntax does not list such locals. The relation chooses the set
   at the join point: those locals are moved-out in the join's body, and a
   jump may arrive with one in any state. Options: keep the set implicit; or
   write it in the `join` and `loop` forms so a checker reads it.

5. **A lent permission across a join.** A permission the `needs` block
   lends by `&mut` gets a fresh snapshot at each call that borrows it. If
   two branches leave different snapshots, the join has nothing that names
   the merged one. The relation requires the same snapshot at every jump.
   Options: keep that (elaboration must not borrow it mutably in one branch
   only); or let a join list permission variables as it lists places.

6. **The type a `&mut` permission comes back at.** `core.check.step` says a
   variable passed by `&mut` is "replaced by a fresh variable of the type
   the step gives back"; `core.check.call` says it "is given a fresh
   snapshot afterwards". The relation lets a step's signature name another
   type and keeps the type across a call. Options: keep; or make both the
   same.

7. **`[o; n]` of a value that is not `Copy`.** `core.syntax.statements`
   has the form and no rule limits it. The relation requires `Copy` unless
   `n` is 1, because `n > 1` would duplicate the value and `n = 0` would
   lose it. Options: keep; or require `Copy` always.

8. **Where an accessor's `gives` proofs are checked.**
   `core.check.accessor.pass` says the `gives` and the restoration "are
   checked symbolically with those final contents". The relation gives each
   `&mut` component a fresh variable, releases the holds that pass to the
   caller as the caller will, and checks every proof of `return places` in
   that state. Options: keep; or check the entries that do not mention
   `final` in the state at the `return`.

9. **"Storage reached through a permission held by `&` or `&mut`."**
   `core.check.accessor-def` lists it as a root. The relation reads it as:
   a place yielded by an accessor call whose permission arguments are
   borrowed from the `needs` block. A permission the body owns is not a
   root. Options: keep; or name the trusted accessors this is for.

10. **Open locals at `return`.** `core.check.return` asks each local to be
    "moved-out or plain"; `core.check.end` also accepts an open place whose
    obligation was consumed and whose fields are plain or moved-out. The
    relation accepts the same at `return`. Options: keep; or require `end`'s
    stricter form of words in both.

11. **The body of a permission step.** `core.syntax.steps` says a logic fn
    whose signature mentions a permission is a step, and `core.check.step`
    checks a call of it from its signature. No rule says how its body is
    checked, how a body with no runtime result returns (`return (o; t..)`
    has an operand), or which rule rejects a step that calls itself
    (`logic.fn.step.calls` allows calls between steps; chapter 5 limits
    recursion for logic fns). Options: a step's body is checked as a
    function with no runtime parameters and the result `()`, by the same
    rules, and a step may call only steps declared before it
    (recommended); or state a separate judgement for step bodies.

12. **Equal permission types.** `core.check.call` and `core.check.step`
    ask that a permission's type "equal the declared type given the proofs
    in scope". The model's kernel instance takes this as: same name, and
    indices the kernel converts pairwise; an equality that needs a proof
    is a `cast`. Options: keep (recommended); or also rewrite with the
    equalities in `L`.

13. **A type parameter in a logical term.** `core.check.trait` says an
    abstract receiver uses its declared bound and a concrete one its
    implementation, and that logical members share this selection; the
    chapter does not say what a type parameter is inside a term of `L`.
    The model's kernel instance takes it as: a type parameter `a` in scope
    is a variable `a : Type`, the snapshot type of its values, and each
    bound `a: I` is a variable of the type of `I`'s logical members and
    laws at `a`; a type argument replaces the first by its snapshot type
    and the second by what its implementation gives, or by its own
    variable when it is a parameter in scope. This is how the deed rules
    already take a charter (carrier and witness). Options: keep
    (recommended); or state trait members as declared constants applied
    to a type, with no dictionary term.

14. **A written type whose arguments miss their bounds.** No rule of
    "Checking statements" checks a type as written (`var x: S<bool>` where
    `S<R: Charter>`). The model's kernel instance gives such a type no
    fields and no snapshot type, so the first statement that opens it or
    describes it is rejected, with a cause that names that statement and
    not the bound. Options: add a rule that every type written in a
    function meets the bounds of the declarations it names, checked where
    it is written (recommended); or keep the late rejection.

15. **A hold released on every path to a join.** `core.check.hold.exit`
    says the holds in force "must agree across the jumps to one join
    point", and `core.check.join` checks the join's body with every
    unlisted place "as at the `join` statement". The relation asks the
    holds at each jump to be those at the `join` statement, so a hold made
    before a `case` cannot be released in both arms that go on to one
    join. The model accepts that program (its litmus case "both
    continuing arms may end the same inherited deed field loan"); the
    surface language cannot write it, because an alias lasts to the end
    of its block (`values.alias.extent`). Options: keep (recommended, and
    drop that litmus case when the model's old forms go); or let the
    jumps agree on fewer holds than the `join` statement has, and check
    the join's body with those.

Two smaller points need wording, not a choice: `core.check.case` writes
`G[p@Vi -> ti.payload]` though `G` maps locals, and `core.check.put` and
`core.check.pack` use type equality "given proofs" without naming the
kernel judgement.

## Log

### 2026-12-08, core conformance step 1b

Raised while stating the rules for fields, elements, `pack` and `unpack`,
accessors, function pointers, statics and generics as relations. The
relation takes the reading named in each item.

### 2026-12-08, core-conformance stage A

Readings 11 and 12 added while converting the model's deed litmus programs
to chapter 13 form (`lean/Proverb/CoreSpec/DeedLitmus.lean`).

### 2026-12-08, core-conformance stage A, type parameters

Readings 13 and 14 added with type parameters, traits and implementations
in the kernel instance (`lean/Proverb/CoreSpec/Kernel.lean`). Reading 15
added while converting the model's shared record loans.

### 2026-12-09, decided

The owner took every recommendation. Reading 1: closures and the tuple of
places stay out of the core until designed. Reading 2: `val` is removed
from `case M p`. Readings 3, 4 (the set is inferred at the join point), 5,
7, 8, 9, 10, 12 and 13: the relation's reading stands. Reading 6: a
permission passed by `&mut` comes back at the type the signature names,
or at its own type where none is named (RFC 0023, E6). Reading 11 is
superseded: RFC 0023 removes `step`, and an erased function's body is
checked as any function's, with no cycle among erased calls. Reading 14:
a rule is added that every type written in a function meets the bounds
of the declarations it names, checked where it is written. Reading 15:
the holds at each jump equal those at the `join` statement; the model's
litmus case for a hold released in both arms goes with the old forms.
The text changes to chapter 13 these imply (readings 2, 6 and 14, and the
two wording points) go in a spec PR of their own, under the RFC that
authorizes them.

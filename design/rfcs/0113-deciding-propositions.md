# RFC 0113: Deciding propositions, as in Lean

- **Status:** proposed
- **Issue:** issues/deciding-propositions.md
- **Supersedes:** none
- **Depends on:** RFC 0079 decision 1 (`decide!`, accepted), RFC 0084
  (`ExactEquiv` and `logic.match.rest`, accepted, not built), RFC 0063
  (`open logic fn`, accepted, not on main), RFC 0104 (what `_` reads,
  proposed)

## Summary

`decide!(P)` turns a proposition into the `bool` that is `true` exactly when
`P` holds. Today it takes only comparisons of numbers and `bool`s. RFC 0079
left the rest for later. On 2026-12-23 the owner decided to follow what Lean
does. This RFC gives Proverb the same three parts:

1. **A decider.** A decider of `P(xs)` is a logic fn `d(xs) -> bool` with a
   proof of `d(xs) === true <==> P(xs)`. Lean's `Decidable P` is the same
   pair. `decide!(P)` finds the decider of `P`, and a proposition without one
   is still rejected (P0325).
2. **Where deciders come from.** Numbers, `bool`s and connectives have them,
   as today. A type gets one for `===` by deriving `DecidableEq`. A logic fn
   that returns `Prop` gets one from the attribute `#[decidable]`. A range
   check over `Nat` has one when its body has.
3. **An explicit way without a decider.** `classical!(P)` is the `bool` that
   is `true` exactly when `P` holds, for any `P`. It rests on one assumption and
   never computes. A decider always does.

Accepting this RFC authorizes the rules of
[chapter 113](../../spec/113-proposed-deciding-propositions.md), the
amendments at its end, and one new assumption in
[the trust model](../TRUST.md), `assumed.classical`. Nothing here is built.
"What has been run", at the end, says which parts were tried by hand.

## Motivation

### A definition cannot ask whether two values are the same

```proverb
#[derive(Logical, Copy)]
enum Color { Red, Green, Blue }

logic fn cost(c: Color) -> Nat {
    if decide!(c === Color::Red) { 1 } else { 2 }     // P0325 today
}
```

The same happens for a struct, a tuple, `()`, a `List`, the model of an
`Option`, a generic `T`, `matches!`, a `match` that returns a `Prop`, and any
logic fn that returns `Prop`.

Authors write the decider by hand. The Heap branch (pull request 463) has 172
lines for the equality of `TypeId` and about 130 for the equality of `Loc`:
a `bool` fn, a proof that it accepts equal values, a proof that what it
accepts is equal, and the two negations. All of it says "these are the same
or they are not".

### A proof cannot split on a generic equality

```proverb
logic fn set_get<K, V>(m: Map<K, V>, k: K, j: K, v: V)
    -> @(get(set(m, k, v), j) === (if classical!(j === k) { Some(v) } else { get(m, j) }))
```

`K` has no decider, and the lemma is true of every `K`. Lean's `by_cases`
splits on `j = k` here, and a definition asks for the same with
`open Classical`. Proverb has no form for either.

## Design

### Equality of a type

```proverb
#[attr(Lang { item: "logic.decidable_eq" })]
pub trait DecidableEq: Logical {
    logic fn same(a: Self, b: Self) -> bool;
    logic fn decides(a: Self, b: Self) -> @(Self::same(a, b) === true <==> a === b);
}
```

The trait does what Lean's `DecidableEq` does, so it has Lean's name. A type
derives it:

```proverb
#[derive(Logical, Copy, DecidableEq)]
enum Shape { Circle(Nat), Rect(Nat, Nat) }

#[derive(Model(derive(PartialEquiv, Equiv, DecidableEq)))]     // on the model of a run-time type
struct Point { x: u32, y: u32 }

logic fn count<T: Copy + DecidableEq>(l: List<T>, x: T) -> Nat {
    match l {
        Nil => 0,
        Cons(y, rest) => if decide!(x === y) { 1 + count(rest, x) } else { count(rest, x) },
    }
}
```

For `Shape` the derive writes what an author would:

```proverb
impl DecidableEq for Shape {
    logic fn same(a: Shape, b: Shape) -> bool {
        match a {
            Shape::Circle(x) => match b { Shape::Circle(y) => decide!(x === y), _ => false },
            Shape::Rect(w, h) => match b { Shape::Rect(v, k) => decide!(w === v && h === k), _ => false },
        }
    }
    logic fn decides(a: Shape, b: Shape) -> @(Shape::same(a, b) === true <==> a === b) { .. }
}
```

The proof's catch-all arms need `logic.match.rest` of RFC 0084. Written this way,
`same` has `n` short arms in source and `n * n` in Core, where every `match` has an
arm for each variant. By hand on today's compiler, `same` of an enum with 100
variants added 0.05 s to a check, and with 400 variants 0.72 s (one run each, a debug
build, without the proof). So for an enum with no fields the derive compares a number
per variant instead, as Lean does, which is linear. The rule fixes what `same` is
and not how it is written, so the build may do the same for variants with fields.

The derive is a macro, as every derive is, and its output is checked like code an
author wrote.

**A type is asked for it.** As in Lean, a type that does not derive it has no
decider. Deriving it for every logical type would check a fn and a proof for
types nobody compares, and a type with a `Prop` or a function inside has none
to derive.

**`==`.** On a type that is `ExactEquiv` (RFC 0084) `a == b` and `a === b`
hold together, so `decide!(a == b)` uses `DecidableEq` there. On another type
`==` has no decider. Its relation is a member of an implementation, whose signature
the trait fixes, so it cannot carry the attribute of the next section.

**One decider in generic code and at `Nat`.** `decide!(x === y)` is `T::same(x, y)`
for a generic `T`, and the prelude's `Nat.beq` at `Nat`. If `Nat::same` were a closed
fn, a lemma about the generic form would not apply at `Nat`, which a trial with
hand-written traits showed. So `same` evaluates to the prelude's decider at `Nat`,
`Int` and `bool`.

**Known values.** `decide!(Color::Red === Color::Green)` evaluates to `false`. Search
otherwise sees no body that is not opened (RFC 0063), and derived relations are the
standing exception; a derived `same` joins them for values built from
constructors.

### A logic fn that returns `Prop`

```proverb
#[decidable]
logic fn even(n: Nat) -> Prop { n % 2 === 0 }

logic fn half(n: Nat) -> Nat { if decide!(even(n)) { n / 2 } else { 0 } }
```

`#[decidable]` builds the decider from the body, as Lean's
`deriving Decidable` does on a definition. The body must be a proposition
that has a decider. A fn that calls itself is decided by a decider that calls
itself, on the same smaller arguments:

```proverb
#[decidable]
logic fn sorted(l: List<Nat>) -> Prop {
    match l {
        Nil => true,
        Cons(x, rest) => all_from(rest, x) && sorted(rest),
    }
}
```

The author may give another method. `#[decidable(p)]` names the proof, and
the proof's statement says which `bool` fn decides:

```proverb
#[decidable(is_prime_ok)]
logic fn prime(n: Nat) -> Prop { n > 1 && (forall |a: Nat, b: Nat| a * b === n ==> a === 1 || b === 1) }

logic fn is_prime(n: Nat) -> bool { .. }          // trial division
logic fn is_prime_ok(n: Nat) -> @(is_prime(n) === true <==> prime(n)) { .. }
```

The proof may ask for more than the fn does. `contains<T>(l: List<T>, x: T)`
is a proposition for every `T`, and its decider needs `T: DecidableEq`.

**Finding it costs one lookup.** The decider belongs to the fn, so the
compiler reads it from the fn's declaration. No search over implementations
runs, a fn has at most one decider, and nobody can add another in a different
crate.

**The body stays closed.** `decide!(even(n))` in another module gives a
`bool` and the fact `even(n)` or `!even(n)`. It does not open `even`. Where
`even(n)` is opened, `decide!(even(n))` is `decide!` of its body.

**A decider is not defined by itself.** `decide!(even(n))` inside `is_even` is a
recursive call, though nothing in the source looks like one. The rules of
recursion apply to it, and so they do to `decide!(a === b)` inside `same`
(`logic.decide.itself`).

### Range checks

```proverb
logic fn all_small(l: List<Nat>) -> bool {
    decide!(forall |i: Nat| i < len(l) ==> l[i] < 10)
}
```

A `forall` over a `Nat` has a decider when a part of its premise bounds the
variable, `i < e` or `i <= e` with `e` free of `i`, and the rest of it has a
decider for each such `i`. These are Lean's `decidableBallLT` and
`decidableBallLE`; Lean takes only a premise that is the bound alone, and here it may
have other parts, as in `a <= i < e`. The decider tries every `i`, so `by compute` on a large
bound runs into the evaluator's limit. Any other `forall` has no decider.
`exists` joins with the same two bounds once RFC 0070 lands.

### Past Lean: `match` and `matches!`

Lean finds no decider for a `match` that returns a proposition. Its user
writes one, or a `bool` fn. Here the decider follows from the arms:

```proverb
logic fn first_is_small(l: List<Nat>) -> bool {
    decide!(match l { Nil => false, Cons(x, _) => x < 3 })
}
logic fn is_red(c: Color) -> bool { decide!(matches!(c, Color::Red)) }     // no derive needed
```

The author loses nothing by it, and without it `#[decidable]` could not take
the most common shape of a recursive predicate.

### Without a decider: `classical!`

```proverb
logic fn split<T: Logical + Copy>(a: T, b: T) -> @(a === b || !(a === b)) {
    if classical!(a === b) { _ } else { _ }
}
```

`classical!(P)` takes any proposition. Its `then` branch knows `P` and its
`else` branch knows `!P`, as for `decide!`. The difference is that nothing
computes it: no proof can show that `classical!(1 === 1)` is `true` by
evaluation, only from a proof of `1 === 1`. A strategy (RFC 0101) that has to
know its value stops with an error.

It stands for two forms of Lean: `open Classical`, in a definition, and the
tactic `by_cases`, in a proof. Lean's `by_cases` splits on any proposition
without saying that it uses an axiom. Here the word is always written, so a
reader sees which values do not compute.

A decider may not use it, not even through another fn. So `decide!` always
computes, and a written `classical!` is the only place where a value does not. A
proof that calls a lemma may still rest on it unseen, as in Lean, where
`#print axioms` tells. Whether a logic fn uses it is part of its signature, so the
compiler can tell too.

It rests on one constant and one law in the kernel's prelude:

```proverb
logic fn classical(p: Prop) -> bool;                                  // no body
logic fn classical_law(p: Prop) -> @(classical(p) === true <==> p);   // assumed
```

The trust model gains a row: `assumed.classical`, "`classical(p)` is `true`
exactly when `p` holds, for every `p`". It is excluded middle in the form of a function, so that a definition can use it and
not only a proof.

It adds nothing to what chapter 5 already admits. `logic.choice` picks a value from a
proof that one exists, and with a rewrite along `<==>` it gives `p || !p`, by
Diaconescu's argument, and then such a `bool` for every `p`. Lean checked that proof
with `choose`, `choose_spec` and the rewrite as its only hypotheses. `choose` needs
`exists` (RFC 0070) and is not built. Once it is, `classical` can be defined from it
and the assumption goes away. No program changes then.

### Facts and names

In the branches of `if decide!(P)`, `P` or its negation is known, as RFC 0104
states for the deciders of numbers. A decider of any kind is read in the same
way, through its proof. The compiler gives each marked fn a decider of its own, so
a fact about `decide!(even(n))` leads to `even` and to nothing else. A bare
`is_even(n) === true` does not: the link is written on `even`, perhaps in another
crate, and a hole that followed it would depend on code that this one never names.
Calling `is_even_ok(n)` gives `even(n)`. `if h: decide!(P)` names the proof of `P` in the
`then` branch and of `!P` in the `else` branch, as Lean's `if h : p` does.

In `decide!(P && Q)` the right side may use the left one, as in a proposition:
`decide!(i < len(l) && l[i] === 0)` is accepted. The same holds for `==>`, and for
`||` with the left side false. In Core such a proposition is already `P && (P ==> Q)`, with `Q` using the proof of
`P`, and a plain one is `P && Q`. The decider follows that form, so a plain `&&` keeps
`Bool.and`. `_` reads both as `P && Q`.

### What it costs

- `decide!` reads a table: the head of the proposition, then the type's
  evidence (cached per type) or the fn's attribute. It searches nothing.
- Types and fns that do not ask for a decider cost nothing.
- A derived decider costs one fn and one proof, checked once where the type is
  declared. Std's are checked when std is.
- `_` gets no new step and no new case split. One table of deciders replaces the
  fixed list that it reads today, for facts, goals and the parts of connectives.
  The number deciders keep the extra facts that `linear` relies on.

The build measures the elaboration benchmark before and after, a crate of 1,000
enums with and without the derive, and one enum of 400 variants, with and without
fields. If the last is not close to linear, the derive changes before it lands.

## Rules

| Rule | Examples |
|---|---|
| `logic.decide.decider` | `litmus/logic-decide/enum-equality.accept.prvb`, `litmus/logic-decide/enum-without-the-derive.reject.prvb` |
| `logic.decide.itself` | `litmus/logic-decide/decidable-fn.accept.prvb`, `litmus/logic-decide/decider-of-itself.reject.prvb` |
| `logic.decide.computes` | `litmus/logic-decide/classical-in-the-proof.accept.prvb`, `litmus/logic-decide/classical-in-a-decider.reject.prvb` |
| `logic.decide.forms` | `litmus/logic-decide/match-of-propositions.accept.prvb`, `litmus/logic-decide/right-side-uses-left.accept.prvb`, `litmus/logic-decide/proposition-parameter.reject.prvb` |
| `logic.decide.known` | `litmus/logic-decide/known-values.accept.prvb`, `litmus/logic-decide/handwritten-is-closed.reject.prvb` |
| `logic.decide.range` | `litmus/logic-decide/bounded-forall.accept.prvb`, `litmus/logic-decide/unbounded-forall.reject.prvb`, `litmus/logic-decide/bound-needs-another-part.reject.prvb` |
| `logic.decide.fn` | `litmus/logic-decide/decidable-fn.accept.prvb`, `litmus/logic-decide/undecidable-body.reject.prvb`, `litmus/logic-decide/unmarked-fn.reject.prvb` |
| `logic.decide.fn.proof` | `litmus/logic-decide/decidable-by-a-proof.accept.prvb`, `litmus/logic-decide/proof-of-something-else.reject.prvb` |
| `logic.decide.facts` | `litmus/logic-decide/named-condition.accept.prvb`, `litmus/logic-decide/else-knows-the-negation.reject.prvb`, `litmus/logic-decide/bare-decider-is-not-read.reject.prvb` |
| `gen.std.decidable-eq` | `litmus/logic-decide/generic-equality.accept.prvb`, `litmus/logic-decide/generic-lemma-at-nat.accept.prvb`, `litmus/logic-decide/generic-without-the-bound.reject.prvb`, `litmus/logic-decide/wrong-decider.reject.prvb` |
| `gen.derive.decidable-eq` | `litmus/logic-decide/derived-with-fields.accept.prvb`, `litmus/logic-decide/derived-on-a-model.accept.prvb`, `litmus/logic-decide/derived-over-a-field-without-it.reject.prvb` |
| `logic.classical` | `litmus/logic-decide/classical-split.accept.prvb`, `litmus/logic-decide/classical-does-not-compute.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One trait, `DecidableEq`, and one attribute, `#[decidable]`. A decider is part of what a fn declares, so other crates may rely on it. Removing it breaks them. |
| Contracts, logic and proofs | `decide!` takes more propositions; every one it takes today keeps its decider. `classical!` is new. A run-time `if a == b` is unchanged: it calls `PartialEq::eq`, whose contract ties its result to `==`. |
| `ExactEquiv` (RFC 0084) | Separate traits. `ExactEquiv` says that `==` is `===`; `DecidableEq` says that `===` can be computed. A type may have either. |
| `_` (RFC 0104) | Reads `decide!(P) === true` and `classical!(P) === true` as `P`, for any decider. It never adds a split. |
| Strategies (RFC 0101) | A strategy may run a decider wherever it may run the fn that declares it (`logic.strategy.crate`), and never `classical!`. |
| `open` and `unfold!` (RFC 0063, 0046) | `same` is not `open`, so recursive types can have it. Evaluation knows a derived one at known values only (`logic.decide.known`). `decide!(f(args))` opens where `f(args)` does. |
| Declared propositions (RFC 0070) | They have no decider. A logic fn that states one can be marked `#[decidable(p)]`. |
| Ownership and permissions | None. `decide!` stays logical, and P0213 still refuses it in run-time code and in the body of an erased fn. |
| Erasure and runtime behavior | None: all of it is erased. |
| Modules, compilation and caching | Using a decider depends on the signature of its fn and its proof, not on their bodies (RFC 0056). |
| C interoperability | None. |
| Diagnostics | P0325 names the part of the proposition with no decider, and says which of the derive, the bound, the attribute or `classical!` would help. |
| Trust model and Lean model | `assumed.classical` is new. Both kernels gain one constant and one law as primitives. In the Lean model they are a definition and a theorem, proved with Lean's `Classical.propDecidable`, so the model shows that they add nothing to Lean's own axioms. The list of what an exported lemma may use does not change. Everything else is ordinary checked code. |

## Alternatives

- **Keep today's `decide!`.** Authors go on writing deciders and their proofs
  by hand, and proofs about a generic type cannot split at all.
- **`decide!` of every proposition, by the axiom.** One rule, no trait and no
  attribute. A trial took about 60 lines of Rust. Definitions then stop
  computing: nothing shows by evaluation that `cost(Color::Red)` is `1`, and a
  strategy could not run them. The owner chose to follow Lean instead.
- **Every logical type gets `DecidableEq` without asking.** Less to write, but
  every type pays for a fn and a proof, and adding a function to a type would
  silently take its decider away.
- **An `impl` for a fn**, `impl Decidable for even { .. }`, the closest to
  Lean's `instance`. Traits are for types, so implementations, coherence and
  the solver would all have to learn about fns. It adds nothing that the
  attribute lacks. The owner chose the attribute (D1).
- **`decide!` that uses the axiom in proofs only**, like `by_cases`. One word
  fewer, but the same expression is then accepted in one fn and rejected in
  another, and definitions such as `set` of a map with any key stay out of reach.
  The owner chose the separate word (D2). `decide!` can still be loosened this way
  later, and could not be tightened.
- **Read a bare `is_even(n) === true` as `even(n)`.** A hole would then depend on an
  attribute in code that it never names.
- **A trait on propositions**, `Decidable(P)`, with bounds such as
  `Decidable(p(x))`. Lean has it, since its classes take terms. A fn that wants
  a decidable predicate can take a `bool` fn.

## Prior art

Read in the sources of [Lean 4.36](https://github.com/leanprover/lean4/tree/v4.36.0/src/Init)
and tried on small programs:

- `Decidable p` (`Init/Prelude.lean`) holds `decide : Bool` and a proof that it
  reflects `p`. `if` and `decide` need an instance.
- There are instances for the connectives, numbers, `Option`, products and
  lists, and for `∀ k, k < n → ..` and `∀ k, k ≤ n → ..`.
- `deriving DecidableEq` works on a type, and `deriving Decidable` on a
  definition whose body is decidable. The second failed on a recursive
  definition and the first on a type that nests itself in a list.
- A `match` that returns a proposition has no instance. Neither has a generic
  `a = b` without `[DecidableEq α]`.
- `Classical.propDecidable` gives an instance for every proposition after
  `open Classical`. Code that uses it must be marked `noncomputable`. The tactic
  `by_cases` opens it by itself (`Init/ByCases.lean`).

## Unresolved questions

Acceptance (D3) is on
[deciding-propositions](../../issues/deciding-propositions.md) and blocks the
build. The owner chose the attribute for a fn's decider (D1) and `classical!` (D2)
on 2026-12-23.

Left out, and blocking nothing:

- a decider for a snapshot type, `Snap<T>`, beyond those of numbers;
- a struct with a field that is not a proof and whose type mentions an earlier
  field (RFC 0081). The derive refuses it;
- `==` of a type that is not `ExactEquiv`, and `<=` of a type that is not a number;
- a type that nests itself in another, such as `Node(List<Tree>)`, which Lean's
  derive refuses too. Its author writes the implementation;
- `decide!` in the body of an erased fn.

Implementation, after acceptance: the constant and its law in the Lean kernel
model, then in the Rust kernel; the reference model of the typer, then the
typer; the lookup and the built deciders in elaboration; the derive; std's
implementations. The examples run in each step.

One risk to settle in the build: search tries both values of a decided `bool`
that a fact mentions, and leaves out connectives because of what that costs. A
decider whose proposition is itself searched for needs the same care.

### What has been run

On `main` at 8c2cd951, with ordinary logic fns in place of the new forms:

- `same` for a three-variant enum, and the proof that it decides `===`, are
  accepted. So are `is_even`, and the proof of
  `is_even(n) === true <==> even(n)`.
- The trait `DecidableEq` is accepted, and so are `count` above with
  `T::same(x, y)` in place of `decide!`, and a proof that splits on it. An
  implementation whose law names `same` in its result type is not (P0300).
- The proof for a variant with two fields is not found by `_`, because a
  `decide!` of a `&&` does not give its parts as facts. RFC 0104 adds that.
- `decide!(i < len(l) && l[i] === 0)` is refused (P0312), though the same text is
  a proposition.

In Lean 4.36, the law of `classical` follows from Lean's axioms, and excluded
middle follows from the law with no axiom.

The examples of this RFC describe proposed behavior, and today's compiler has
none of the new forms. A few of the rejections already happen, since `decide!`
takes even less today.

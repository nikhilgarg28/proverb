# 5. The logical layer

Logical code describes and proves things about runtime code. It is checked
and then erased.

## Foundations

r[logic.theory]
The logic is Lean's type theory. A small kernel checks every proof term.
Procedures and holes produce terms; the kernel trusts none of them.

r[logic.classify]
Types classify values as runtime or logical. There is no `ghost` keyword: a
value is logical because its type is. Logical values have no run-time
representation.

## Logical code

r[logic.fn]
A `logic fn` is total. It computes only with logical values and calls no
runtime function. A runtime value enters logical code as its capture.

r[logic.fn.kinds]
A logic fn is one of two kinds, decided by its signature.

- A logic fn with no permission in its parameters, results, `needs` or
  `gives` is *pure*. A call of it is a term of the logic: it may appear in
  propositions and types, and two calls with equal arguments are equal.
- A logic fn with a permission anywhere in its signature is a *resource
  step*. A call of it is not a term. It is an erased action that takes
  permissions from the caller and gives permissions back, and it may
  produce fresh logical values. It cannot appear in a proposition or a
  type. Two calls with equal arguments are two actions.

r[logic.fn.step.results]
A logical value returned by a resource step is bound to a new name where
the call stands. The name is not equal to the call, and nothing is known of
it except what the step's `gives` block says.

r[logic.fn.step.calls]
A resource step may call pure logic fns and other resource steps. A pure
logic fn may not call a resource step.

r[logic.fn.lemma]
There is no separate notion of lemma or law. A lemma is a logic fn whose
result is a proof.

```
logic fn lt_trans(a: Int, b: Int, c: Int, ab: @(a < b), bc: @(b < c)) -> @(a < c) { _ }
```

r[logic.fn.total]
Every recursive call of a logic fn is on a structurally smaller part of a
parameter, exposed by a `match`, or it decreases a measure declared with
`#[decreases(e)]`, where `e` is a `Nat` or an `Int`. At each recursive call
the measure must be smaller, and for an `Int` non-negative; both are proof
obligations. There is no mutual recursion for now.

r[logic.fn.opaque]
A source logic fn is opaque at calls, including in its declaring module.
An authorized `unfold!(call)` under chapter 22 produces an ordinary equality
proof; using that proof follows the existing explicit equality and rewrite rules.
Obtaining it does not change definitional comparison. An ordinary
free function permits opening in its declaring module and descendants;
implementation members additionally require the matching receiver context. Signatures and declared lemmas remain usable
without an opening. This is a proposed revision under RFC 0008.

r[logic.ops.total]
Logical operators are total. On unbounded `Int`, for nonzero `b`, `a / b`
rounds toward zero and `a % b` is zero or has the sign of `a`, with
`a = (a / b) * b + a % b` and `abs(a % b) < abs(b)`. On `Nat`, quotient
and remainder have their nonnegative meanings. `a / 0` is `0` and `a % 0`
is `a`. No runtime integer width bounds these logical operations. An
out-of-range `update` on a sequence leaves it unchanged.

r[logic.runtime-arith]
A runtime `+`, `-` or `*` either aborts or returns. When it returns, the
model of its result is the mathematical result. So a fact about `n + 1` in
runtime code is a fact about the sum.

## Propositions and proofs

r[logic.prop]
A proposition has type `Prop`. `@P` is the type of proofs of `P`. Proofs are
values: they are bound, passed, returned and stored in fields like any
other, and they may be duplicated freely.

r[logic.prop.forms]
Propositions are built from `===`, `!==`, the comparisons, `&&`, `||`, `!`,
`==>`, `<==>`, `forall |x: T| P`, `exists |x: T| P`, calls of logic fns
returning `Prop`, and inductively declared `prop`s.

r[logic.prop.forall]
A proof of `forall |x: T| P ==> Q` is a closure `|x, h| ..`, and it is used
by applying it. The checker never instantiates a `forall` by itself.

r[logic.prop.decl]
A `prop` declaration defines a proposition by the ways it can be proved, as
an `enum` defines a type by its variants. Each arm has a name, optional
*witnesses*, and after `=>` a block ending in a `Prop`: the arm's
*condition*. A witness's type may mention the parameters and earlier
witnesses; the condition may mention all of them.

```
prop Reachable(from: State, to: State) {
    Same => { from === to }
    Via(middle: State) => { transition(from, middle) && Reachable(middle, to) }
}

prop Among(x: Int, s: Seq<Int>) {
    At(i: Nat) => { i < s.len() && s[i] === x }
}
```

`Reachable(a, b)` is a `Prop`. A proof of it shows that some arm's condition
holds for some witnesses. Arms are alternatives; they may overlap. A
recursive declaration is the least proposition closed under its arms, and
its references to itself are strictly positive. Every parameter is shared
by all arms: an arm that holds only at particular values says so with an
equality in its condition, as `Same` does.

r[logic.prop.build]
`Name::Arm(witnesses) @ proof` proves `Name(arguments)`: it takes the
witnesses, and after `@` a proof of the arm's condition for them. The `@`
part is always written. The parameters are inferred from the proposition
expected.

```
let p: @Among(5, s) = Among::At(0) @ _;
let r = Reachable::Via(m) @ (step, rest);
```

r[logic.prop.match]
A `match` on a proof of a declared proposition covers every arm. Each arm
binds its witnesses and a proof of its condition. A declaration with one
arm may be taken apart with `let`.

```
logic fn nonempty(x: Int, s: Seq<Int>, found: @Among(x, s)) -> @(s.len() > 0) {
    let Among::At(i) @ here = found;
    _                                   // i < s.len(), so the sequence is not empty
}
```

r[logic.prop.match.proof]
A match on a proof produces a proof. A witness is available inside the
match and does not leave it as a value: it cannot be the result of a logic
fn that is not a proof, be bound for use after the match, or appear in a
type outside it. The one exception is the empty match on a proof of
`False`, which is `unreachable` ([logic.unreachable](#holes)).

Any two proofs of one proposition are the same proof, so a proof does not
record which witness it was built with. `Among::At(0) @ _` and
`Among::At(1) @ _` are one proof of `Among(5, [5, 5])`; a function that
returned "the" index would have to return both.

r[logic.prop.witness]
When a caller needs a witness as a value, the value is returned as a value:
a logical result ([fn.result.logical](04-functions.md)), a logical field, or
a kept logical binding. The proof about it travels beside it.

```
fn find(xs: &[u32], key: u32) -> (found: bool, i: Nat)
    gives(@(found ==> i < xs.len() && xs[i] === key))
```

r[logic.prop.exists]
`exists |x: T| P` is the library proposition `Exists` with one arm,
`Witness(x: T) => { P }`. It is built and matched like any other.

r[logic.choice]
The logic admits the choice principle. It is exposed as a library function
and not as a form of matching:

```
logic fn choose<T>(p: T -> Prop, h: @(exists |x: T| p(x))) -> T
logic fn choose_spec<T>(p: T -> Prop, h: @(exists |x: T| p(x))) -> @(p(choose(p, h)))
```

`choose` yields some value for which the proposition holds, and nothing
else is known of it.

r[logic.eq]
`a === b` is sameness of logical values. It cannot be overloaded, and it is
the only relation that permits substitution: `rewrite` takes `===` or
`<==>` and nothing else.

r[logic.eq.equiv]
`a == b` in logical code is the type's own equivalence, the relation of
`PartialEquiv` ([gen.std.logical](07-generics.md)). It need not be
sameness: two sets kept as sorted lists may be equivalent without being the
same value. It permits no substitution. On `Int`, `Nat`, `Bool` and the
bounded integers `==` is `===`. `!=` is its negation. The comparisons `<`,
`<=`, `>`, `>=` on a logical type are its order, from `TotalOrder`; on
`Int` and `Nat` they are built in.

r[logic.eq.use]
An equality is used through library lemmas, not by the checker. The
standard ones are:

```
logic fn sym<A, x: A, y: A>(e: @(x === y)) -> @(y === x)
logic fn trans<A, x: A, y: A, z: A>(e: @(x === y), f: @(y === z)) -> @(x === z)
logic fn congr<A, B, x: A, y: A>(e: @(x === y), f: A -> B) -> @(f(x) === f(y))
logic fn subst<A, x: A, y: A>(e: @(x === y), p: A -> Prop, h: @(p(x))) -> @(p(y))
```

A hole does not rewrite with a known equality, except that `linear` treats
equal atoms as equal. Rewriting is asked for with `rewrite`
([logic.rewrite](#propositions-and-proofs)).

r[logic.match.refine]
In a `match` or `if` on a logical variable that is not a proof, each arm is
checked with the variable replaced by that arm's pattern, both in what is to be proved and
in the types of the facts in scope. A scrutinee that is not a variable is
not replaced anywhere; the arm is given the fact that it equals the
pattern.

r[logic.prove]
`prove!(P)` is an expression whose value is a proof of `P`. Used as a
statement, it adds `P` to the facts in scope. Written alone it is a hole
([logic.hole](#holes)). Followed by `by e`, the expression `e` is the proof
and nothing is searched; `e` may be a block. `by compute` and `by linear`
name one procedure instead of a proof. `by` is written only after `prove!(...)`.

```
prove!(x == 10);                                 // a hole
prove!(x == 10) by trans(g, at1);                 // an explicit proof
prove!(j < n) by linear;                         // one named procedure
let h = prove!(a === c) by { let m = mid(a); trans(left(m), right(m)) };
```

r[logic.prove.procedure]
A procedure is anything that, given what is to be proved and the facts in
scope, returns a proof term or fails. The kernel checks the term, so no
procedure is trusted. The procedures are `compute` and `linear`.

r[logic.rewrite]
`rewrite t => u;` makes the checker compare propositions and types after
replacing `t` by `u`, from the statement to the end of the enclosing block.
It needs a proof of `t === u`, or of `t <==> u` when both are propositions.
The proof follows `using` and is any proof expression; without `using` it
is a hole.

```
self.free.push(idx);
rewrite model(self.free) => free0.push(idx);                        // a known fact
rewrite free0.push(idx).len() => n + 1 using Seq::push_len(free0, idx);
rewrite vals1.has(i) => vals0.has(i) && i !== idx using Map::remove_has(vals0, idx, i);
```

r[logic.rewrite.compare]
A rewrite changes no fact. It changes how two propositions, or two types,
are compared while it is active: each side is evaluated, then every
occurrence of `t` is replaced by `u` for each active rewrite in the order
written, then the result is evaluated again. This applies to the types of
facts in scope and of facts that arrive later, to what is to be proved,
and to the indices of permission types.

r[logic.rewrite.limits]
`t` and `u` are terms, not patterns: a rewrite is one instance, applied
where written. `t` may not occur in `u`. The checker looks for no other
equality to apply. A narrower extent is written by opening a block.

## Holes

r[logic.hole]
`_` in a position that expects a proof asks for one to be found before the
core sees the program; the core receives the proof found and never searches
([core.sound.kernel](13-core.md)). The search tries exactly three things, in
order, and nothing else: a fact already known at that point, up to
evaluation; the procedure `compute`; the procedure `linear`, given the facts
relevant to what is to be proved ([logic.hole.linear](#holes)). The search
may take a shorter route, but never finds a proof that these three would
not. This is a proposed revision under RFC 0014.

r[logic.hole.linear]
`linear` decides linear arithmetic over `Int` and `Nat` with the
propositional connectives, treating every other subterm as an atom, within
a fixed budget of steps; the size of a number does not count against it. It
is given only the relevant facts: those with no atoms, and those connected
to the goal's atoms through shared atoms, after the known equalities are
applied. A goal with no atoms, such as `False`, is given every fact.
Relevant facts that contradict each other prove anything. An inequality
`x != y` and a natural subtraction are decided by cases. A failure reports a
counterexample when one is found, or that the budget was reached. This is a
proposed revision under RFC 0014.

r[logic.hole.narrow]
The list of procedures is closed. A hole never calls a lemma and never
instantiates a quantifier. A trait law is a lemma: a hole never applies
one, and code uses a law by calling it ([gen.trait.laws](07-generics.md)).
There is no procedure for sequences. This is a proposed revision under RFC
0014.

r[logic.hole.store]
A found proof is a term that calls no procedure. It may be stored so that a
later build checks it without searching.

r[logic.unreachable]
`fn unreachable(p: @False) -> !` is a library function whose body is the
empty match on `p`. Its argument must be a checked proof, which may be a
hole. It may be called from runtime code, where it compiles to nothing.

## Capture and versions

r[logic.capture]
Where logical code names a runtime place, it reads the model of the place's
current value. `model!(x)` says the same explicitly, and `snap!(x)` asks for
the snapshot. Every type has a model
([types.logical.model.structural](02-types.md)), so a place of any type may
be named. A field path is selected as a place first, so `h.idx` is the
model of the field. A value that is already logical is itself.

| Written in logical code | Means | Type |
|---|---|---|
| `x`, `model!(x)` | The model now, or on entry in a `needs` block | `ModelOf<T>` |
| `snap!(x)` | The snapshot at that point | `Snap<T>` |
| `final!(x)`, `model!(final!(x))` | The model when the exclusive borrow ends | `ModelOf<T>` |
| `snap!(final!(x))` | The snapshot at that point | `Snap<T>` |

r[logic.capture.perm]
Capture never yields a permission. The snapshot of a place that holds
permissions describes them and does not contain them
([types.logical.snapshot.perm](02-types.md)).

r[logic.version]
Every write to a place gives it a new version. A proposition is about the
versions it read. A proof about one version is not a proof about another.

r[logic.facts.flow]
A condition gives its fact to the branch it guards. The right operand of
`&&` is checked knowing the left is true; the right operand of `||`, knowing
it is false.

r[logic.facts.loop-exit]
The negation of a `while` condition is known on the exit taken when the
condition is false. It is not known on an exit by `break`. After a loop
that has no `break`, the negation is therefore known. After a loop that has
one, what is known is what the loop's kept bindings carry.

## Proofs that are kept

r[logic.kept]
There is no loop-invariant construct. A fact that must hold across
iterations is a `let mut` binding whose type is written at its declaration,
as a template over the places it reads. Each assignment is checked against
the template at the current versions of those places. After one of those
places is written, the binding still holds a proof about the earlier values
and must be assigned again before it is used as a proof about the current
ones.

r[logic.kept.loop]
A kept binding that a loop assigns must prove its template on the path into
the loop and on every path back to the top. The body is checked assuming it
at the top.

r[logic.kept.token]
A permission may be kept the same way. A permission has no hole: it must be
assigned explicitly, and its type may differ from the template only in
indices that are proved equal ([perm.index-eq](08-permissions.md)).

```
let mut cur = head;
let mut toks: Chain<T>(cur) = chain;      // the type mentions cur
loop {
    ..
    cur = node.next;
    toks = rest;                          // checked against Chain<T>(cur) at the new cur
}
```

r[logic.final.pending]
Until an exclusive borrow ends, the value it will end with may appear only
inside a proof term or the proposition of a proof type. It cannot be bound,
stored, returned, or passed as a value of its own. A proof about it may be
bound, combined with other proofs, and returned.

## Built-in forms

r[logic.forms]
`snap!(x)`, `model!(x)`, `final!(x)`, `held!(x)` and `prove!(P)` are built-in
forms ([builtin.syntax](20-builtin-forms.md)). They are not functions: the
first two read a place without moving it, and final! names a value that does
not exist yet. held!(x) consumes the owned value x and yields its Held; it
compiles to nothing and runs no destructor. Changing the spelling does not
relax permission capture, pending-final or proof-checking restrictions.

# 5. The logical layer

Logical code describes and proves things about runtime code. It is checked
and then erased.

[Chapter 120](120-proposed-without-rewrite.md) removes this chapter's four
`logic.rewrite` rules, further down, and stands in their place.

## Foundations

r[logic.theory]
The logic is Lean's type theory. A small kernel checks every proof term.
Procedures and holes produce terms; the kernel trusts none of them.

r[logic.classify]
Types classify values as runtime or logical. There is no `ghost` keyword: a
value is logical because its type is. Logical values have no run-time
representation.

## Levels of types

r[logic.level]
Every type of the logic has a *level*, a number. A type of level 0 is *ordinary*.

| Type | Level |
|---|---|
| A primitive type, `Int`, `Nat`, `Prop`, an address | 0 |
| `foundation::typed::Rec`, the record that typed memory keeps of a stored value (`mach.model`) | 1, because it can hold a value of any ordinary type |
| A proof type, a declared proposition, a function type whose result is one of them | 0, whatever it is about |
| A trait value's type in proofs (`gen.any.model`) | 0, whatever is in the trait value |
| Any other function type | The largest of its argument and result types |
| A struct, enum, union, tuple, array or slice | The largest of its parts |

The parts of a struct, enum or union are the types of its fields. A type that
contains itself has the least level that this allows, and types that contain each
other have one level together. The level of a runtime type is the larger of its
snapshot type's and its model type's, so a pointer or a function pointer has level 0,
whatever types it names. A closure's type is a struct of what the closure captures. A
program does not write levels, and none is chosen by search: each follows from the
declarations of the types.

r[logic.level.param]
Which types a type parameter takes follows from where it is declared:

| Declared by | It takes |
|---|---|
| A struct, enum, union or declared proposition | Types of any level |
| A function, logic fn, trait or implementation, with bounds that give `Logical`, by themselves or through supertraits | Types of any level |
| A function, logic fn, trait or implementation, otherwise | Ordinary types |
| A member of a trait or of an implementation of one, for itself | Ordinary types |

`Self` in a trait, and an associated type, count as declared with the bounds
that the trait gives them: `Self` in `trait Charter: Logical` and `Stake` in
`trait Corp { type Stake: Charter; .. }` take any level, and `type Item;`
ordinary types. An associated type that a bound fixes (`I: Source<Item = S>`) is that
type.

A parameter that takes types of any level by this table takes ordinary types all the
same if its declaration uses it where only an ordinary type is taken. All of the
declaration counts but the bodies of functions: the types of fields, parameters and
results with the propositions in them, contracts, bounds, `where` clauses, the type
and the trait that an implementation is for, and the conditions of a proposition.
Declarations that use each other are decided together, and a parameter takes types
of any level unless this forces it not to. `Copy`, `Discard`, `Phantom` and `Logical`
are classes, not traits, and force nothing. The snapshot type and the model type
of a parameter that takes ordinary types are both ordinary.

A definition is checked once, for all levels of its parameters together, and a use
of it checks no body again.

r[logic.level.arg]
A type given for a parameter that takes ordinary types is ordinary, and so are the
type that an implementation gives for such an associated type, the type that it is
for where the trait's `Self` takes ordinary types, a type that a trait value hides,
and the type of a static. Otherwise the program is rejected with P0336 at that type;
at a closure the error names the captured variable. Inside a definition, a parameter
that takes types of any level is not known to be ordinary.

## Logical code

r[logic.fn]
A `logic fn` is total. It computes only with logical values and calls no
runtime function. A runtime value enters logical code as its capture.

r[logic.fn.model]
A runtime type appears in a logical signature as its model. For a type
parameter `T` of a runtime class, a parameter or result passed by value in a
logic fn is written `ModelOf<T>`; a bare `T` there is rejected, even with
`T: Copy`. A parameter whose class is `Logical` (a bound, a supertrait or
the declaration) may appear directly. A receiver (`self`, `&self`) and a
parameter passed by `&` read the model of the place they name, so they need
no class. Observing a runtime value in logic needs no bound, and observing a
permission grants no authority. A concrete runtime type such as `u32` stands
for its model as before.

```proverb
logic fn first<T>(x: ModelOf<T>) -> ModelOf<T> { x }        // accept
logic fn first<T: Logical + Copy>(x: T) -> T { x }          // accept
logic fn first<T: Copy>(x: T) -> T { x }                    // reject: logic.fn.model
```

r[logic.fn.kinds]
A logic fn is one of two kinds, decided by its signature.

- A logic fn with no permission in its parameters, results, `needs` or
  `gives` is *pure*. A call of it is a term of the logic: it may appear in
  propositions and types, and two calls with equal arguments are equal.
- A logic fn with a permission anywhere in its signature is a *permission
  step*. A call of it is not a term. It is an erased action that takes
  permissions from the caller and gives permissions back, and it may
  produce fresh logical values. It cannot appear in a proposition or a
  type. Two calls with equal arguments are two actions.

r[logic.fn.step.results]
A logical value returned by a permission step is bound to a new name where
the call stands. The name is not equal to the call, and nothing is known of
it except what the step's `gives` block says.

r[logic.fn.step.calls]
A permission step may call pure logic fns and other permission steps. A pure
logic fn may not call a permission step.

r[logic.fn.lemma]
There is no separate notion of lemma or law. A lemma is a logic fn whose
result is a proof.

```
logic fn lt_trans(a: Int, b: Int, c: Int, ab: @(a < b), bc: @(b < c)) -> @(a < c) { _ }
```

r[logic.fn.total]
For a logic fn that calls itself, one fixed order of its parameters must give
structural descent at every recursive call ([logic.fn.total.nested](33-proposed-recursive-logical-types.md)),
or every recursive call must decrease a measure declared with
`#[decreases(e)]`, where `e` is a `Nat` or an `Int`. At each recursive call
the measure must be smaller, and for an `Int` non-negative; both are proof
obligations. There is no mutual recursion for now. Recursion on a proof of a
declared proposition is [logic.fn.total.prop](70-proposed-inductive-propositions.md).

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
A runtime `+`, `-`, `*` or `<<` either aborts or returns. When it returns,
the model of its result is the mathematical result (`x * 2^n` for
`x << n`). So a fact about `n + 1` in
runtime code is a fact about the sum.

## Propositions and proofs

r[logic.prop]
A proposition has type `Prop`. `@P` is the type of proofs of `P`. Proofs are
values: they are bound, passed, returned and stored in fields like any
other, and they may be duplicated freely.

r[logic.prop.forms]
Propositions are built from `===`, `!==`, the comparisons, `&&`, `||`, `!`,
`==>`, `<==>`, `forall |x: T| P`, `exists |x: T| P`, calls of logic fns
returning `Prop`, and inductively declared `prop`s. `||` is the proposition
`Or` ([logic.prop.or](70-proposed-inductive-propositions.md)).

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
expected. With two or more proofs after `@`, they prove the arm's parts
([logic.prop.build.parts](70-proposed-inductive-propositions.md)).

```
let p: @Among(5, s) = Among::At(0) @ _;
let r = Reachable::Via(m) @ (step, rest);
```

r[logic.prop.match]
A `match` on a proof of a declared proposition covers every arm. Each arm
binds its witnesses and a proof of its condition or, with a pattern with
parts, a proof of each part ([logic.prop.match.parts](70-proposed-inductive-propositions.md)).
A declaration with one arm may be taken apart with `let`.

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
type outside it. A match on a proof that produces a value, whether or not
it is a witness, is P0232. The one exception is the empty match on a proof
of `False`, or of a declared proposition with no arms, which is
`unreachable` ([logic.unreachable](#holes)).

Any two proofs of one proposition are the same proof, so a proof does not
record which witness it was built with. `Among::At(0) @ _` and
`Among::At(1) @ _` are one proof of `Among(5, [5, 5])`; a function that
returned "the" index would have to return both.

r[logic.prop.match.let]
Where the declaration has one arm and that arm has no witnesses, a `let` that
takes a proof apart binds only proofs. It may stand wherever a `let` may, also
in a function that runs, and the code after it may produce any value: each
part is a fact there, as in the arm of a match, and each name is bound to the
proof of its part. If the arm has witnesses, the code after the `let` is the arm of a
match, so it produces a proof (`logic.prop.match.proof`).

```
prop Within(n: Nat, low: Nat, high: Nat) { Is => { low <= n && n < high } }

fn read(xs: &[u32], i: usize, h: @Within(i, 0, xs.len())) -> u32 {
    let Within::Is @ (_, below) = h;    // below: @(i < xs.len())
    xs[i]
}
```

r[logic.prop.witness]
When a caller needs a witness as a value, the value is returned as a value:
a logical result ([fn.result.logical](04-functions.md)), a logical field, or
a kept logical binding. The proof about it travels beside it.

```
fn find(xs: &[u32], key: u32) -> (found: bool, i: Nat)
    gives(@(found ==> i < xs.len() && xs[i] === key))
```

r[logic.prop.exists]
`exists |x: T| P` is `Exists<T>(|x: T| P)`, for the library proposition
`prop Exists<T: Logical>(p: T -> Prop) { Witness(x: T) => { p(x) } }`. It is
built and matched like any other.

r[logic.choice]
The logic admits the choice principle. It is exposed as a library function
and not as a form of matching:

```
logic fn choose<T>(p: T -> Prop, h: @(exists |x: T| p(x))) -> T
logic fn choose_spec<T>(p: T -> Prop, h: @(exists |x: T| p(x))) -> @(p(choose(p, h)))
```

`choose` yields some value for which the proposition holds, and nothing
else is known of it.

Code outside a logic function gets the value together with its proof from a
function of `foundation::logical`:

```
#[attr(Erase)]
trusted fn witness<X: ?Send + Logical + Copy>(p: X -> Prop, h: @(exists |x: X| p(x))) -> (x: X, is: @(p(x)))
```

The value is logical (`types.logical`), so what runs can't depend on it. Two calls may give
different values.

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

A hole does not perform general equality rewriting. The exceptions are
reading a match at a known constructor ([logic.hole.fact](#propositions-and-proofs))
and treating equal atoms as equal in `linear`. Rewriting is asked for with `rewrite`
([logic.rewrite](#propositions-and-proofs)).

r[logic.match.refine]
In a `match` or `if` on a logical variable that is not a proof, each arm is
checked with the variable replaced by that arm's pattern, both in what is to be proved and
in the types of the facts in scope. A scrutinee that is not a variable is
not replaced anywhere; the arm is given the fact that it equals the
pattern.

r[logic.if]
The condition of an `if` in logical code is a `bool`, as in runtime code. A
proposition is not a condition: `if n === 0 { .. }` is rejected, and the
fix is to decide it with `decide!` ([logic.decide](#propositions-and-proofs)).
Choosing on a `bool` and deciding a proposition are separate steps. The
branch taken knows its condition: the then branch has the fact
`c === true`, the else branch `c === false`.

r[logic.decide]
`decide!(P)` is the `bool` that is `true` exactly when `P` holds, for a
proposition `P` that has a decider: an order or equality comparison of
numbers (`Nat`, `Int` and the integer models), `===` or `==` of `bool`s, and
`&&`, `||`, `!`, `==>` and `<==>` of propositions that have deciders. It is
written only in logical code, and lowers to the prelude's deciders
(`Nat.ble`, `Nat.beq` and the others), so it adds no trust. A proposition
with no decider is rejected. A user-defined decider is not provided.

```proverb
logic fn is_zero(n: Nat) -> bool { if decide!(n === 0) { true } else { false } }   // accept
logic fn is_zero(n: Nat) -> bool { if n === 0 { true } else { false } }            // reject: logic.if
```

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
The proof follows `by` (`logic.rewrite.by`); without `by` it is a hole.

```
self.free.push(idx);
rewrite model!(self.free) => free0.push(idx);                        // a known fact
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);
rewrite vals1.has(i) => vals0.has(i) && i !== idx by Map::remove_has(vals0, idx, i);
```

r[logic.rewrite.by]
A rewrite's proof follows `by`, after its right side: `rewrite t => u by p;`.
`p` is a proof of the form `ops.by` allows: a postfix expression whose
value is a proof, `_`, `compute` or `linear`; `by _` means the same as no
`by`. `prove!(P)`, `prove(P)` and `unfold!(t)` are postfix proofs, as
calls are. A `by` after `u`, outside any bracket, is the rewrite's: never
the proof of `u`'s outermost operation, and never taken by a construct
that ends `u` with an open expression (a `prove!`'s proof slot, the body
of a quantifier or a closure, the end of a range). An operation in `t` or
`u` that takes its own proof is in parentheses with its `by`. After `p` comes `;`. `using` after the right
side of a rewrite is an error, P0017, whose fix-it writes `by`.

```
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);
rewrite c => a + b by h;                    // h proves c === a + b
rewrite p => forall |i: Nat| q(i) by h;     // h proves p <==> forall ..
rewrite a + b => b + a by linear;           // one named procedure
rewrite t => u by (prove!(t === u) by h);   // the inner `by` is prove!'s
rewrite t => u using h;                     // error P0017: write `by h`
```

r[logic.rewrite.compare]
A rewrite changes no fact. It changes how two propositions, or two types,
are compared while it is active: each side is evaluated, then every
occurrence of `t` is replaced by `u` for each active rewrite in the order
written, then the result is evaluated again. `t` and `u` are evaluated the
same way first, so `rewrite f(0 + 1) => ..` and a rewrite naming a logical
`let` match the evaluated sides. This applies to the types of
facts in scope and of facts that arrive later, to what is to be proved,
and to the indices of permission types.

r[logic.rewrite.limits]
`t` and `u` are terms, not patterns: a rewrite is one instance, applied
where written. `t` may not occur in `u`. The checker looks for no other
equality to apply. A narrower extent is written by opening a block.

## Holes

r[logic.hole]
`_` in a position that expects a proof asks the checker to find one. It
tries exactly three things, in order, and nothing else: a fact already known
at that point, up to evaluation; the procedure `compute`; the procedure
`linear`. Before them, the goal's array lengths are replaced by the arrays' types'
lengths ([logic.hole.length](#holes)).

r[logic.hole.fact]
A fact is known when it follows from the facts in scope by their logical
form: a part of a `&&` fact; a side of a `||` goal; the conclusion of a
`==>` fact whose premise is known; the negation of its premise where its
conclusion is denied; and a goal that holds in each case of a
`||` fact, or in each value of a `bool` atom that a fact mentions, each
case with the facts it decides (a `bool` equation and a `||` goal included).
Whether a premise is known, or a conclusion denied, is read by its form:

| Proposition | Is known where | Is denied where |
|---|---|---|
| any `p` | `p` is a fact | `!p` is a fact |
| `p && q` | `p` and `q` are known | `p` or `q` is denied |
| `p \|\| q` | `p` or `q` is known | `p` and `q` are denied |
| `p ==> q` | `p` is denied, or `q` is known | `p` is known and `q` is denied |
| `!p` | `p` is denied | `p` is known |
| `x === y` | `y === x` is a fact | `y !== x` is a fact |
| `decide!(p) === true` | `p` is known | `p` is denied |
| `b === false`, for a `bool` | `b === true` is denied | `b === true` is known |
| a comparison, as `x < 7` | the negation of its opposite is a fact, as `!(x >= 7)` | its opposite is a fact, as `x >= 7` |

A fact that is a negation gives facts in the same way: `!(p || q)` gives `!p`
and `!q`; `!(p && q)` gives `!q` where `p` is known, and `!p` where `q` is;
`!(p ==> q)` gives `p` and `!q`; and `!!p` gives `p`. The last two give `p`
only where `p` is an equation or a comparison of numbers, or says that a
`bool` is `true` or `false`. This is repeated with the facts it gives until
there is nothing new. Nothing else denies a proposition, arithmetic
included: with `p ==> x < 7` and `x >= 9`, `!p` is a fact only once `x >= 7`
is stated.
When a constructor is already known by sameness or by the current arm
of an explicit match, a fact that matches on that value may be read at
the determined arm. A single sameness fact relating a returned model
to the matched model can identify that arm, as for `replace`. Search
does not enumerate the constructors of an unknown enum or struct value.
The programmer supplies the match or a
fact that states the common conclusion.
An equation between two values of an enum or struct model, after
evaluation, is read by their constructors. Between different
constructors it establishes a contradiction. Between values of one
constructor it gives the equation of each corresponding pair of
fields, except a field whose type depends on another field.
Each case is searched like the hole itself. Reading a fact this way never
opens a definition.
An equation `x === y` whose sides have type `Snap<T>` also gives the
equation of their models, `T`'s model function applied to `x` and to `y`:
from `snap!(a) === snap!(b)`, `a === b` is known. The equation is a fact in
scope or is read out of one as above. Search does not go the other way: an
equation of models does not make one of snapshots known. Only a goal that
equates two bounded integers or two `char`s is proved from their values
(`types.logical.snapshot.int`).
An equation `x === y` between two values of one struct also gives
`x.f === y.f`, for each field `f` that the goal or a fact in scope reads of
`x`, of `y`, or of a value that such equations link to them. A field that
nothing reads gives no fact, and neither does one whose type depends on
another field.

A known `p || q`, `p ==> q`, `p <==> q` or `!(p && q)` can decide one
part from the other even if unrelated facts contradict each other.
A step that uses a denial of one part needs a proof of the formula
that did not use that part. A step that uses a part likewise needs a
proof that did not use its denial. For example, a proof of `p || q` built
from `p` cannot be used with `!p` to give `q`. An equation transporting
that proof preserves this restriction. A separate proof of the formula
suffices even if the hole first built it from a part.
[RFC 0255](../design/rfcs/0255-independent-facts.md)

Facts that contradict each other prove the goal `False` and no other
goal. A fact of type proposition `False` in scope has the same effect.
This is decided by the facts in scope where the hole stands, before the
hole takes a case or introduces a premise. If a proof strategy opens
named functions, the facts are read with those functions opened.
A contradiction that needs the assumption of a case or premise
introduced by search closes that case. The rule
applies to explicit and implicit holes. [RFC 0202](../design/rfcs/0202-inconsistent-facts-prove-false.md)

```proverb
logic fn either(p: bool, q: bool, r: bool,
                h: @(p || q), hp: @(p ==> r), hq: @(q ==> r)) -> @(r) { _ }

logic fn range(x: Nat, h: @(x === 1 || x === 2)) -> @(x <= 2) { _ }

fn same<T>(a: &T, b: &T, h: @(snap!(a) === snap!(b))) { prove!(a === b); }

struct Point { x: u32, y: u32 }
fn field(p: &Point, q: &Point, h: @(p === q)) { prove!(p.x === q.x); }

fn denied(x: u32, y: u32, h: @(y > 3 ==> x < 7)) {
    if x >= 7 { prove!(y <= 3); }
}
```

r[logic.hole.length]
Before the three things of `logic.hole`, the searcher replaces in the goal
each length of an array's contents by the array's type's length, and
searches for the goal so stated; if that fails, it searches for the goal
as written. A length of an array's contents is `len(b)`, for `b` an
expression of type `[T; N]` whose model is the array's list, where `len`
is a logic fn whose application to that list is, after evaluation, the
prelude's length of it (`std::logical::len` is one). The searcher builds
the proof that the two lengths are one from the array's snapshot, which
carries it, and the list's recursor; it assumes no lemma. Only the goal is
rewritten: a fact about `len(b)` in scope is read as written.

```proverb
fn zeros(b: [u8; 4])
    needs(@(forall |i: Nat| i < 4 ==> b[i] === 0))   // `b[i]` needs `i < len(b)`
{}
```

r[logic.hole.linear]
`linear` proves a comparison from the comparisons in scope by linear
arithmetic over `Nat` and `Int`. Its terms are numerals, atoms, sums, `-`,
and products in which one side is a numeral. Every other subterm is an
atom: a call such as `len(x)` or `pow2(n)`, `x * y` with neither side a
numeral, `n % m`, `n / m`, a field read. Two atoms are the same atom when
they are written the same once numerals are evaluated; an atom is never
opened. On `Nat`, `a - b` is an atom whose cases are split
([logic.hole.linear.split]).

r[logic.hole.linear.goal]
The goal is `a <= b`, `a < b`, `a >= b`, `a > b`, `a === b`, `!(a === b)`
or `False`, over `Nat` or `Int`. `linear` assumes the goal's negation and
refutes it; `a === b` is refuted as `a < b` and as `a > b`, and
`!(a === b)` by assuming `a === b`.

r[logic.hole.linear.facts]
The facts considered are reached from the goal: each atom of the goal is
reached; a fact in scope that is a comparison of the forms above and
mentions a reached atom is taken, and its atoms are reached in turn, until
nothing new is reached. A conjunction in scope is read as its parts, a
comparison decided by its decider (`Nat.ble x y === true`) as the
comparison, and a negated comparison as its opposite. No other connective
is read. Each `Nat` atom also has the fact `0 <= x`. A power of two
`pow2(e)` (the kernel prelude's, which the core states shifts with) whose
exponent is a numeral is that numeral's power: as a factor it is a
coefficient, so `x * pow2(4)` is `16 * x`, and as an atom it also has its
value as facts: `pow2(8)` has `pow2(8) <= 256` and `256 <= pow2(8)`. The
kernel checks each by computing the power. An atom `a / m` or `a % m`
whose divisor `m` is a positive numeral, or such a power, has the facts
`a % m < m` and `a === (a / m) * m + a % m` (the prelude's `Nat.mod_lt` and
`Nat.div_mod_eq`), so a right shift by a constant count gives
`r * 2^n <= x < (r + 1) * 2^n` (`ops.result-facts`). No other call is
computed. A sum written with more than 1,024 numerals, atoms and operations
is itself an atom. At most 64 facts and
64 atoms are considered; a problem past either limit is not proved. A fact
that can't help isn't counted, nor is an atom that only such facts name. A
fact can't help where it bounds from below an atom that no other counted fact
bounds from above, or where it holds once each atom it bounds from above is 0
and no counted fact bounds any of these from below. `0 <= x` is no such bound.
The goal's denial always counts, and an atom of a `!==` fact or of a
subtraction is bounded on both sides.

r[logic.hole.linear.split]
Two forms split a problem into cases, each of which must be refuted: a fact
`!(a === b)`, into `a < b` and `b < a`; and an atom `a - b` on `Nat`, into
`b <= a && (a - b) + b === a` and `a < b && a - b === 0`. At most 3 splits
are made, so at most 8 cases.

r[logic.hole.linear.method]
Each case is refuted over the integers, as the omega test does without its
shadows. Equalities are solved first: an equality whose atom coefficients
share a factor that does not divide its constant refutes the case; an
equality with an atom of coefficient `1` or `-1` eliminates that atom by
substitution everywhere; any other equality is two inequalities. The
inequalities are then refuted by Fourier–Motzkin elimination: an atom is
eliminated by combining each of its upper bounds with each of its lower
bounds with positive multipliers. An inequality whose atom coefficients
share a factor `k > 1` is divided by `k`, its constant rounded toward the
bound (tightening), after each step. A case is refuted when
an inequality between numerals is false. At most 256 inequalities are kept
after each elimination; past that the case is not refuted. The procedure
is complete for refutations over the rationals with tightening; a
refutation that needs a case distinction on an atom's value (the omega
test's shadows) is not found: `27 <= 11 * x + 13 * y <= 45` and
`-10 <= 7 * x - 9 * y <= 4` have no solution in the integers, but
`linear` does not show it.

r[logic.hole.linear.certificate]
The proof `linear` writes ends in a certificate that the kernel checks; the
procedure itself is not trusted. A certificate is two numerals. The first
writes a statement: for all naturals `x0 .. xk`, some comparisons `l <= r` of
sums imply one more, or `False`. The second lists the steps that show it: add
a multiple of a comparison, of the denied goal or of `0 <= xi` to a running
sum; divide the sum by a number that divides each of its coefficients, its
constant rounded toward the bound; keep the sum as one more comparison. The
steps show the statement when they end in a sum that no naturals satisfy: no
coefficient is negative, and the constant is above the bound. The kernel then
takes the statement as true, and the proof applies it to the atoms and to the
proofs of the facts. The kernel's prelude has the statement, the check and the
theorem that a statement whose steps check is true (`Lin.Holds`, `Lin.ok`,
`Lin.holds`). The theorem is proved in Lean of Lean's definitions of the other
two, and the kernel must compute both as Lean does on every numeral.

r[logic.hole.linear.never]
`linear` never opens a definition, applies a library lemma, instantiates a
quantifier, multiplies two atoms, or reads `||`, `==>` or a quantified
fact.

r[logic.hole.linear.fail]
When `linear` does not prove a goal, the error names the goal, lists the
facts it considered, says why it stopped, and suggests stating the step
with `by` or a named fact. The reason is one of these, the first that
applies:
- a cap was reached, naming it (facts, atoms, splits, rows, the terms of one
  sum, or the size of a coefficient) and its value;
- the goal or a fact has a product, quotient or remainder of non-numeral
  terms, naming each such term `linear` read as an atom;
- an elimination was inexact, so refuting the case would need the omega
  test's integer case splits, which `linear` does not make;
- otherwise the facts do not imply the goal: every elimination was exact,
  so the remaining case has a solution.
The caps are set well above what ordinary code needs; reaching one is a
sign that the step should be split or stated.

r[logic.hole.narrow]
The list of procedures is closed. A hole never calls a lemma and never
instantiates a quantifier. There is no procedure for sequences.

r[logic.hole.store]
A found proof is a term that calls no procedure. It may be stored so that a
later build checks it without searching.

r[logic.index.list]
In logical code, `e[i]` for `e` whose model is a `List` (an array or a
slice) is `std`'s `get(e, i)`, the logic fn with language item `list.get`,
and owes its `needs`: `i < len(e)`.

r[logic.unreachable]
`fn unreachable(p: @False) -> !` is a library function whose body is the
empty match on `p`. Its argument must be a checked proof, which may be a
hole. It may be called from runtime code, where it compiles to nothing.

r[logic.unreachable.logic]
In logical code, a call `unreachable(p)` of the same function is a value of
whatever type is expected where it stands: the empty match on `p`. Its
argument may be a hole, which the facts in scope must fill with a proof of
`False`, so the call marks a path that those facts rule out. When they do
not prove `False`, the program is rejected as for any hole.

```proverb
pub logic fn get<T>(l: List<T>, i: Nat) -> T
    needs(@(i < len(l)))
{
    match l {
        List::Nil => unreachable(_),    // i < len(Nil), so i < 0
        List::Cons(x, rest) => if decide!(i === 0) { x } else { get(rest, i - 1) },
    }
}
```

## Capture and versions

r[logic.capture]
Where logical code names a runtime place, it reads the model of the place's
current value, except for a dot receiver (`logic.method.lookup`).
`model!(x)` explicitly reads the model and `snap!(x)` asks for the snapshot. Every type has a model
([types.logical.model.structural](02-types.md)), so a place of any type may
be named. A field path is selected as a place first, so `h.idx` is the
model of the field. A value that is already logical is itself.

| Written outside a dot receiver | Means | Type |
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
A write to a field `p.x` gives a new version to `p.x` and to `p`, and none
to another field `p.y`: what is known of `p.y` stays known, also after a
branch or a loop that writes only `p.x`.

r[logic.facts.flow]
A condition gives its fact to the branch it guards. The right operand of
`&&` is checked knowing the left is true; the right operand of `||`, knowing
it is false.

r[logic.facts.exits]
After an `if`, a `match`, a loop or any other construct, a fact is known if
every path that arrives there has it: each branch that ends, and each exit
of a loop, by its condition, by the end of an iteration or by a `break`. A
path that does not arrive, because it returns or aborts, does not count.

A path has what its conditions and patterns came to and what it knew before
the construct. It loses a fact about a place when it writes that place, in a
loop's `else` block as anywhere else, unless it establishes the fact again
for the new value. A loop's pass starts with no fact about a place that a
path back to the top of the loop writes (`elab.loop.writes`), except by a
kept proof (`logic.kept`).

Paths have a fact in common if each has the same proposition; a different
one from which it would follow does not count, and nothing is searched for.
A fact that mentions a name that is out of scope
after the construct, such as the variable of a `for`, is not known there.

A fact that a statement inside a block establishes, such as a call's
`gives`, ends with that block. To know it after the construct, state it in
the loop's `gives` or keep it in a `let mut` proof (`logic.kept`).

r[logic.facts.loop-exit]
The negation `!c` of a `while` condition `c` is known on the exit taken when
the condition is false, so also in the loop's `else` block. It is one fact
about the whole condition, `!(a || b)` for `while a || b`. After the loop it
is known if every other exit has it too (`logic.facts.exits`).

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

r[logic.kept.deed]
A permission may be kept the same way. A permission has no hole: it must be
assigned explicitly, and its type may differ from the template only in
indices that are proved equal ([perm.index-eq](08-permissions.md)).

```
let mut cur = head;
let mut shares: Chain<T>(cur) = chain;      // the type mentions cur
loop {
    ..
    cur = node.next;
    shares = rest;                          // checked against Chain<T>(cur) at the new cur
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

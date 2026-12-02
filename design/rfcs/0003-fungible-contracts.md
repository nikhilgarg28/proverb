# RFC 0003: Fungible contracts

- **Status:** draft
- **Issue:** issues/fungible-contracts.md
- **Supersedes:** none

## Summary

A call may leave the entries of a `needs` block unwritten, and the checker
supplies them. For a proof this has a simple justification: any two proofs
of one proposition are the same, so it cannot matter which is supplied.
For a permission there is none. Two permissions of one type may differ, so
today a call is rejected unless exactly one permission of the needed type
is in scope (`fn.contract.discharge`, `perm.find`, `elab.perm-search`).

This RFC gives permissions the justification proofs have. It proposes:

1. an interface `Fungible`, for logical types of which any two values that
   exist at the same time have the same snapshot, with a law that an
   implementation proves;
2. that every entry of `needs` and `gives` has a `Fungible` type, so that
   a permission of any other type is an ordinary parameter or result;
3. that the type of every entry is determined by the function's ordinary
   parameters and results, which is checked at the declaration, so that
   an index nothing determines is itself an ordinary parameter;
4. that a call or a return then takes a permission of exactly that type,
   however many are in scope, and is rejected only when there is none.

Together 2 and 3 make the second channel of a function a consequence of
the first: given the function and its ordinary arguments, the type of
every unwritten entry is fixed, and any two values of that type are the
same.

It would change accepted rules. "Exactly one must match" goes from
`fn.contract.discharge`, `fn.contract.return`, `perm.find` and
`elab.perm-search`. `perm.state.choose` is withdrawn, and its `Budget`
becomes a parameter. The memory primitives that leave `f`, `lo`, `hi` and
`n` to the permission found (`mem.trusted`), and `Scope::exit`, take them
as ordinary parameters. One decided example is retired and seven have a
declaration or a call rewritten; they are listed under Rules. The
associated permission types `Needs` and `Token<k>` gain a bound. Accepting the RFC authorizes those revisions and
the build work in the type checker and in elaboration. The core does not
change.

This is not a soundness change. Elaboration is untrusted
(`elab.untrusted`): whichever permission it names, the core checks the
result. What the RFC secures is that a source program with unwritten
entries has one meaning.

Nothing here has been run. The twenty-five examples were put through
`proverb parse` and nothing more, and no proof in them or in this text has
been checked (see Unresolved questions). The number is 0003 because two
open pull requests each hold 0001.

## Motivation

Two halves of one cell are in scope, and a function that reads the cell
through a half is called.

```
fn read_half(p: Ptr<u8>) -> u8
    needs(&PointsTo<u8>(p.addr, 1/2))
{ .. }

fn either(p: Ptr<u8>) -> u8
    needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/2))
{
    read_half(p)                // rejected today: two permissions of the needed type
}
```

The call is rejected, and nothing could go wrong if it were not: two
fractions of one cell agree on the value stored (`mem.frac`), so
`read_half` returns the same byte through either. The rule that rejects it
exists for a different program.

```
fn spend(pool: &Pool, k: u32)
    needs(b: &mut Budget(pool.id), @(b.left >= k))
    gives(@(final(b).left === b.left - k))

spend(&pool, 5);                // which budget pays?
```

Two `Budget`s of one pool may hold different amounts. Here the choice is
the meaning of the call: one budget may cover the five and the other not,
and afterwards a different one is five short. No rule about lookup makes
this call safe to leave unwritten. `perm.state.choose` answers by
accepting it when one `Budget` is in scope and rejecting it when a second
appears.

So one rule covers both programs and fits neither. It is too strict for
the first, and for the second it lets the meaning of a call depend on how
many permissions happen to be in scope. The difference between them is a
property of the two types, and the language does not yet state it.

## Design

### The property

```
interface Fungible: Logical {
    logic fn same(a: &Self, b: &Self) -> @(snap(a) === snap(b));
}
```

A type is `Fungible` when any two values of it that exist at the same time
have the same snapshot (`perm.fungible`). The snapshot of a permission is
everything that can be said of it (`types.logical.snapshot.perm`), so two
such values are the same to every proposition.

The property is about values held together. It does not say that the type
has one value: a `PointsTo` may hold any value over time. It says that two
of them, both in hand, do not differ. Taking both arguments by `&` is what
states "at the same time". The two arguments may be one value, and then
there is nothing to prove.

A permission has the property for one of three reasons.

| Reason | Permissions | How `same` is proved |
|---|---|---|
| The type says everything | `Token<R>(loc, v)`; a struct with no state, as `Uninit<T>(a)`, `UninitRange`, `UninitCells`, `Block(by, a, n)` and `Alive(k)` are | The snapshot is the unit value |
| Two cannot exist together | `PointsTo<T>(a, 1)`, `Range<T>(a, lo, hi, 1)` | Validate-two gives the validity of a join that is not valid |
| Two may exist together, and agree | `PointsTo<T>(a, f)` and `Range<T>(a, lo, hi, f)` at a fraction | Validate-two gives the validity of the join, and a valid join of two fractions has one value |

Proofs have it for a fourth: the logic makes any two proofs of one
proposition the same (`logic.theory`).

For the memory permissions the last two rows are one proof.

```
// a sketch, to be written and checked with std::mem
impl<T: ?Discard> Fungible for PointsTo<T>(a, f) {
    logic fn same(x: &Self, y: &Self) -> @(snap(x) === snap(y)) {
        // Equal values: nothing to show. Different values: the two are
        // different tokens, Validate-two gives valid(join(..)) of their
        // cells, and the heap resource makes that false or the values one.
    }
}
```

No implementation is trusted. Every permission is defined from `Token` in
a library (`perm.define`), and `same` is proved from Validate-two
(`perm.rules.validate-two.borrowed`) and the resource's own `valid`.

`Token`, proof types and tuples of `Fungible` types are `Fungible` with
nothing written (`perm.fungible.builtin`). A logical struct or enum
implements it. A struct whose fields are all `Fungible` derives it by the
existing mechanism (`gen.derive.impl`): the library implements `Fungible`
for `Unit`, `Pair` and `Field`, and gives one `derive impl`. `Either` has
no implementation, so an enum does not derive it.

### What does not have it

| Type | Why |
|---|---|
| `Budget(pool)` | Two budgets of one pool hold different amounts and both are valid |
| A permission that hides an index, as a struct with a logical address field and a token at that address | Two of them are about different things. With the address as a type index it is `Fungible` |
| An enum of which two variants may be held together | The snapshot keeps the tag |
| Logical data: a `Nat`, a `Seq`, a snapshot | Two different ones exist together freely |

Any permission can be made `Fungible` by putting what distinguishes two
values into its type: an opaque identity as an index
(`types.param.perm`, `types.logical.opaque`), created fresh with the
permission.

### Contracts hold only fungible types

Every entry of `needs` and `gives` has a `Fungible` type
(`fn.contract.fungible`). `Fungible` builds on `Logical`, so the one
requirement says two things about the second channel of a function. Its
entries erase, so supplying one changes nothing that runs. And any two
values that could be supplied are the same, so supplying one changes
nothing that can be proved. `fn.contract.only` already keeps runtime
values out; this rule also keeps out logical values that differ.

A permission that is not `Fungible` is an ordinary parameter, as
`fn.contract.ordinary` allows a proof to be, and every caller writes it.

```
fn spend(pool: &Pool, k: u32, b: &mut Budget(pool.id))
    needs(@(b.left >= k))
    gives(@(final(b).left === b.left - k))

spend(&pool, 5, &mut b2);       // the caller says which budget pays
```

An interface that lets a method need an associated permission type bounds
it: `type Needs: Fungible` in `Iterator` and `Pred`, and
`type Token<k>: Fungible` in `Scope`. A `move` closure's `Needs` is a
tuple of the permissions its body borrows, which is `Fungible` when they
are.

### The type of an entry is determined by the signature

The type of every `needs` entry is determined by the function's ordinary
parameters, and the type of every `gives` entry by its ordinary parameters
and results (`fn.contract.determined`). This is a check on the
declaration. No call is looked at, and no call can fail it.

A generic parameter in an entry's type is determined when it also occurs
in the type of an ordinary parameter, in a place it can be read back
from. `r: Ref<k, T>` determines `k` and `T`, and `p: Ptr<T>` determines
`T`. An expression over a parameter, as `p.addr` is, involves no generic
parameter and needs nothing. A parameter that occurs only inside an
associated type or under an operator is not determined, since the
argument's type does not say what it was.

An entry that fails has two repairs, and the second is always open.

| Repair | Example | Lookup |
|---|---|---|
| The entry becomes an ordinary parameter, and its own type determines its indices | `fn read_one<f: Frac>(p: Ptr<u8>, c: &PointsTo<u8>(p.addr, f))` | None: the caller passes the permission |
| The parameter becomes an ordinary logical parameter | `fn read_one(p: Ptr<u8>, f: Frac) needs(&PointsTo<u8>(p.addr, f))` | Kept: the call gives the type |

Both are erased, so neither changes what runs, and an imported C function
keeps C's signature.

```
fn read_one<f: Frac>(p: Ptr<u8>) -> u8
    needs(&PointsTo<u8>(p.addr, f))     // reject: nothing determines f

fn read_one(p: Ptr<u8>, f: Frac) -> u8
    needs(&PointsTo<u8>(p.addr, f))     // accept

needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/4))
read_one(p, 1/2)                // needs PointsTo<u8>(p.addr, 1/2): finds a

fn touch<k: Lifetime>() needs(&Alive(k))    // reject: nothing determines k
fn touch(k: Lifetime) needs(&Alive(k))      // accept
using (j, x) = xs.lend();
using (k, y) = ys.lend();       // Alive(j) and Alive(k) are both in scope
touch(k);                       // Alive(j) is never looked at
```

For `gives`, an entry that fails is one whose signature does not say who
chooses the index, and the repair makes it say.

```
fn make<k: Lifetime>() gives(Alive(k))      // reject: who picks k?
fn make(k: Lifetime) gives(Alive(k))        // the caller picks
fn make() -> (k: Lifetime) gives(Alive(k))  // the function makes it
```

A nested lifetime does not displace the outer one. `Alive(j)` and
`Alive(k)` are different types, and `Fungible` speaks only of two values
of one type.

### Finding the permission

With the type known, an entry that is not written is found by exactly that
type (`fn.contract.find`). Types are compared as now: syntactically, after
evaluation, with no arithmetic.

| In scope | Outcome |
|---|---|
| No permission of the type | Rejected, as now |
| One or more | One is taken |

The same holds at a return (`fn.contract.return`): each `gives` entry is
found in the body's scope by exact type. A body that holds two
permissions of the type gives one back and still has the other to account
for.

This is what makes the justification local. What a call asks for can be
read from the signature and the ordinary arguments. A permission added to
the scope is either of the type needed, and then the same as the others,
or of another type, and then not looked at. So adding one never turns an
accepted call into a rejected one, and changes nothing about a call but
which of several equal permissions it takes. Lookup is an exact match,
with no search for a permission that makes the parameters come out.

`#` is left with two uses: to give a proof that a hole does not find, and
to say which of several equal permissions a call takes. It no longer
fixes a type, since none is open.

### What it costs

The memory primitives are written today with `f`, `lo`, `hi` and `n` left
to the permission found (`mem.trusted`), and `fn.contract.only` offers
that as the way to spare a caller an index. Each of those declarations is
now rejected, and takes what nothing determines as an ordinary parameter.

```
*cell_ref(p, 1)                 // was *cell_ref(p)
free(p, n)                      // was free(p)
range_at(p, i, &r)              // was range_at(p, i)
```

Which repair each primitive takes is F7. The examples give `cell_ref` and
`free` the index, which keeps lookup and is one argument, and that is the
recommendation; for the range primitives the permission is one argument
where the indices are three. `Scope::exit` has a key its `&self` does not
determine and takes it as a parameter, which `using` passes.

The weight falls on code that works with raw memory, and not on code that
uses a container or a reference, whose arguments already determine every
index. An index written this way is an ordinary argument, so it may be any
expression: `cell_ref(p, 1/2)`.

Two things are left to other work and are not part of this RFC: a default
for a parameter, which would spare the 1 in `cell_ref(p, 1)`
([generic-parameter-defaults](../../issues/generic-parameter-defaults.md)),
and what a written generic argument may be
([generic-argument-expressions](../../issues/generic-argument-expressions.md)).
Nothing in this RFC writes a generic argument.

### Which one is taken

Elaboration is deterministic (`elab.deterministic`), and a consumed
permission that has a name can no longer be named, so the choice is fixed
(`fn.contract.find.choice`): the permission with no name that came into
scope last, or, where all have names, the named one that came into scope
last. A permission with no name cannot be asked for later, so taking it
first never takes a permission the programmer goes on to name.

```
needs(a: PointsTo<u8>(p.addr, 1/2), b: PointsTo<u8>(p.addr, 1/2))
stash(p);                       // takes b
stash(p) # (a);                 // accept: a is still here
```

### What is and is not guaranteed

For a call accepted under these rules, with `c` and `d` two permissions in
scope of an entry's type:

- the program that runs is the same whichever is taken, since both erase;
- every proposition about the entry's state is true of `c` exactly when it
  is true of `d`, since `same(&c, &d)` proves the snapshots equal;
- a fact the call gives about `c` becomes that fact about `d` by `same`
  and a `rewrite`.

So the choice changes which name is consumed and nothing else that `same`
cannot restore. And a permission added to the scope changes at most that:
which of several equal permissions a call takes. This is argued here and
not proved; the proof belongs with the Lean reference for elaboration.

One limit is deliberate. The equality is a fact of the logic, and a hole
does not rewrite with an equality (`logic.eq.use`). A proposition known of
`a` is therefore not found for `b` without a call of `same` and a
`rewrite`, or without passing `a` with `#`. Elaboration does not insert
either: nothing is rewritten that the programmer did not ask for. When a
hole fails on the state of a permission that was taken from several, the
diagnostic names the others and both remedies.

### Order of work

No change to the core, its format or the model of the core. In order:
`Fungible` and the library's implementations in `std`; the declaration
check `fn.contract.fungible` in the type checker and its Lean reference;
the declaration check `fn.contract.determined` beside it, with the new
signatures of the memory primitives and of `Scope::exit`;
`fn.contract.find` and `fn.contract.find.choice` in elaboration and its
Lean reference; the diagnostics.
Law members of interfaces are not yet built in the core (the draft RFC on
pull request 44 leaves them out), so generic code cannot call `same`
through a bound until they are. Nothing in this RFC needs it to: lookup
never calls `same`.

## Rules

Proposed text is in `spec/18-proposed-fungible-contracts.md`, a chapter of
its own so that no accepted chapter is edited. It ends with the revisions
to existing rules that acceptance would make.

| Rule | Examples |
|---|---|
| `perm.fungible` | `litmus-packages/perm-fungible/agreeing-state.accept.json`, `litmus-packages/perm-fungible/independent-state.reject.json` |
| `perm.fungible.builtin` | `litmus-packages/perm-fungible/token-proof-tuple.accept.json`, `litmus-packages/perm-fungible/struct-not-declared.reject.json` |
| `fn.contract.fungible` | `litmus-packages/fn-fungible/state-as-parameter.accept.json`, `litmus-packages/fn-fungible/state-in-needs.reject.json`, `litmus-packages/fn-fungible/state-as-result.accept.json`, `litmus-packages/fn-fungible/state-in-gives.reject.json`, `litmus-packages/fn-fungible/associated-bounded.accept.json`, `litmus-packages/fn-fungible/associated-unbounded.reject.json` |
| `fn.contract.determined` | `litmus-packages/fn-determined/fraction-as-parameter.accept.json`, `litmus-packages/fn-determined/permission-as-parameter.accept.json`, `litmus-packages/fn-determined/undetermined-fraction.reject.json`, `litmus-packages/fn-determined/lifetime-as-parameter.accept.json`, `litmus-packages/fn-determined/lifetime-from-reference.accept.json`, `litmus-packages/fn-determined/undetermined-lifetime.reject.json`, `litmus-packages/fn-determined/under-associated-type.reject.json`, `litmus-packages/fn-determined/result-determines.accept.json`, `litmus-packages/fn-determined/undetermined-in-gives.reject.json` |
| `fn.contract.find` | `litmus-packages/fn-find/two-halves.accept.json`, `litmus-packages/fn-find/return-either.accept.json`, `litmus-packages/fn-find/other-fraction.reject.json` |
| `fn.contract.find.choice` | `litmus-packages/fn-find/latest-taken.accept.json`, `litmus-packages/fn-find/taken-then-named.reject.json`, `litmus-packages/fn-find/unnamed-before-named.accept.json` |

The examples are single programs written as package cases. A new file
under `litmus/` adds a line to the recorded results in
`compiler/crates/*/tests/litmus.txt`, and a design pull request may not
change `compiler/`. A package case is parsed and nothing more, which is
all that can be said of these examples today. They move to `litmus/` with
the build work.

Existing examples keep their verdicts and their programs in this pull
request. Acceptance would change eight, each an expectation change for the
owner to approve (F6). The calls are written with the recommended answer
to F7.

- `litmus/fn-contract/perm-ambiguous.reject.prvb` is retired. It expects a
  lookup to fail because two halves are in scope. Its `read_one` leaves
  `f` to the permission found, so the declaration is now rejected instead;
  `litmus-packages/fn-find/two-halves.accept.json` asks its question with
  the fraction given.
- `litmus/ops-using/token-to-helper.reject.prvb`: `fn relay<k: Lifetime>()`
  becomes `fn relay(k: Lifetime)`, and the call `relay(k)`. Verdict and
  error unchanged.
- `litmus/static-mut/static-mut-acquire.accept.prvb` and
  `litmus/static-mut/static-mut-initial-value.reject.prvb`: `*cell_ref(p)`
  becomes `*cell_ref(p, 1)`. Verdicts and error unchanged.
- `litmus/mem-cell/nested-ownership.accept.prvb`: its two reads through a
  half become `cell_ref(p, 1/2)`. Verdict unchanged.
- `litmus/types-logical/snapshot-grants-nothing.reject.prvb`: its
  `cell_ref` gains the fraction. Verdict and error unchanged.
- `litmus/mem-alloc/free-interior.reject.prvb` and
  `litmus/mem-alloc/free-with-empty-block.reject.prvb`: the call of `free`
  gains its size. Verdicts and errors unchanged.

These are every call of `cell_ref` and of the C `free` under `litmus/`,
and the one declaration there with a generic parameter that no ordinary
parameter mentions. No decided example calls a range primitive. No
decided example has an entry that is not `Fungible`: every permission in a
`needs` or `gives` block under `litmus/` is a memory permission, `Block`
or `Alive`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One interface, `Fungible`, in `std::perm`. `Needs` in `Iterator` and `Pred` and `Token<k>` in `Scope` are bounded by it |
| Contracts, logic and proofs | Entries of `needs` and `gives` are `Fungible` and determined by the ordinary parameters and results. That holds of proof entries too: a proposition may not mention a generic parameter that nothing determines. Proof entries are discharged as holes, as now. `same` is a law like any other and is called like one |
| Ownership and permissions | A permission that is not `Fungible` travels as a parameter or a result. `perm.state.choose` is withdrawn. State stays state: `perm.state` and `perm.state.why` are unchanged |
| Erasure and runtime behavior | None. Permissions erased before and erase now |
| Modules, compilation and caching | Whether a type is `Fungible` is read from its implementations, and whether an entry is determined from its own signature; both are checked once, at the declaration. At a call the type looked up follows from the arguments, so lookup is an exact match on a type and unifies nothing against the scope |
| C interoperability | An imported function whose contract leaves an index to the permission found, as `free` does, gains a logical parameter for it. The parameter is erased, so the function keeps C's signature at run time |
| Diagnostics | Four new errors: an entry that is not `Fungible`, at the declaration, saying to pass it as a parameter or result; an associated type without the bound; an entry whose type no ordinary parameter or result determines, at the declaration, naming the parameter and both repairs; a permission named after a lookup took it, pointing at the lookup. A failed lookup names the one exact type it wanted. A failed proposition about a permission taken from several names the others |
| Trust model and Lean model | No new trust: no trusted declaration, and the token rules are used as they are. The core and its model do not change. The Lean references for type checking and elaboration gain the checks, and the claim of "What is and is not guaranteed" is to be proved there |
| Lifetimes | `Alive(k)` is `Fungible`. A function that needs `Alive(k)` takes a reference that carries `k`, or takes `k` as a logical parameter. `Scope::exit` takes the key, and `using` passes it |
| Capabilities (pull request 37) | Root permissions with no parameters and no fields say everything in their type, and join `perm.fungible.builtin` if that record is accepted. A value that is either a permission or a proof is not `Fungible`, since both may be in scope and the snapshot keeps the tag; that choice cannot travel in `needs` |
| Threading (pull request 39) | Its issue `permission-interchangeability` asks this question; this is its third option. Its permissions need implementations, or travel as parameters |

## Alternatives

- **Keep "exactly one".** Nothing to build. The first program of
  Motivation stays rejected, and `spend(&pool, 5)` stays accepted with one
  `Budget` in scope and rejected with two, so that a call's validity
  depends on what else is in scope even for types where the choice
  matters.
- **`Fungible` for lookup only.** A permission that is not `Fungible` may
  still be an entry, and is always passed with `#`. Existing signatures
  such as `spend` keep their shape. The second channel then carries two
  kinds of entry with different rules, and a reader of a signature cannot
  tell which without knowing the type. This is the second option of F2.
- **One value for each type.** Require all of a permission's state in its
  indices. Lookup is then trivially justified, and `perm.state` is
  reversed: a write changes a type, and generic code carries the value as
  an index. `perm.state.why` records why that was left.
- **The call writes the parameter** (A of F3). A declaration may leave a
  parameter undetermined, and a call then writes it, as `cell_ref<1>(p)`,
  or passes the permission with `#`. The type is still known before the
  scope is read. But the error for a missing parameter is at every call
  and not at the one declaration, a logical value has to be written as a
  generic argument, which the grammar does not yet settle, and one
  function has two ways of being told the same thing.
- **A parameter fixed from scope when one type fits** (B of F3). A call
  that leaves `f` open is accepted when every permission in scope that
  could fix it has one type, and rejected when they have several. No
  accepted call is ambiguous, and `cell_ref(p)` stays as short as it is.
  But the type is then chosen because nothing else happened to be in
  scope, which is the justification this RFC replaces for values; a
  permission of another fraction added to the scope breaks calls that
  never mention it; and lookup has to unify against every permission in
  scope.
- **Exactly one permission whenever a parameter is open** (C of F3). The
  rule as it is now, kept for those calls only. It has the same faults and
  also rejects two halves.
- **Agreement across a family.** A read could take a half or a quarter
  alike, since all fractions of a cell agree. It needs a law relating
  different types and a notion of which entries only read, for a case that
  an argument already covers.
- **Elaboration calls `same`** (F5). The equalities become known facts
  wherever a lookup had several candidates. A hole still does not use
  them without a `rewrite`, so the programmer is saved one line and the
  program gains steps that are not written in it.
- **Other names.** `Unique` reads as unique ownership, which is a
  different property and close to `Discard`. `Agree` is the usual name in
  the literature and says little outside it. `Singleton` says the type has
  one value, which is false of `PointsTo`.

## Prior art

Fractional permissions (Boyland, "Checking Interference with Fractional
Permissions", 2003) are the source of the third reason: a share of less
than the whole permits reading only, so all shares see one value. Iris
(Jung et al., "Iris from the ground up", 2018) builds resources from
algebras among which two are exactly the second and third reasons, an
exclusive one whose elements never combine and an agreement one whose
elements combine only when equal; its points-to assertion at a fraction
has the agreement lemma that `same` states for `PointsTo`. Those systems
prove such lemmas and use them by hand in proofs. They have no implicit
arguments to justify.

Lean, whose theory Proverb's logic is, makes proofs of one proposition
definitionally equal, and has a class for types with at most one value.
`Fungible` is weaker than that class: it speaks only of values held
together, which is what lets state stay out of indices.

The declaration rule has two close relatives. Haskell rejects a signature
whose constraint mentions a type variable that the type does not
determine, before any use of it. Rust rejects an implementation with a
type parameter that nothing in its header constrains; on a function it
allows such a parameter and has the caller write it, which is alternative
A.

Languages that resolve implicit arguments by type meet the same question.
Those with type classes or traits require at most one instance for a
type, so the choice cannot matter. Those that search the scope for any
value of the type reject a call when two are found, as Proverb does now.
Verifiers in which permissions are not values, and the proof state holds
them, never choose. Verifiers in which ghost permissions are values have
the programmer pass each one.

Proverb differs in letting permissions be values with names and still
supplying them, and so needs the property stated in the language.

## Unresolved questions

The owner's choices are in
[fungible-contracts](../../issues/fungible-contracts.md), which blocks the
build work. In short, with the recommendation:

| # | Choice | Recommendation |
|---|---|---|
| F1 | The interface, its law and its name | `Fungible: Logical` with `same`, as proposed |
| F2 | Whether every entry must be `Fungible` | Yes; other permissions are parameters |
| F3 | What fixes the type of an entry | The signature alone: ordinary parameters and results, checked at the declaration (D) |
| F4 | Which candidate is taken | No name first, then the last to come into scope |
| F5 | Whether elaboration calls `same` | No |
| F6 | One decided example retired, seven rewritten, and `perm.state.choose` withdrawn | Approve all |
| F7 | Which repair each memory primitive takes | `cell_ref` and `free` take the index; the range primitives take the permission |
| F8 | A type parameter that only a written type argument fixes, in an entry's type | Rejected like any other, for now |
| F9 | An entry whose type mentions the state of an earlier entry | Allowed, entries taken in order; the proposed text does not yet say so |

Acceptance criteria: each rule's examples have the verdicts given once
moved to `litmus/`; the eight existing examples are changed as listed
under Rules; the standard library's
implementations for the memory permissions and `Alive` are checked, with
no trusted declaration added.

Limits of what has been verified:

- The twenty-five examples parse with `proverb parse`. None was resolved, type
  checked or elaborated, and no stage can check a law yet.
- The proofs in `agreeing-state` and the sketch for `PointsTo` are written
  on paper. Whether a hole closes each step as written is not known.
- That the memory permissions and `Alive` have checked implementations
  rests on `perm.define`; `std::mem` and `std::lifetime` do not yet
  declare them.
- That a struct of permissions with dependent fields derives `Fungible`
  through its shape has not been tried.
- The claim of "What is and is not guaranteed" is argued, not proved.
- No fresh-session adversarial review has been done; the RFC stays `draft`
  until one is.

Verification of the build: the examples as litmus programs on every
stage; each new check weakened in turn to see its rejected examples
accepted; the type checker and elaboration compared with their Lean
references on generated programs that put several permissions of one type
in scope.

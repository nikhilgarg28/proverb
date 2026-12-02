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
3. that a call then takes a permission of the needed type however many
   are in scope, and is rejected only when none matches or the matches
   are of more than one type.

It would change accepted rules. "Exactly one must match" goes from
`fn.contract.discharge`, `fn.contract.return`, `perm.find` and
`elab.perm-search`. `perm.state.choose` is withdrawn, and its `Budget`
becomes a parameter. The decided example
`litmus/fn-contract/perm-ambiguous.reject.prvb` loses the error it
expects and is retired. The associated permission types `Needs` and
`Token<k>` gain a bound. Accepting the RFC authorizes those revisions and
the build work in the type checker and in elaboration. The core does not
change.

This is not a soundness change. Elaboration is untrusted
(`elab.untrusted`): whichever permission it names, the core checks the
result. What the RFC secures is that a source program with unwritten
entries has one meaning.

Nothing here has been run. The sixteen examples were put through
`proverb parse` and nothing more, and no proof in them or in this text has
been checked (see Unresolved questions). The number is 0003 because two
open pull requests each hold 0001.

## Motivation

Two halves of one cell are in scope, and a function that reads the cell is
called.

```
fn read_one(p: Ptr<u8>) -> u8
    needs(&PointsTo<u8>(p.addr, f))
{ cell_ref(p) }

fn either(p: Ptr<u8>) -> u8
    needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/2))
{
    read_one(p)                 // rejected today: two permissions of the needed type
}
```

The call is rejected, and nothing could go wrong if it were not: two
fractions of one cell agree on the value stored (`mem.frac`), so
`read_one` returns the same byte through either. The rule that rejects it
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

### Finding a permission

For an entry that is not written, the candidates are the permissions in
scope whose type is the entry's type for some values of the parameters not
yet fixed (`fn.contract.find`). A parameter is fixed by an argument, by a
written type argument or by an earlier entry. Types are compared as now:
syntactically, after evaluation, with no arithmetic.

| Candidates | Outcome |
|---|---|
| None | Rejected, as now |
| One or more, all of one type | One is taken, and the open parameters take their values from its type |
| Of more than one type | Rejected. The caller passes one with `#` or writes the parameters |

```
needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/2))
read_one(p)                     // accept: one type, f is 1/2

needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/4))
read_one(p)                     // reject: f could be 1/2 or 1/4
read_one(p) # (&a)              // accept

fn touch<k: Lifetime>() needs(&Alive(k)) { }
using (j, x) = xs.lend();
using (k, y) = ys.lend();       // Alive(j) and Alive(k) are both in scope
touch();                        // reject: two lifetimes match
touch<k>();                     // accept
```

A nested lifetime does not displace the outer one. `Alive(j)` and
`Alive(k)` are different types, and `Fungible` speaks only of two values
of one type. Where an argument fixes the lifetime, as a `Ref<k, T>` does
for `Ref::get`, one type is needed and the other is not a candidate.

The third row is where `Fungible` does not help: candidates of different
types are different things, and choosing between them is choosing what the
call means. The memory primitives fix `f`, `lo`, `hi` and `n` from the
permission found (`mem.trusted`), so forbidding that would have every
`cell_ref` name its fraction. The rule proposed keeps it and rejects the
call only when the scope really offers two answers. Adding a permission of
another type in the family can therefore turn an accepted call into a
rejected one. It cannot silently change what an accepted call means.

### Which one is taken

Elaboration is deterministic (`elab.deterministic`), and a consumed
permission that has a name can no longer be named, so the choice is fixed
(`fn.contract.find.choice`): the candidate with no name that came into
scope last, or, where all have names, the named one that came into scope
last. A permission with no name cannot be asked for later, so taking it
first never takes a permission the programmer goes on to name.

```
needs(a: PointsTo<u8>(p.addr, 1/2), b: PointsTo<u8>(p.addr, 1/2))
stash(p);                       // takes b
stash(p) # (a);                 // accept: a is still here
```

### What is and is not guaranteed

For a call accepted under these rules, with `c` and `d` two candidates of
one entry:

- the program that runs is the same whichever is taken, since both erase;
- every proposition about the entry's state is true of `c` exactly when it
  is true of `d`, since `same(&c, &d)` proves the snapshots equal;
- a fact the call gives about `c` becomes that fact about `d` by `same`
  and a `rewrite`.

So the choice changes which name is consumed and nothing else that `same`
cannot restore. This is argued here and not proved; the proof belongs with
the Lean reference for elaboration.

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
`fn.contract.find` and `fn.contract.find.choice` in elaboration and its
Lean reference; the diagnostics. Law members of interfaces are not yet
built in the core (the draft RFC on pull request 44 leaves them out), so
generic code cannot call `same` through a bound until they are. Nothing in
this RFC needs it to: lookup never calls `same`.

## Rules

Proposed text is in `spec/18-proposed-fungible-contracts.md`, a chapter of
its own so that no accepted chapter is edited. It ends with the revisions
to existing rules that acceptance would make.

| Rule | Examples |
|---|---|
| `perm.fungible` | `litmus-packages/perm-fungible/agreeing-state.accept.json`, `litmus-packages/perm-fungible/independent-state.reject.json` |
| `perm.fungible.builtin` | `litmus-packages/perm-fungible/token-proof-tuple.accept.json`, `litmus-packages/perm-fungible/struct-not-declared.reject.json` |
| `fn.contract.fungible` | `litmus-packages/fn-fungible/state-as-parameter.accept.json`, `litmus-packages/fn-fungible/state-in-needs.reject.json`, `litmus-packages/fn-fungible/associated-bounded.accept.json`, `litmus-packages/fn-fungible/associated-unbounded.reject.json` |
| `fn.contract.find` | `litmus-packages/fn-find/two-halves.accept.json`, `litmus-packages/fn-find/two-fractions.reject.json`, `litmus-packages/fn-find/two-fractions-named.accept.json`, `litmus-packages/fn-find/two-lifetimes.reject.json`, `litmus-packages/fn-find/two-lifetimes-written.accept.json` |
| `fn.contract.find.choice` | `litmus-packages/fn-find/latest-taken.accept.json`, `litmus-packages/fn-find/taken-then-named.reject.json`, `litmus-packages/fn-find/unnamed-before-named.accept.json` |

The examples are single programs written as package cases. A new file
under `litmus/` adds a line to the recorded results in
`compiler/crates/*/tests/litmus.txt`, and a design pull request may not
change `compiler/`. A package case is parsed and nothing more, which is
all that can be said of these examples today. They move to `litmus/` with
the build work.

Existing examples keep their verdicts in this pull request. On acceptance
`litmus/fn-contract/perm-ambiguous.reject.prvb` is retired. The lookup it
expects to fail succeeds, and what is left of it is rejected for another
reason: it holds two halves by value and consumes neither.
`litmus-packages/fn-find/two-halves.accept.json` asks its question with
borrowed halves and takes its place. That is an expectation change for the
owner to approve (F6). No other decided example has an entry that is not `Fungible`: every
permission in a `needs` or `gives` block under `litmus/` is a memory
permission, `Block` or `Alive`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One interface, `Fungible`, in `std::perm`. `Needs` in `Iterator` and `Pred` and `Token<k>` in `Scope` are bounded by it |
| Contracts, logic and proofs | Entries of `needs` and `gives` are `Fungible`. Proof entries are discharged as holes, as now. `same` is a law like any other and is called like one |
| Ownership and permissions | A permission that is not `Fungible` travels as a parameter or a result. `perm.state.choose` is withdrawn. State stays state: `perm.state` and `perm.state.why` are unchanged |
| Erasure and runtime behavior | None. Permissions erased before and erase now |
| Modules, compilation and caching | Whether a type is `Fungible` is read from its implementations, which are signatures. Lookup compares one more thing per call, the types of the candidates |
| C interoperability | None. An extern function's contract entries are permissions and proofs already |
| Diagnostics | Four new errors: an entry that is not `Fungible`, at the declaration, saying to pass it as a parameter; an associated type without the bound; candidates of more than one type, listing them; a permission named after a lookup took it, pointing at the lookup. A failed proposition about a permission taken from several names the others |
| Trust model and Lean model | No new trust: no trusted declaration, and the token rules are used as they are. The core and its model do not change. The Lean references for type checking and elaboration gain the two checks, and the claim of "What is and is not guaranteed" is to be proved there |
| Lifetimes | `Alive(k)` is `Fungible`. Lifetimes that are both alive are different types, so a lifetime no argument fixes is written when two are in scope |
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
- **No parameter fixed from scope** (A of F3). The needed type is known
  before the scope is read, and adding a permission never changes a
  lookup. Every call of `cell_ref`, `range_at` and `free` writes its
  fraction, bounds or size.
- **Agreement across a family.** A read could take a half or a quarter
  alike, since all fractions of a cell agree. It needs a law relating
  different types and a notion of which entries only read, for a case that
  `#` already covers.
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
| F3 | A parameter fixed from scope when several permissions match | Accepted when all matches have one type (B) |
| F4 | Which candidate is taken | No name first, then the last to come into scope |
| F5 | Whether elaboration calls `same` | No |
| F6 | The decided example that is retired, and `perm.state.choose` withdrawn | Approve both |

Acceptance criteria: each rule's examples have the verdicts given once
moved to `litmus/`; `perm-ambiguous` is retired; the standard library's
implementations for the memory permissions and `Alive` are checked, with
no trusted declaration added.

Limits of what has been verified:

- The sixteen examples parse with `proverb parse`. None was resolved, type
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

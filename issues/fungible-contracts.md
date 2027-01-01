# Choices for contracts: fungible entries and capabilities

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0003 on 2026-12-08, after the F23 audit and a fresh review, with every review question answered as the log says
- **Blocks:** permission lookup in elaboration (`elab.perm-search`); the threading proposal of pull request 39, which rests on calls taking permissions from scope; the contracts of `abort`, `assert`, the integer operators and the containers in `std`; what an entry may need
- **Rules:** `fn.contract.only`, `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `perm.state.choose`, `elab.perm-search`, `mem.trusted`, `ops.using`, `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.determined`, `fn.contract.determined.gives`, `fn.contract.find`, `fn.contract.find.choice`, `overview.rule.signatures`, `ops.split`, `ops.abort`, `ops.assert`, `ops.int.convert`, `mem.containers.sys`, `static.mut.acquire`, `trust.import.all-trusted`, `perm.root`, `fn.entry.roots`, `ops.abort.authority`, `ops.no-test`, `ops.as.value`, `ops.assurance`, `mem.alloc.heap`, `static.mut.globals`, `trust.import.roots`

## Question

[RFC 0003](../design/rfcs/0003-fungible-contracts.md) requires
`Fungible` for every `needs` and `gives` entry and determines each
entry's type before consulting scope. The same channel carries authority
for abort, system allocation and acquiring global mutable state. The
initial grant is limited to the selected executable `main`. The second
part also proposes proved bare arithmetic, explicit runtime tests and
allocator-taking containers. The table records the live choices. The
log keeps the earlier proposals and decisions.

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | Is there an interface `Fungible`, built on `Logical`, whose law `same` says two values that exist together have one snapshot? | As proposed. Or the stronger property that a type has one value, which puts all state back into indices and reverses `perm.state`. Or another name: `Unique`, `Agree` | As proposed |
| F2 | Must every entry of `needs` and `gives` be `Fungible`? | Yes: any other permission is an ordinary parameter or result. Or only for lookup: another permission may be an entry, and is then always passed with `#` | Yes |
| F3 | What may fix an entry type? | Ordinary argument types, written generic arguments, passed entries or declared defaults fix generic arguments before lookup. An actual named result may determine an output entry (F9). | Scope and expected-result inference are excluded |
| F4 | Of several candidates of one type, which is taken? | The one with no name that came into scope last, else the named one that came into scope last. Or the last, named or not. Or the first | The first of these |
| F5 | Does elaboration call `same` where a lookup had several candidates, so that the equalities are known facts? | No: the programmer calls `same`, or passes a permission with `#`. Or yes | No |
| F6 | Accepting the RFC retires one decided example, rewrites calls in six and withdraws one rule. Are all approved? | The seven examples as the RFC lists them under Rules, and `perm.state.choose` withdrawn with `Budget` passed as a parameter. Or keep them, which means C for F3 and "only for lookup" for F2 | Approve all |
| F7 | Under D the indices that the memory primitives leave to the permission found are explicit, and a call must fix them. How does each primitive have them written? | The declarations stand, and a call writes a generic argument, `cell_ref<1>(p)`, or passes the permission, `range_at(p, i) # (&r)`. Or `cell_ref(p, f)` and `free(p, n)` take the index as an ordinary parameter and the range primitives take the permission. Or every primitive takes the permission as a parameter | The first, decided by the owner: fewer changes are better |
| F8 | A generic parameter, logical or type, that no ordinary parameter mentions is fixed by a written generic argument, as in `size_of<T>()`. May it occur in an entry's type? | Yes, as an explicit parameter: a call fixes it with a generic argument or with an entry it passes with `#`, or leaves it to a declared default; a permission found in scope and an expected type never fix it. Or yes, fixed by a generic argument or a default only. Or yes for a type parameter only. Or no: every parameter in an entry is determined by an ordinary parameter, and a declaration that fails is rejected | The first, at the owner's direction |
| F9 | May an entry's type mention an earlier entry, as a range whose bound is a field of one, and may a `gives` entry mention the `needs` entries? | Yes, with entries taken in order; an earlier entry's state is the same whichever permission is taken (`fn.contract.determined.gives`). Or no | Yes, at the owner's direction |
| F10 | Where can the build grant root authority? | The selected executable `main` lists the roots it receives. An ordinary call discharges its contract. | A separately designated foreign entry is deferred |
| F11 | How are the initial roots defined? | The specification declares the built-in permission types `Abort`, `Heap` and `Globals`. | Use the closed set |
| F12 | Does `abort` take `&Abort`, in the core as in the library, and `assert` with it? | Yes. Or `abort` stays free | Yes |
| F13 | Does any built-in operation test at run time? | No: arithmetic, the compound assignments, a narrowing `as` and signed `MIN / -1` are proved, and a test is written. Or they stay tested and need `&Abort`. Or the enclosing signature chooses, tested where it lists `Abort`. Or the scope chooses, proved where the bound is a known fact | No |
| F14 | How is a test written, and how does one function serve a caller with a proof and a caller without? | `Assurance`, a library interface with `Proved` and `Asserted`, named as a type argument, the bound a proof of `A::exempt() \|\| p`, and an `Asserted` caller stating `Asserted::exempt()` once with a lemma. Or the bound as an associated proof type with `intro` and `weaken`, which asks nothing of an `Asserted` caller. Or the assurance as an ordinary argument. Or two functions | The first, at the owner's direction |
| F15 | What does `as` convert? | Integer types and `char` to `u32`, never changing a value, with no obligation where every source value fits and a proof otherwise; not bound to an interface. Or an interface a program implements | The first |
| F16 | How are containers given memory? | One family, each taking its allocator at every call; `Allocator` has an associated permission `Needs`, and that of `System` is `Heap`; no container has `Drop`. Or `System` holds `Heap` by value and `Allocator` has no `Needs`. Or the everyday containers stay bound to the system allocator and keep `Drop` | The first, at the owner's direction; its cost is cleanup |
| F17 | Is there a `Host` root? | The current proposal covers abort, allocation and global mutable state. | Defer `Host` until a concrete host API needs it |
| F18 | May a root permission be stored in a field? | Yes, as `perm.fields` says, with guarantees stated over reach. Or a class of types is barred from holding one | Yes |
| F19 | Does `acquire` of a `static mut` need `&Globals`? | Yes, as a gate on acquisition. Or `acquire` stays free | Yes |
| F20 | Does a trusted import list the root of each operation it performs? | Yes. Or its contract says nothing of authority | Yes |
| F21 | Does `debug` stay ambient? | Yes, as a named diagnostic exception. Or it needs a root | Yes |
| F22 | Do ordinary defined C entries and callbacks receive roots? | Existing C entry and callback eligibility remain in effect. | Follow `trust.abi.definition` and `fn.pointer.from` |
| F23 | Which decided examples change and are those changes approved? | The [refreshed static inventory](assurance-arithmetic.md) identifies candidates. Check them against the new proof and authority path and list the actual changes. | Review before the operator switch |
| F24 | In a development build, does a function generic in its assurance keep its test when given `Proved`? | Yes: one copy with a dictionary, and a test that cannot fire. Or such functions are specialized in development builds too | Yes |
| F25 | Is `()` both a logical and a runtime type? | Yes, said in `types.logical`; it has one value and no size. Or a named empty permission, with the existing uses of `()` changed to it | Yes |

## Least committal choice

None is made. No accepted rule's text is changed, no decided example is
touched and nothing is implemented. The proposed examples are written for
the recommended options; a different choice for F2, F3, F4 or F7 changes
them before the RFC is marked proposed.

## Log

### 2026-12-01, RFC 0003 drafted

Raised with the RFC, at the owner's request for a proposal and a pull
request.

In the conversation that led to it the owner said that `needs` and `gives`
should hold only types that are both logical, so that they erase, and
fungible, so that any value of the type may be passed; agreed that the
interface builds on `Logical`; and preferred the name `Fungible` to
`Agree`, `Unique`, `Singleton` and `Identical`. These are the recommended
options of F1 and F2. They are decided when the owner decides this issue.

The threading review raised the same question as
`permission-interchangeability`, an issue on pull request 39's branch.
This RFC is its third option. Whichever of the two is merged second closes
or links the other.

The examples are package cases under `litmus-packages/` and not files
under `litmus/`, because a new file under `litmus/` changes the recorded
results in `compiler/crates/*/tests/litmus.txt`, which a design pull
request may not change. Pull request 39's `design-litmus-registration`
describes the gap. The cases move to `litmus/` with the build work.

### 2026-12-01, RFC 0003 revised

The first draft recommended B for F3. The owner asked whether that
defeated the point of the proposal, and then asked for A: the type of an
entry is fixed before the scope is read. The RFC, the proposed rules and the
examples now state A, with a new rule `fn.contract.fixed`. A makes four
more decided examples change a call, listed in the RFC, and raises F7.

The owner also asked that `gives` be treated as `needs` is: every entry
`Fungible`, and found at a return without being named. Both were already
proposed (`fn.contract.fungible`, and `fn.contract.find` in place of
"exactly one" in `fn.contract.return`); three examples for `gives` were
added.

### 2026-12-01, the expression question moved out

How an index that is an expression is written as a generic argument was F7
of the revision above. At the owner's request it is tracked on its own, as
[generic-argument-expressions](generic-argument-expressions.md), and does
not block this RFC. F7 is now the owner's next question: whether 1 can be
the fraction `cell_ref` uses when none is written.

### 2026-12-01, the full fraction is written

The owner decided what was F7: a read of a wholly owned cell writes its
fraction, `*cell_ref<1>(p)`, and the library is not changed for it. An
example with a written 1 was added. Defaults for generic parameters, which
would spare the 1, are to come later and are tracked as
[generic-parameter-defaults](generic-parameter-defaults.md). The owner
asked that both that and the expression question stay out of RFC 0003. F1
to F6 remain.

### 2026-12-01, the type of an entry is read from the signature

The owner proposed a stronger form of F3: the type of an entry should be
derivable from the function's signature without looking at a call, so a
`needs` or `gives` entry whose type the ordinary parameters and results do
not determine is disallowed, and what is not determined moves into the
ordinary inputs and outputs. The owner asked for the pull request to be
brought up to that discussion. The RFC, the proposed rules and the
examples now state it as D: `fn.contract.determined` replaces
`fn.contract.fixed`, and no example writes a generic argument, so the
written 1 of the entry above is now an ordinary argument, `cell_ref(p,
1)`.

D rejects the declarations of `cell_ref`, the range primitives, `free` and
`Scope::exit` as they stand, and changes eight decided examples where A
changed five. It raises F7, F8 and F9, which the owner has not answered;
the examples follow the recommended option of each.

### 2026-12-02, the capability proposal folded in

The owner asked that this pull request take in the capability proposal of
pull request 37 and become a single proposal about `needs` and `gives`.
The RFC, the proposed rules and the examples now have a second part, with
nine more rules and thirty more package cases, and F10 to F25.

In the conversations that led to it the owner said: an entry declaring
what it needs, and being given the language's permissions that way, is
right (F10); storing a capability is acceptable (F18); the operating
system has two levels, subsystems and bundles (F17); every built-in
operation should be proved, with arithmetic and `as` written as the
proved form and a test always written, so that the compiler has no special
case for a tested form (F13); the names are `Assurance`, `Asserted` and
`Proved` (F14); `as` rejects a pair of types outside its set, converts
directly where every value fits and otherwise means the proved narrowing
(F15); and every collection takes its allocator, with no separate
allocator-taking family (F16). The owner was content with `()` either way
(F25). These are the recommended options, and are decided when the owner
decides this issue.

Three things in the second part are the writer's and not the owner's. The
bound is written `A::exempt() || p`, a proposition, where the discussion
had an associated proof type; that form needs no associated type that
takes a proposition, and lets `linear` carry a bound through a generic
function. The assurance is an ordinary argument, where the discussion had
a type argument, because `fn.contract.determined` with the recommended F8
rejects the other. And `System` is made from `Heap` and holds it, since
with one family the allocator argument already says where memory comes
from.

F11, F12, F19 to F22 and F24 carry over the recommendations of pull
request 37 as it stood after its review. F23 is new: the decided examples
the second part changes have been counted and not read.

### 2026-12-02, the owner on type arguments and on `Heap`

The owner was not content with an assurance passed as an ordinary
argument, and asked for a rule that still fixes each entry's type from the
call. The rule proposed, and agreed to, is F8's other answer made strict:
a type parameter in an entry's type that no ordinary parameter determines
is explicit, written at every call and never inferred. A logical parameter
is treated as before. `fn.contract.determined`, the RFC and the examples
now say so. The example `under-associated-type`, which expected a
declaration to be rejected, is replaced by `type-parameter-written` and
`type-parameter-not-written`, which accept the declaration and reject the
call that leaves the type out.

The owner agreed to three things with it. The assurance is a type
argument: `a.add<Asserted>(b)`, and `a + b` is `a.add<Proved>(b)`. A
caller that asserts states `Asserted::exempt()` once with a lemma, in
preference to the associated proof type. And `Allocator` keeps an
associated permission `Needs`, with `System` of no size and its `Needs`
being `Heap`. The owner asked what holding `Heap` in `System` bought and
whether `Needs` should stay on the interface for other allocators; holding
a root by value does not compose, since a second holder has nothing to
hold. This reverses the writer's choice recorded in the entry above. That
a runtime holds `Host` by value has the same fault and is left as it is,
noted in the RFC.

### 2026-12-02, one rule for both kinds of parameter

The owner asked why a logical parameter was treated differently from a
type parameter, and on hearing that the difference was one of convenience
and not of meaning, asked for one rule. `fn.contract.determined` now says
that a generic parameter of either kind in an entry's type is determined
by an ordinary parameter or is explicit. The declarations that the
earlier text rejected, `fn read_one<f: Frac>(p: Ptr<u8>)` and
`fn touch<k: Lifetime>()`, are accepted, and a call writes `f` or `k`.
The three examples that expected those declarations to be rejected
(`undetermined-fraction`, `undetermined-lifetime`, `undetermined-in-gives`)
are replaced by examples that accept the written call and reject the call
that leaves the parameter out.

The owner added two things. A parameter that is not written and has a
default is taken to be the default, unless the call states otherwise; the
rule says so, and which parameters may declare a default stays with
[generic-parameter-defaults](generic-parameter-defaults.md). And a `gives`
entry may draw on the `needs` entries as well as on parameters and
results; this is the new rule `fn.contract.determined.gives`, which also
answers F9 as recommended.

Two readings here are the writer's. A permission passed with `#` still
fixes no parameter: the same permission taken as an ordinary parameter
does that already. And F7 keeps its recommendation, ordinary parameters
for the memory primitives, since the uniform rule permits the generic form
and the ordinary one takes any expression today.

### 2026-12-02, a passed entry fixes a parameter

The entry above records, as the writer's reading, that a permission
passed with `#` fixes no parameter. The owner disagreed: an entry the
caller passes explicitly should discharge the obligation, and a generic
parameter should be derivable from it. `fn.contract.determined` now says
that a call fixes an explicit parameter with a generic argument or with a
passed entry whose type shows it, that the two must agree where both are
given, and that only what the call does not write, a permission found in
scope or an expected type, is never used. Two examples were added,
`entry-passed` and `entry-passed-disagrees`.

This applies to an entry a call passes. At a return the function's
parameters are already fixed, so a `gives` entry that the body gives
explicitly has nothing to fix. With it the declarations of the memory
primitives could stand as they are; F7 now lists that option and keeps
its earlier recommendation for the owner to revisit.

### 2026-12-02, F7 decided; the design locked; the build to start

The owner decided F7: the declarations of the memory primitives stand,
and a call writes a generic argument or passes the permission, because
fewer changes are better. `Scope::exit` is treated the same way. Five
decided examples change where eight did; three that pass their permission
with `#` are untouched. Four package cases that called a primitive with an
ordinary index now write a generic argument or pass the permission.

The owner said the proposal is to be considered locked, asked for the
build to start in a separate pull request, and said the RFC will be marked
accepted once the implementation is trusted, the two then landing one
after the other. The RFC's status is left `draft`: no fresh-session
adversarial review has been done, and F23, the reading of the decided
examples that the second part changes, is still owed. The build pull
request is stacked on this one and says that it implements rules that are
not yet accepted.

### 2026-12-06, owner reconciles contracts with generic scopes

The owner retained `Fungible` and type determination before lookup for
both contract channels. A normal call can use a full positional `#` list
or pass a named subset. Named output binding can likewise leave the other
outputs unnamed. A checked `()` argument retains its contract slot. An
exclusive tuple requirement uses an actual tuple place of that type and
counts as one argument. Associated authority lists and variadic contracts
are deferred. Implicit scope hooks use the same deterministic lookup as
ordinary calls for eligible fungible permissions. The pinned token is
passed separately.

The owner accepted the initial grant at the selected `main` and the
current C callback boundary. The first three roots are `Abort`, `Heap` and
`Globals`. A separately designated foreign entry and `Host` are later work.
Earlier draft fixtures that assumed ambient foreign-entry grants or `Host`
were replaced by cases at the narrowed boundary. The source for unit
arguments of generated calls is tracked in
[contract-unit-at-generated-calls](contract-unit-at-generated-calls.md).

The six milestones were placed before the previous library ranking in
[compiler foundations](compiler-foundations.md). This reconciliation
keeps the F23 audit and adversarial review outstanding until they run.

### 2026-12-06, owner confirms omitted unit

The call can supply an omitted unit entry without a local unit value in
scope. Scope hooks and bare proved operators use this ordinary contract
rule. The checked argument and positional arity are retained. The
[generated-call issue](contract-unit-at-generated-calls.md) records the
decision.


### 2026-12-06, F6 fixture migration review

Rechecked the current primitive calls. The existing selector inside
`nested-ownership` belongs on `cell_ref`, and the snapshot rejection
should supply the fraction so it still reaches the authority error.
The migration now has one retirement and six rewrites. Their paths and
changes are listed under Rules in RFC 0003. Submission of the draft
leaves all decided fixtures intact.

### 2026-12-08, fresh-session adversarial review

A review in a separate session read the RFC, chapter 18, its examples,
the linked issues and the accepted chapters it revises. It found three
blockers, eight should-fix items and four nits.

Fixed on the branch: the revision table names `mem.alloc.trait` (not
`mem.alloc.interface`), adds `mem.containers` (`VecIn` spelled `Vec`),
`ops.int.div` and the end of "no checked variants" in `ops.assert`, says
that `abort!()` is a call of `abort` whose `&Abort` is found as any
`needs` entry is, and drops the row for "entry obligations of the
executable launcher", which no accepted rule defines. The entry examples
moved to `src/main.prvb`, so `main` is the selected entry, and two
rejected examples were added (a root listed twice, a borrowed root). Two
fungible examples passed `&a` where `a: &T` and now pass `a`. The
monotonicity claim is limited to the permission step. The F23 reading
gained the missed `Vec<T>` users, the schematic `Set`/`String` users and
the retirement of `perm-ambiguous`. Nits corrected: six rewrites, not
four; roots are `Discard`; this review is recorded.

Answered without change: `extern-cannot-request-root` cites
`trust.abi.definition` as the rule `fn.entry.roots` defers to.
`trust.import.roots` counts only the operation the import performs; what
it does inside the host is part of that operation (`perm.root`).
`perm.fungible.same.kind`'s purity branch stays untestable until purity
is designed, as the RFC's open questions say.

Put to the owner: whether a trusted import may give a root it was not
given; whether `Abort` covers every ending other than returning from the
entry, `exit` included; whether a generated test entry is a grant point;
how `Termination::report` obtains `Abort`; that an operator lowers to a
proved core primitive with the meaning of `add<Proved>`; and whether
agreement of indices in `fn.contract.determined` is a proof obligation.

### 2026-12-08, owner, answers to the review

The owner agreed with the recommendations on five of the six questions:
`Abort` covers every ending other than returning from the entry, C
`exit` and `_exit` and an ending signal included; a generated test entry
is a grant point as `main` is; `Termination::report` needs `&Abort`, which
the harness passes; an operator means what its `Proved` method means but
lowers to a proved core primitive with no dictionary and no branch; and
agreement of indices in `fn.contract.determined` is an obligation
discharged as a hole. The revisions of `test.permissions`,
`test.termination` and `builtin.assert` (its fatal diagnostic is part of
`abort`) are added to the table. Still open: whether a trusted import may
give a root it was not given.

### 2026-12-08, owner, trusted imports and roots

The owner agreed that a trusted import may not give a root, or a value of
a type that holds one, unless its `needs` block takes that root by value.
Added as `trust.import.roots.give`, checked on the declaration, with one
accepted and two rejected package examples. All six questions from the
review are settled.

### 2026-12-08, owner, acceptance

The owner accepted RFC 0003. Before accepting, the owner agreed that the
guarantee "does not end the process" holds up to exhausting the stack, as
it does up to `debug`, and that further roots for the host (`Stdio`, `Fs`,
`Net`, `Env`, `Clock`, `Random`, `Process`, `Threads` later, and a
catch-all `Host`), with `Heap` widened to all memory from the operating
system, follow in a separate RFC that extends `perm.root`. The decided
examples change as the F23 audit lists when the build lands.


### 2026-12-24 06:12Z, owner, on expected types

What `fn.contract.determined` is to exclude is the caller's scope: the
permissions and proofs in scope never fix an entry's type. A parameter that
inference fixes from something the program has written, such as the type a
result must have, is fine. The rule's "and not from an expected type", and the
same part of F3 and F8 above, said more than that.
[RFC 0111](../design/rfcs/0111-repr-and-transmute.md) proposes the corrected text.

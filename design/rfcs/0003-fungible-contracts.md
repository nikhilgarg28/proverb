# RFC 0003: Contracts, fungibility and capabilities

- **Status:** accepted
- **Issue:** issues/fungible-contracts.md
- **Supersedes:** none

## Summary

A function has two channels: its ordinary parameters and results, and its
`needs` and `gives` blocks. This RFC gives the second one a single account
in two parts. The first says what an entry may be. The second uses the
channel to carry authority, so that what a function may do to the world is
read from its inputs.

**What an entry may be.** A call may leave the entries of a `needs` block
unwritten, and the checker supplies them. For a proof this has a simple
justification: any two proofs of one proposition are the same, so it
cannot matter which is supplied. For a permission there is none. Two
permissions of one type may differ, so today a call is rejected unless
exactly one permission of the needed type is in scope
(`fn.contract.discharge`, `perm.find`, `elab.perm-search`). The RFC gives
permissions the justification proofs have. It proposes:

1. an interface `Fungible`, for logical types of which any two values that
   exist at the same time have the same snapshot, with a law that an
   implementation proves;
2. that every entry of `needs` and `gives` has a `Fungible` type, so that
   a permission of any other type is an ordinary parameter or result;
3. that the type of every entry is determined by what a call writes and
   never by the scope: a generic parameter in an entry's type is either
   determined by an ordinary parameter, or explicit, which means the call
   fixes it, with a generic argument or an entry it passes, or it takes a
   declared default;
4. that a call or a return then takes a permission of exactly that type,
   however many are in scope, and is rejected only when there is none.

Together 2 and 3 make the second channel of a function a consequence of
the first: given the function and what a call writes, the type of every
unwritten entry is fixed, and any two values of that type are the same.

**What the channel carries.** `overview.rule.signatures` says there are no
ambient capabilities. Today any function may stop the process, make a
system allocator, import and call a system call and acquire a `static
mut`, with nothing in its signature. The RFC proposes:

5. three root permission types, `Abort`, `Heap` and `Globals`, granted only
   at the entry to an executable's `main`;
6. that `abort` takes `&Abort`, in the core as in the library;
7. that no built-in operation tests at run time: arithmetic and a
   narrowing `as` are proved, and a test is always written, as an `assert`
   or through a library interface `Assurance` whose implementations
   `Proved` and `Asserted` a call names as a type argument;
8. that `as` converts between integer types or from `char` to `u32`,
   preserving the value;
9. one family of containers, each taking its allocator at every call, with
   the system allocator needing `&Heap`;
10. that `acquire` needs `&Globals` and a trusted import lists the roots
    corresponding to the operations it performs.

The second part rests on the first. A root permission is the plainest
entry 2 and 3 admit, and an assurance is an explicit parameter in the
sense of 3.

It would change accepted rules. From the first part: "exactly one must
match" goes from `fn.contract.discharge`, `fn.contract.return`,
`perm.find` and `elab.perm-search`. `perm.state.choose` is withdrawn, and
its `Budget` becomes a parameter. The memory primitives that leave `f`,
`lo`, `hi` and `n` to the permission found (`mem.trusted`), and
`Scope::exit`, keep their declarations, and each call fixes them with a
generic argument or by passing the permission. One decided example is
retired and six have a call rewritten; they are listed under Rules. The associated permission types `Needs` and `Token<k>` gain a
bound. From the second part: the checked column of `ops.split` joins the
proved column, which reverses the decision that arithmetic is checked at
run time; `ops.checked.elide`, `compile.overflow` and `mem.containers.sys`
are withdrawn; `abort`, `assert` and `acquire` gain a root in their
contracts; an entry may have a `needs` block; and the checked primitives
leave the core. The decided examples the second part touches have been
read one by one, and what changes in each is listed (F23).

Accepting the RFC authorizes those revisions and the build work: in the
type checker and elaboration for the first part, and for the second also
in the core, its model and the standard library.

The first part is not a soundness change. Elaboration is untrusted
(`elab.untrusted`): whichever permission it names, the core checks the
result. What it secures is that a source program with unwritten entries
has one meaning. The second part adds the grant of root permissions at executable entry
to the trusted base.

The package fixtures are paper cases. Repository checks validate their
metadata and parse sources where the current grammar permits it. They do
not execute the judgments. This RFC incorporates the capability proposal
from #37 and keeps the later decisions in its linked issue.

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

A third program shows what the channel does not carry at all. It has an
empty contract and uses four kinds of authority.

```
pub fn checksum(data: &[u8]) -> u32 {
    let mut seen = Vec::new();
    let mut sum = 0u32;
    let mut i = 0;
    while i < data.len() {
        sum = sum * 31 + (data[i] as u32);     // may abort
        seen.push(data[i]);                    // allocates, and may abort if that fails
        i += 1;
    }
    debug(f"checksum {sum}");                  // writes to standard error
    sum
}
```

| Authority | How any function has it today | Rule |
|---|---|---|
| Stopping the process | `abort()`, `assert`, `+`, `-`, `*`, a narrowing `as`, a container that aborts when allocation fails | `ops.abort`, `ops.split`, `mem.containers.sys` |
| The system allocator | `System` is zero-sized and anyone may make one | `mem.containers.sys` |
| The operating system | Any package may declare a trusted import of a system call and call it | `trust.import.contract` |
| Global state | `acquire` of any `static mut` in reach | `static.mut.acquire` |
| Standard error | `debug` | `text.debug` |

So nothing about a function's inputs tells a reader that it never aborts,
allocates nothing or opens no socket. A reviewer reads signatures first,
and reads little else of code that a tool wrote. The more of a program is
written that way, the less a longer signature costs and the more it is
worth for a signature to rule things out.

## Design

### The property

```
trait Fungible: Logical {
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

### The type of an entry is determined by the call

The type of every entry is determined by what a call writes
(`fn.contract.determined`). Nothing the call does not write is consulted:
not a permission found in scope, and not an expected type. A generic
parameter in an entry's type, logical or type, is one of two kinds.

| Kind | When | What fixes it |
|---|---|---|
| Determined | It also occurs in the type of an ordinary parameter, in a place it can be read back from | The argument's type |
| Explicit | It does not | The call: a generic argument, or an entry passed with `#` whose type shows the parameter. Failing both, a default its declaration gives |

`r: Ref<k, T>` determines `k` and `T`, and `p: Ptr<T>` determines `T`. An
expression over a parameter, as `p.addr` is, involves no generic parameter
and needs nothing. A parameter that occurs only inside an associated type
or under an operator is not determined, since the argument's type does not
say what it was; it is explicit.

A call fixes an explicit parameter by writing it, or by passing with `#`
an entry whose type shows it: the caller has then said which permission
it means, and the parameter is read back from that permission's type as
it would be from an ordinary argument's. If a call does both, or passes
two entries that show the parameter, that they agree is an obligation at
the call, discharged as a hole as `perm.index-eq` discharges the indices
of a passed permission. A call that does
neither, with no default to take, is rejected whatever is in scope.

```
fn read_one<f: Frac>(p: Ptr<u8>) -> u8
    needs(&PointsTo<u8>(p.addr, f))     // f is explicit

needs(a: &PointsTo<u8>(p.addr, 1/2), b: &PointsTo<u8>(p.addr, 1/4))
read_one(p)                     // reject: f is not taken from a permission in scope
read_one(p) # (&b)              // b is passed, and its type makes f 1/4
read_one<1>(q)                  // written: the entry is &PointsTo<u8>(q.addr, 1)
read_one<1>(p) # (&a)           // reject: f is written as 1 and a has 1/2

fn touch<k: Lifetime>() needs(&Alive(k))    // k is explicit
using (j, x) = xs.lend();
using (k, y) = ys.lend();       // Alive(j) and Alive(k) are both in scope
touch<k>();                     // Alive(j) is never looked at

fn drain<S: Source>(x: S::Item) needs(&S::Needs)    // S is explicit: it occurs only under S::Item
drain<Tape>(x)                  // the entry is &Tape::Needs
```

So each call, as written, has exactly one type for each entry, and a
permission added to the scope cannot change which.

**A default.** A parameter that declares a default takes it where a call
writes nothing, and a written argument overrides it. The default is part
of the signature, so the type is still read from the declaration and the
call.

```
fn double<A: Assurance = Proved>(x: u32) -> (r: u32) needs(&A::Token, ..)

double(x)                       // A is Proved
double<Asserted>(x)             // written, so the default is not used
```

This rule says what a default means for an entry. Which parameters may
declare one, and how, is
[generic-parameter-defaults](../../issues/generic-parameter-defaults.md):
the parser accepts a default that is a type and not yet one that is a
value.

**A logical parameter has a second way to be written.** A logical value
can be an ordinary parameter, which is erased like the generic one, and
the function's author chooses.

| Form | Declaration | Call |
|---|---|---|
| Explicit generic parameter | `fn read_one<f: Frac>(p: Ptr<u8>) needs(&PointsTo<u8>(p.addr, f))` | `read_one<1>(p)` |
| Ordinary logical parameter | `fn read_one(p: Ptr<u8>, f: Frac) needs(&PointsTo<u8>(p.addr, f))` | `read_one(p, 1/2)` |
| The entry as an ordinary parameter, whose own type determines its indices | `fn read_one<f: Frac>(p: Ptr<u8>, c: &PointsTo<u8>(p.addr, f))` | `read_one(p, &c)` |

All three are erased, so none changes what runs, and an imported C
function keeps C's signature. An ordinary argument may be any expression.
What a generic argument may be when it is not a name or a literal is
[generic-argument-expressions](../../issues/generic-argument-expressions.md).
A type has only the first form.

**`gives`.** For a `gives` entry more is known when it is given
(`fn.contract.determined.gives`). A result value can name an index the
function produces. A generic index mentioned only in a result type is
still an argument to the declaration and must be fixed by the call. The
entry's type may also mention the entries of `needs` by name and by state,
which are fixed before the function returns.

```
fn make() -> (k: Lifetime) gives(Alive(k))  // the function makes k: a result determines it
fn make<k: Lifetime>() gives(Alive(k))      // the caller picks k, and writes it: make<k>()

fn open(p: Ptr<u8>)
    needs(h: Header(p.addr))
    gives(Range<u8>(p.addr, 0, h.len, 1))   // the range's bound is the header's state
```

In either block an entry may mention one written before it, and entries
are taken in order.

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
read from the signature and what the call writes. A permission added to
the scope is either of the type needed, and then the same as the others,
or of another type, and then not looked at. So adding one never makes a
call's permission step fail, and changes nothing about the step but which
of several equal permissions it takes. A proposition the contract states
about the permission taken is then checked against that one
(`fn.contract.find.choice`), so a fact known only of an older
permission can stop proving it; the call names the one it means with `#`. Lookup is an exact match,
with no search for a permission that makes the parameters come out.

`#` has three uses: to give a proof that a hole does not find, to say
which of several equal permissions a call takes, and to fix an explicit
parameter by passing the permission whose type shows it.

### What it costs

The memory primitives are written today with `f`, `lo`, `hi` and `n` left
to the permission found (`mem.trusted`), and `fn.contract.only` offers
that as the way to spare a caller an index. Those parameters are explicit
under this rule. The declarations stand as they are, and a call fixes each
parameter in one of the two ways the rule gives.

| The call | Example | When |
|---|---|---|
| Writes a generic argument | `*cell_ref<1>(p)` | The argument is a name or a literal |
| Passes the permission with `#` | `cell_ref(p) # (&c)`, `range_at(p, i) # (&r)` | Always open. One passed permission fixes every index its type shows, and it is the way to give an index that is an expression, as `1/2` is |

A call that does neither is rejected, where today it is accepted if one
permission in scope fits. `Scope::exit` has a key its `&self` does not
determine, and `using` fixes it when it calls `exit`. A default,
`f: Frac = 1`, would let a read of a wholly owned cell write nothing.

A function's author may still choose to take an index, or the permission,
as an ordinary parameter. No declaration in the standard library is
changed to do so.

The weight falls on code that works with raw memory, and not on code that
uses a container or a reference, whose arguments already determine every
index.

Two things are left to other work and are not part of this RFC: which
parameters may declare a default
([generic-parameter-defaults](../../issues/generic-parameter-defaults.md)),
and what a written generic argument may be
([generic-argument-expressions](../../issues/generic-argument-expressions.md)).
The generic arguments this RFC's examples write are names and literals.

### Which one is taken

Elaboration is deterministic (`elab.deterministic`), and a consumed
permission that has a name can no longer be named, so the choice is fixed
(`fn.contract.find.choice`): the permission with no name that came into
scope last, or, where all have names, the named one that came into scope
last. A permission with no name cannot be asked for later, so taking it
first never takes a permission the programmer goes on to name.

Reserve explicit argument places before selecting omitted arguments in
declaration order. A shared selection may leave no eligible place for a
later mutable requirement. The caller can name the mutable argument with
`#`, which reserves that place before the shared search.

```
needs(a: PointsTo<u8>(p.addr, 1/2), b: PointsTo<u8>(p.addr, 1/2))
stash(p);                       // takes b
stash(p) # (a);                 // accept: a is still here
```

### Contract arguments and tuple places

A positional `#` list supplies all entries in declaration order. A named
list supplies the entries it names and leaves the rest to ordinary lookup
or proof discharge. A caller can also bind a named subset of `gives`.
Unbound outgoing entries have their ordinary unnamed scope.

Unit has one value and still occupies a position in a full argument
list. An exclusive tuple requirement borrows an actual tuple place:

```proverb
perm Left;
perm Right;
fn checkpoint() needs(mark: &(), state: &mut (Left, Right)) { }

fn run() needs(pair: &mut (Left, Right)) {
    let mark: () = ();
    checkpoint() # (&mark, &mut pair);
    checkpoint() # {state: &mut pair};
}
```

The sparse call supplies an implicit unit temporary for `mark`. The
exclusive argument remains one borrow and one contract entry. The checked
body can borrow disjoint fields of the tuple place under the normal place
rules. Implicit scope hooks and bare proved operators supply unit in the
same way, as recorded in
[the generated-call decision](../../issues/contract-unit-at-generated-calls.md).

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

### Authority travels in the same channel

The rules so far say what an entry may be. The rest of the design says
what the channel is for beyond memory: **authority is a permission or a
value, never a name.** It is a permission where there is nothing to hold
at run time, and a value where there is. It reaches a function only
through that function's inputs, and every chain of inputs starts at an
entry.

A permission that stands for authority is the simplest entry there is. Its
type has no parameter, so the signature determines it
(`fn.contract.determined`), and it has no state, so it is `Fungible`
(`perm.fungible.builtin`). A call takes one from scope with nothing
written.

### Root permissions

`Abort`, `Heap` and `Globals` are permission types declared by the
specification, beside `Token` (`perm.root`). They take no parameters and
have no fields.

- No token rule mentions them, so no Create, Split or Update yields one.
- They are not structs, so no literal builds one.
- No function, trusted or not, returns one that it was not given.

A value of a root type therefore exists only because an entry was granted
it. A root permission is otherwise an ordinary permission (`perm.value`):
never `Copy`, but `Discard`, borrowed by `&`, and allowed in a field
(`perm.fields`). A use costs a line in the signature and nothing at the
call:

```
fn abort() -> ! needs(&Abort)
fn assert(c: bool) needs(&Abort) gives(@c)

fn parse_port(s: &str) -> u16 needs(&Abort) {
    let n = parse_u32(s);
    assert(n < 65536);                 // &Abort is taken from scope
    n as u16                           // proved from the assert
}
```

A capability of a program's own is not a root. It is an ordinary
permission that the program's code creates with the token rules, and it
needs nothing from an entry.

Each root authorizes one abstract operation. What the operation does
inside the host is part of it and needs no second root.

| Authority | Operation | Carried by |
|---|---|---|
| `Abort` | Ending the process in any way other than returning from the entry (`abort`, C `exit` or `_exit`, a signal that ends it) | The core's `abort`, and a trusted import that may end the process |
| `Heap` | Obtaining a block from the system allocator | The trusted import of the allocating function |
| The block token `Block(SYS, a, n)` | Returning that block | The trusted import of `free`. No root: giving back what is owned needs no new authority |
| `Globals` | Acquiring a `static mut` | `acquire` |
| None | Writing a diagnostic line to standard error | `debug`, the one exception (below) |

So the system allocator may map memory, `free` may unmap it and `abort`
may raise a signal, each under its own authority. A function with two
independent effects needs both.

### Entries

The launcher grants the roots listed by the selected executable `main`,
and the test harness those listed by a generated test entry
(`test.permissions`). `Termination::report` needs `&Abort`, and the
harness passes it the `Abort` it granted the test.
Each root is listed by value at most once. The checked entry declares no
other requirements. An ordinary Proverb call of `main` supplies its
requirements like any other call. The source contract remains checked
before the permission arguments erase.

```
fn main() -> u32 needs(Abort, Heap, Globals) { .. }
```

Defined externs and C callbacks keep their existing entry rules. A
separate designated foreign entry needs a rule for explicit designation,
its grant and its ABI before it can be added.

### Reach

Root permissions may be stored, lent and captured, so what a function can
do is not read from its `needs` block alone. A function's *reach* for a
root is everything through which it could use one.

| Source | Example |
|---|---|
| Its `needs` block, with tuples and associated types of known implementations reduced (`perm.tuple`, `perm.lookup.normalize`) | `needs(&Abort)`, `needs(&(Abort, Heap))` |
| An associated permission of an abstract implementation | `needs(&A::Needs)`: whatever the caller's allocator names |
| The values of its parameters, `self` included, to any depth of field | A value holds `Heap` in a field |
| Closures it is passed | The body borrows permissions from where the closure was written (`fn.closure`), or carries them (`fn.closure.move.capture`) |
| Storage it has a permission for | An initialized cell holds what its stored value holds (`mem.cell.owns`) |
| Global storage, if `Globals` is itself in reach | A `static mut` whose stored value holds a permission |

A function performs the operation of a root only if that root is in its
reach. Two weaker statements follow from a signature alone, without
looking inside any type:

- a function cannot ask its caller for a root that its `needs` block does
  not list;
- a function all of whose parameter types hold no permission, take no
  closure and grant no storage has exactly the reach its `needs` block
  states.

An interface whose methods list no root therefore limits what an
implementation may request, not what it may do: a `drop` or a `fmt` can
use a root that its receiver holds or that a closure it is passed carries.
Reach through a private field is visible in the declarations of the
parameter types, and a tool can print it. Making it empty by rule would
take a class of types barred from holding a root, with a bound on every
type parameter. That is not proposed.

### Abort

The core's `abort` takes the permission as an operand: `abort(a)` with
`a : &Abort` (`ops.abort.authority`). A core function with an empty
`needs` block and the body `abort` is rejected by the core checker.
Elaboration is not trusted (`elab.untrusted`), so the rule has to be in
the core and not only in the declaration of the library function. `Abort`
is recognized by the core as a built-in type, not by a name looked up in a
library.

With trusted import contracts assumed, a run from the selected executable
entry can reach controlled abort only when that entry receives `Abort`.
Resource transfer and storage cannot produce an additional root grant.
Stack exhaustion and non-termination are outside this claim.

### No built-in operation tests at run time

`+` is checked today: it tests at run time and aborts (`ops.split`). With
`Abort` a permission that cannot stay. If `+` needed `&Abort`, nearly
every function would hold it and it would say nothing; and a function that
held it for one reason would have tests in all of its arithmetic, with
nothing at any of them to show it.

So every built-in operation is proved (`ops.no-test`). That its result is
a value of its type is an obligation at the use, discharged as a hole, and
nothing is compiled for it. A test is always written.

| Written | What happens | Needs |
|---|---|---|
| `a + b` | No test | A proof that the sum fits, found as a hole |
| `assert(a <= u32::MAX - b); a + b` | One test, which gives the fact the addition needs | `&Abort`, for the `assert` |
| `a.add<Asserted>(b)` | A test at this operation; a failure aborts | `&Abort` |

This applies to `+`, `-`, `*`, negation, the compound assignments, a
narrowing `as`, and the division of the least signed value by -1. The
operations that are proved today stay as they are. An `assert` discharges
a later operation where `linear` can connect the two, which covers
addition and subtraction. The bound of a multiplication is not linear, and
there the `Asserted` form is the practical one.

Then a program stops abnormally in one way, `abort`. A failed `assert`,
an `Asserted` operation that fails and an allocation failure that the
caller turns into an abort are library functions that call it. The checked
primitives leave the core.

### Assurance

A function that works on numbers is written once and lets its caller
choose between a proof and a test. The choice is a type that implements a
library interface (`ops.assurance`).

```
trait Assurance {
    type Token: ?Discard + Fungible;         // what handling a failure needs
    logic fn exempt() -> Prop;               // whether a false bound is handled at run time
    fn fail() -> ! needs(&Token, @(exempt()));
}

struct Proved;                               // the bound is proved
struct Asserted;                             // the bound is tested, and a failure aborts

impl Assurance for Proved {
    type Token = ();
    logic fn exempt() -> Prop { False }
    fn fail() -> ! needs(&(), no: @(Proved::exempt())) { unreachable(no) }
}

impl Assurance for Asserted {
    type Token = Abort;
    logic fn exempt() -> Prop { True }
    fn fail() -> ! needs(&Abort, @(Asserted::exempt())) { abort() }
}

impl Asserted {
    logic fn exempted() -> @(Asserted::exempt()) { _ }    // the fact a caller that asserts states
}
```

An operation with the bound `p` needs a proof of `A::exempt() || p`.

```
impl u32 {
    pub fn add<A: Assurance>(self, b: u32) -> (r: u32)
        needs(&A::Token, @(A::exempt() || self + b < pow2(32)))
        gives(@(r === self + b))
    {
        let (r, over) = self.overflowing_add(b);
        if over { A::fail() }              // over says the sum does not fit, so the bound leaves A::exempt()
        r
    }
}
```

No ordinary parameter mentions `A`, so it is an explicit parameter
(`fn.contract.determined`): a call writes it, and nothing in scope chooses
it. With a default, `A: Assurance = Proved`, a call that wants the proved
form writes nothing. The two entries are a permission of an associated type that
the interface bounds and a proof, so both are `Fungible`.

| The call writes | It owes | How it is met |
|---|---|---|
| `a.add<Proved>(b)`, or `a + b` | `&()`, and `Proved::exempt() \|\| p` | A hole proves `p`; `linear` then has the disjunction, with `Proved::exempt()` an atom it need not know |
| `a.add<Asserted>(b)` | `&Abort`, and `Asserted::exempt() \|\| p` | The fact `Asserted::exempt()`, stated once in the function with the lemma `Asserted::exempted` |
| `a.add<A>(b)`, in a function with its own `A` | `&A::Token`, and `A::exempt() \|\| p` | `linear`, from the function's own bound `A::exempt() \|\| q` and what relates `q` to `p` |

`a + b` means what `a.add<Proved>(b)` means, and each operator likewise,
but it lowers to a primitive of the core with the bound as a proof
operand, so no dictionary is passed and no branch is compiled in any
build. The language knows which method each operator names. It knows nothing else of
`Assurance`, `Proved` or `Asserted`, which are ordinary library
declarations, and a program may write another implementation.

A function over numbers, written once:

```
fn sum<A: Assurance>(xs: &[u32]) -> (t: u32)
    needs(&A::Token, @(A::exempt() || total(xs) < pow2(32)))
    gives(@(t === total(xs)))
{
    let mut t = 0u32;
    let mut i = 0usize;
    let mut le: @(i <= xs.len()) = _;
    let mut acc: @(t === prefix_sum(xs, i)) = _;
    while i < xs.len() {
        let step = prefix_step(xs, i);                 // the sum through i
        let mono = prefix_mono(xs, i + 1, xs.len(), _);  // is at most the total
        t = t.add<A>(xs[i]);       // A::exempt() || t + xs[i] < pow2(32): linear, from the bound, acc, step, mono
        i += 1;                    // proved: i < xs.len()
        le = _;
        acc = _;
    }
    t
}

fn report(xs: &[u32]) -> u32 needs(&Abort) {
    prove(Asserted::exempt()) by Asserted::exempted();
    sum<Asserted>(xs)              // tested; nothing more to prove
}

fn exact(xs: &[u32]) -> u32 needs(@(total(xs) < pow2(32))) {
    sum<Proved>(xs)                // no test; the bound is owed
}
```

The whole program, with the lemmas, is
`litmus-packages/ops-assurance/generic-over-assurance.accept.json`.

What is compiled is what any generic compiles to (`gen.compile`).

| | An operator, or a method at `Proved` or `Asserted` | The body of a function generic in `A` |
|---|---|---|
| Release build | `Proved`: the branch to `fail` cannot be reached and is not compiled. `Asserted`: a test | Specialized, so the same. A function used with both is compiled twice |
| Development build | The same | One copy that takes a dictionary whose one member at run time is `fail`. The test is compiled; at `Proved` it cannot succeed, and it is still there |

So a bare operator compiles no test in any build, and neither does a
method at `Proved`. A function generic in `A` has no test in a release
build at `Proved`, and in a development build has one that cannot fire.

The property behind this, for the model to prove: a function checked with
`A` abstract reaches `fail` only where the bound it was given is false. It
holds because `fail` needs `A::exempt()`, which the body can get only from
the bound it was given together with a proof that the bound's other half
is false, or from a contradiction.

### Conversion with `as`

`x as T` is defined between integer types, and from `char` to `u32`, and
never changes a value (`ops.as.value`). Which of two cases applies is
decided from the two types.

| Case | Examples | Obligation |
|---|---|---|
| Every value of the source type is a value of `T` | `u8 as u32`, `u32 as i64`, `char as u32` | None |
| Some value is not | `u32 as u8`, `i32 as u32`, `u64 as i32` | That `x` is a value of `T` |

Nothing else is converted by `as`: not `bool`, not a float, not a pointer.
A `bool` is not a number, and a conversion that can change a value has a
name.

| Written | Result | Needs |
|---|---|---|
| `x as u8` | The value, with no test | A proof that `x <= 255` |
| `u8::narrow<Asserted>(x)` | The value, tested | `&Abort` |
| `u8::try_from(x)` | An `Option` | Nothing |
| `u8::truncate(x)` | The low 8 bits; the value may change | Nothing |

`x as u8` is `u8::narrow<Proved>(x)`. `as` is not bound to an interface
that a program implements. No arithmetic operator is, and a conversion of
a program's own type is a method with a name.

### Allocation

There is one family of containers. Each takes its allocator at every call
that may allocate or free, as `mem.containers` says, and none is bound to
an allocator by its type (`mem.alloc.heap`). `Vec<a, T>` is the container
written `VecIn<a, T>` today, and the `Vec<T>` of `mem.containers.sys` goes.

The allocator says which memory is meant. Whether it may be used is an
associated permission of the interface, as `Iterator` has one
(`gen.trait.perm`):

```
interface Allocator<by: AllocId> {
    type Needs: ?Discard + Fungible;
    fn alloc(&mut self, size: usize, align: usize) -> (r: Option<Raw<by>>) needs(&Needs, ..) gives(..);
    fn free(&mut self, p: Ptr<u8>, size: usize) needs(Block(by, p.addr, size), ..);
}

struct System;                                           // no size; anyone may make one
impl Allocator<SYS> for System { type Needs = Heap; .. } // inert without &Heap; an arena's Needs is ()

impl<a: AllocId, T: ?Discard> Vec<a, T> {
    fn new() -> Vec<a, T>
    fn push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> Result<(), T> needs(&A::Needs)
    fn deinit<A: Allocator<a>>(self, alloc: &mut A) needs(@(self.len == 0))
}

fn main() -> u32 needs(Heap) {
    let mut sys = System;
    let mut v: Vec<SYS, u8> = Vec::new();
    ..                                  // v.push(&mut sys, x) takes &Heap from scope
    v.clear();
    v.deinit(&mut sys);
    0u32
}
```

`alloc: &mut A` determines `A`, so `&A::Needs` is determined
(`fn.contract.determined`), and a function that takes an allocator states
the allocator's need. `free` needs none: the block token is the authority
to give memory back. The root is borrowed and not held by the allocator so
that it can be lent to any number at once: a second `System`, or another
allocator with the same need.

What this costs is stated plainly, since it is the larger half of the
change.

- **No container implements `Drop`.** Each is `!Discard` and is ended by
  `deinit`, with its allocator, on every path out of its scope.
- **`?` is refused while a container is live** (`ops.try.linear`).
  [RFC 0002](https://github.com/nikhilgarg28/proverb/pull/45) proposes to
  check that against the scopes an exit leaves and adds `try` blocks, which
  lets the release be written once after the block. It adds no automatic
  disposal, and
  [cleanup on early exit](../../issues/cleanup-on-early-exit.md) stays
  open.
- **A function that would rather stop than fail says so**:
  `v.push(&mut sys, x).or_abort()`, which needs `&Abort`.
- **Interfaces with fixed signatures cannot allocate.** A container has no
  `Clone`; it has a method that takes an allocator. The same holds of
  collecting an iterator and of formatting into an owned string.

```
// Reads `file` to its end, telling `progress` how many bytes have arrived.
// The runtime's method names are illustrative.
fn slurp<I: Fs, a: AllocId, A: Allocator<a>>(io: &mut I, file: &File, alloc: &mut A, progress: |usize|)
    -> Result<Vec<a, u8>, LoadError>
    needs(&A::Needs)
{
    let mut out: Vec<a, u8> = Vec::new();
    let mut chunk = [0u8; 4096];
    loop {
        let n = match io.read(file, &mut chunk) {                    // (1)
            Ok(n) => n,
            Err(e) => { out.clear(); out.deinit(alloc); return Err(LoadError::Io(e)) }
        };
        if n == 0 { break }
        match out.extend(alloc, &chunk[0..n]) {                      // (2)
            Ok(_) => {}
            Err(_) => { out.clear(); out.deinit(alloc); return Err(LoadError::NoMemory) }
        }
        progress(out.len());                                         // (3)
    }
    Ok(out)
}
```

| Point | What happens | Authorized by |
|---|---|---|
| (1) | A read | The supplied `io` interface and its checked contract |
| (2) | A block from an allocator | `&A::Needs`, in `needs`. For `System` that is `&Heap`; for an arena, nothing |
| (2) on failure | An error value. Nothing aborts | Nothing: `slurp` has no `Abort` in its `needs` block |
| `chunk[0..n]` | Proved: `read` gives `n <= chunk.len()` | Nothing |
| (3) | Whatever the closure does | What the closure's writer lent it. If that includes `Abort`, this call of `slurp` can stop the process |
| Each early return | `out` is emptied and returned to `alloc` by hand | The block token `out` holds |

### The operating system

A root for additional operating-system effects is deferred. Existing
trusted-import rules continue to govern those effects. A later host API
can determine the ownership and sharing policy of any additional root.

### Global state

`acquire` of a `static mut` needs `&Globals` (`static.mut.globals`).
`release` needs nothing beyond the permission it returns. `Globals` gates
acquisition and nothing after it: what `acquire` gives is an ordinary
memory permission, and whoever is lent it may write the storage. So a
function without `Globals` in its reach begins no access to mutable global
storage, and may still change storage that was acquired and lent to it.

### What stays ambient

`debug` (`text.debug`) is a diagnostic exception. It writes outside the
program with no authority, changes nothing a contract can see, and a
build setting removes every call. Every statement here that a function or
a program touches nothing outside itself is true up to `debug`.

### Trusted imports

A trusted declaration already asserts a frame: that the function touches
no storage the program holds a permission for, beyond what its `needs`
block takes (`trust.import.all-trusted`). The assertion grows by one
clause (`trust.import.roots`): the function performs no operation of a
root unless its `needs` block borrows that root. For example, an import
that can end the process lists `&Abort`. Its declaration appears in the
build trust report. A trusted declaration also may not give a root, or a
value of a type that holds one, unless it takes that root by value
(`trust.import.roots.give`). Unlike the clause above, this is checked on
the declaration: without it, `trusted fn grant() gives(Abort);` would
bring a root into existence that no entry was granted.

The existing package and dependency trust rules continue to apply.

### What can be concluded

| Not in the function's reach | Then, up to `debug`, up to exhausting its stack, and given true trusted contracts |
|---|---|
| `Abort` | It does not end the process |
| `Heap` | It obtains no block from the system allocator. It may return one it owns |
| `Globals` | It acquires no `static mut` |

From a signature alone, each row holds with "not requested from the
caller" in place of "not in reach". And of any function at all: it
contains no test that it does not write.

### Order of work

Start with the independent model for resource operations, generic
permission argument admission, retained unit arguments and exclusive tuple
places. Reuse the existing generic Core and checked trait law machinery.
Build declaration checks and determinacy, then positional and sparse named
arguments, deterministic lookup, and diagnostics. Implement and compare the
Rust checker and the Lean model. Use the staged compiler milestones in
[compiler foundations](../../issues/compiler-foundations.md).

The root grant and the abort operand are a separate model-first slice.
Prepare proof evidence and complete the F23 audit before changing bare
arithmetic, casts or checked primitive lowering. Integrate the allocator
against the permission and root slices.

## Rules

Proposed text is in `spec/18-proposed-fungible-contracts.md`, a chapter of
its own so that no accepted chapter is edited. It ends with the revisions
to existing rules that acceptance would make.

| Rule | Examples |
|---|---|
| `perm.fungible` | `litmus-packages/perm-fungible/agreeing-state.accept.json`, `litmus-packages/perm-fungible/independent-state.reject.json` |
| `perm.fungible.same.kind` | `litmus-packages/perm-fungible/pure-concrete-law.accept.json`, `litmus-packages/perm-fungible/abstract-law-as-term.reject.json` |
| `perm.fungible.builtin` | `litmus-packages/perm-fungible/token-proof-tuple.accept.json`, `litmus-packages/perm-fungible/struct-not-declared.reject.json` |
| `fn.contract.fungible` | `litmus-packages/fn-fungible/state-as-parameter.accept.json`, `litmus-packages/fn-fungible/state-in-needs.reject.json`, `litmus-packages/fn-fungible/state-as-result.accept.json`, `litmus-packages/fn-fungible/state-in-gives.reject.json`, `litmus-packages/fn-fungible/associated-bounded.accept.json`, `litmus-packages/fn-fungible/associated-unbounded.reject.json` |
| `fn.contract.determined` | `litmus-packages/fn-determined/lifetime-from-reference.accept.json`, `litmus-packages/fn-determined/lifetime-written.accept.json`, `litmus-packages/fn-determined/lifetime-not-written.reject.json`, `litmus-packages/fn-determined/fraction-written.accept.json`, `litmus-packages/fn-determined/fraction-not-written.reject.json`, `litmus-packages/fn-determined/entry-passed.accept.json`, `litmus-packages/fn-determined/entry-passed-disagrees.reject.json`, `litmus-packages/fn-determined/type-parameter-written.accept.json`, `litmus-packages/fn-determined/type-parameter-not-written.reject.json`, `litmus-packages/fn-determined/default-taken.accept.json`, `litmus-packages/fn-determined/fraction-as-parameter.accept.json`, `litmus-packages/fn-determined/lifetime-as-parameter.accept.json`, `litmus-packages/fn-determined/permission-as-parameter.accept.json` |
| `fn.contract.determined.gives` | `litmus-packages/fn-determined/result-determines.accept.json`, `litmus-packages/fn-determined/gives-mentions-needs.accept.json`, `litmus-packages/fn-determined/gives-parameter-not-written.reject.json`, `litmus-packages/fn-determined/expected-result-does-not-fix.reject.json` |
| `fn.contract.find` | `litmus-packages/fn-find/two-halves.accept.json`, `litmus-packages/fn-find/return-either.accept.json`, `litmus-packages/fn-find/other-fraction.reject.json` |
| `fn.contract.find.choice` | `litmus-packages/fn-find/latest-taken.accept.json`, `litmus-packages/fn-find/taken-then-named.reject.json`, `litmus-packages/fn-find/unnamed-before-named.accept.json`, `litmus-packages/fn-find/reserved-explicit.accept.json`, `litmus-packages/fn-find/competing-implicit.reject.json` |
| `fn.contract.explicit.named` | `litmus-packages/fn-contract-entries/sparse-input.accept.json`, `litmus-packages/fn-contract-entries/sparse-output.accept.json`, `litmus-packages/fn-contract-entries/duplicate-name.reject.json` |
| `fn.contract.unit` | `litmus-packages/fn-contract-entries/positional-unit.accept.json`, `litmus-packages/fn-contract-entries/missing-positional-unit.reject.json`, `litmus-packages/fn-contract-entries/implicit-unit.accept.json`, `litmus-packages/fn-contract-entries/aliased-explicit-unit.reject.json` |
| `perm.tuple.mut` | `litmus-packages/fn-contract-entries/borrow-tuple-place.accept.json`, `litmus-packages/fn-contract-entries/borrow-separate-places.reject.json` |
| `perm.root` | `litmus-packages/perm-root/borrowed-down.accept.json`, `litmus-packages/perm-root/held-in-a-field.accept.json`, `litmus-packages/perm-root/made-from-nothing.reject.json` |
| `fn.entry.roots` | `litmus-packages/fn-entry/main-lists-roots.accept.json`, `litmus-packages/fn-entry/extern-cannot-request-root.reject.json`, `litmus-packages/fn-entry/main-lists-a-proof.reject.json`, `litmus-packages/fn-entry/entry-called-without-root.reject.json`, `litmus-packages/fn-entry/main-lists-a-root-twice.reject.json`, `litmus-packages/fn-entry/main-borrows-a-root.reject.json` |
| `ops.abort.authority` | `litmus-packages/ops-abort/abort-with-authority.accept.json`, `litmus-packages/ops-abort/abort-without-authority.reject.json` |
| `ops.no-test` | `litmus-packages/ops-no-test/increment-below-bound.accept.json`, `litmus-packages/ops-no-test/assert-then-add.accept.json`, `litmus-packages/ops-no-test/increment-unbounded.reject.json`, `litmus-packages/ops-no-test/abort-does-not-excuse.reject.json` |
| `ops.as.value` | `litmus-packages/ops-as/widening.accept.json`, `litmus-packages/ops-as/narrowing-bounded.accept.json`, `litmus-packages/ops-as/narrowing-unbounded.reject.json`, `litmus-packages/ops-as/bool-source.reject.json` |
| `ops.assurance` | `litmus-packages/ops-assurance/asserted-method.accept.json`, `litmus-packages/ops-assurance/generic-over-assurance.accept.json`, `litmus-packages/ops-assurance/asserted-without-abort.reject.json`, `litmus-packages/ops-assurance/assurance-not-written.reject.json` |
| `mem.alloc.heap` | `litmus-packages/mem-heap/system-needs-heap.accept.json`, `litmus-packages/mem-heap/generic-states-the-need.accept.json`, `litmus-packages/mem-heap/push-without-heap.reject.json`, `litmus-packages/mem-heap/container-not-released.reject.json` |
| `static.mut.globals` | `litmus-packages/static-globals/acquire-with-globals.accept.json`, `litmus-packages/static-globals/lent-storage-written.accept.json`, `litmus-packages/static-globals/acquire-without-globals.reject.json` |
| `trust.import.roots` | `litmus-packages/trust-roots/import-lists-abort.accept.json`, `litmus-packages/trust-roots/call-without-abort.reject.json` |
| `trust.import.roots.give` | `litmus-packages/trust-roots/import-returns-root-taken.accept.json`, `litmus-packages/trust-roots/import-mints-root.reject.json`, `litmus-packages/trust-roots/import-mints-root-in-field.reject.json` |

The examples are single programs written as package cases. A new file
under `litmus/` adds a line to the recorded results in
`compiler/crates/*/tests/litmus.txt`, and a design pull request may not
change `compiler/`. A package case is parsed and nothing more, which is
all that can be said of these examples today. They move to `litmus/` with
the build work.

Existing examples keep their verdicts and their programs in this pull
request. F6 asks the owner to approve one retirement, six source rewrites,
and withdrawal of the old selection rule. The six rewrites preserve
the stated outcomes and the targeted rejections.

- `litmus/fn-contract/perm-ambiguous.reject.prvb` is retired. It expects a
  lookup to fail because two halves are in scope. Its `read_one` leaves
  `f` to the permission found, so the call is now rejected for leaving `f`
  out instead;
  `litmus-packages/fn-find/two-halves.accept.json` asks its question with
  the fraction given.
- `litmus/ops-using/token-to-helper.reject.prvb`: the call `relay()`
  becomes `relay<k>()`; the declaration stands. Verdict and error
  unchanged.
- `litmus/static-mut/static-mut-acquire.accept.prvb` and
  `litmus/static-mut/static-mut-initial-value.reject.prvb`: `*cell_ref(p)`
  becomes `*cell_ref<1>(p)`. Verdicts and error unchanged.
- `litmus/mem-alloc/free-interior.reject.prvb`: the call of `free` writes
  its size as a generic argument. Verdict and error unchanged.

- `litmus/mem-cell/nested-ownership.accept.prvb`: attach each explicit
  argument to the call that borrows it, as in
  `(cell_ref(p) # (&r1)).len()`. The supplied permission now fixes the
  index of `cell_ref`. Verdict unchanged.
- `litmus/types-logical/snapshot-grants-nothing.reject.prvb`: spell
  `cell_ref<1>(p) # (&s)`. The snapshot cannot fix a permission index.
  The explicit index lets this case continue to reject the snapshot
  as authority.

`litmus/mem-alloc/free-with-empty-block.reject.prvb` keeps its explicit
`#` argument, which fixes the primitive's indices before permission
checking.

These are every call of `cell_ref` and of the C `free` under `litmus/`,
and the one call there of a function with a generic parameter that no
ordinary parameter mentions. No decided example calls a range primitive. No
decided example has an entry that is not `Fungible`: every permission in a
`needs` or `gives` block under `litmus/` is a memory permission, `Block`
or `Alive`.

Three notes on the examples of the second part.

- `trust.import.roots` has no example that rejects a declaration. A
  trusted declaration is not checked against the function it describes;
  that is what trusted means. Its rejected example is a caller that lacks
  the root the declaration lists. `trust.import.roots.give` is checked on
  the declaration, and its rejected example is a declaration.
- `ops.abort.authority` has no example in the core's own syntax. Its two
  examples are source programs; the core checker's rejection of an `abort`
  with no operand is an example for the build work to add beside the
  model.
- The rejected examples of `fn.entry.roots` and `ops.assurance` that cite
  a second rule are rejected by that rule, `fn.contract.find`,
  `fn.pointer.from` or `fn.contract.determined`, applied where the first
  says it applies.

The second part touches a wider set of decided examples. The refreshed
[static audit](../../issues/assurance-arithmetic.md) covers the 364 decided
source examples and 1,024 tracked Core cases at `06b8361a`. It identified
93 candidate source files and flags the 13 files with existing parser
errors for manual review. The F23 reading of 2026-12-08, at `715732c2`
with 1,450 tracked Core cases, classifies each of them in the same issue,
under "F23 audit of decided examples": per example, whether it keeps its
verdict, needs a bound, needs `&Abort`, an allocator's `Needs` or
`&Globals`, or keeps its code with a new message. In Core the change is
two changes to the model's exporter (the shared `assert` and the
arithmetic helpers) and the split of three overflow cases. The reading is
static; the verdicts are confirmed when the checker runs them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One interface, `Fungible`, in `std::perm`. `Needs` in `Iterator` and `Pred` and `Token<k>` in `Scope` are bounded by it. Three built-in permission types. A library interface `Assurance` with two implementations, which the language does not know. `Allocator` gains an associated permission `Needs`. `()` is said to be both a logical and a runtime type |
| Contracts, logic and proofs | Entries of `needs` and `gives` are `Fungible` and determined by what a call writes: its ordinary arguments and its generic arguments, written or defaulted, and for `gives` the results and the `needs` entries. That holds of proof entries too: a generic parameter in a proposition is determined or explicit like any other. Proof entries are discharged as holes, as now. `same` is a law like any other and is called like one |
| Ownership and permissions | A permission that is not `Fungible` travels as a parameter or a result. `perm.state.choose` is withdrawn. State stays state: `perm.state` and `perm.state.why` are unchanged |
| Erasure and runtime behavior | The first part: none. Permissions erased before and erase now. The second: root permissions erase. No built-in operation compiles a test; a test is compiled where the source writes one, and in a development build inside a function generic in its assurance |
| Modules, compilation and caching | Whether a type is `Fungible` is read from its implementations, and which parameters of an entry are explicit from its own signature; both are worked out once, at the declaration. At a call the type looked up follows from the arguments, so lookup is an exact match on a type and unifies nothing against the scope |
| C interoperability | An imported function whose contract leaves an index to the permission found, as `free` does, has it fixed at the call, by a generic argument or by the permission passed; its declaration stands, and nothing of this is seen at run time. An imported function lists the roots of what it does. Defined `extern fn` and C callbacks keep the existing entry rules |
| Diagnostics | Four new errors: an entry that is not `Fungible`, at the declaration, saying to pass it as a parameter or result; an associated type without the bound; a call that fixes no value for an explicit parameter with no default, naming the parameter, where it is declared and the two ways to fix it, and saying that nothing in scope is used to choose it; a generic argument and a passed entry that disagree, showing both; a permission named after a lookup took it, pointing at the lookup. A failed lookup names the one exact type it wanted. A failed proposition about a permission taken from several names the others. From the second part: a missing root names the root, what it authorizes and the nearest entry that could list it; an arithmetic bound that cannot be proved shows the bound, the facts and the gap, and names the three ways to meet it (a fact, an `assert`, an `Asserted` operation); a container that leaves scope unreleased names its `deinit`; an entry that needs something other than a root says what an entry may need |
| Trust model and Lean model | The first part adds no trust: no trusted declaration, and the token rules are used as they are; the core and its model do not change; the Lean references for type checking and elaboration gain the checks, and the claim of "What is and is not guaranteed" is to be proved there. The second part adds a trusted rule, the grant at an entry, and an assumption, that whoever calls an exported function from outside holds what its `needs` block lists; it widens the existing assumption about C contracts by `trust.import.roots`. The core gains the root types and the operand of `abort` and loses the checked primitives, and its model is to prove the statement about the abort state and the property of `fail` |
| Lifetimes | `Alive(k)` is `Fungible`. A function that needs `Alive(k)` takes a reference that carries `k`, or has `k` written at the call, as a generic argument or as a logical parameter. `using` fixes the key of `Scope::exit` when it calls it |
| The capability proposal of pull request 37 | Taken over by the second part of this RFC; that record was never merged, and its pull request can be closed in favour of this one. A value that is either a permission or a proof is not `Fungible`, since both may be in scope and the snapshot keeps the tag, so that choice cannot travel in `needs`; `Assurance` puts the choice in a proposition, `A::exempt() \|\| p`, whose proof is `Fungible` |
| Error propagation (pull request 45) | One family of containers makes every container `!Discard`, so `ops.try.linear` applies wherever one is live. RFC 0002 proposes to check that against the scopes an exit leaves. Neither RFC needs the other to be accepted first |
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
- **A passed permission fixes nothing.** Only a generic argument or a
  default fixes an explicit parameter. There is then one mechanism. But a
  caller who has named the very permission it means would have to say its
  indices again, three of them for a range.
- **Every parameter determined by an ordinary parameter**: no explicit
  parameters at all. A declaration that leaves one undetermined is
  rejected, so the error is at the one declaration and never at a call,
  and each thing has one way to be written. But a type has no ordinary
  form, so a choice of implementation would need a value to carry it; and
  with types exempted the rule has two halves for no reason of meaning.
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

For the second part:

- **Leave authority ambient.** Nothing to build, and
  `overview.rule.signatures` stays false of five things.
- **An effect system.** A second type language for what a function does,
  with inference and handlers. The mechanism here adds no type language:
  a function can do what the things it was given allow.
- **Arithmetic stays tested, and `+` needs `&Abort`.** Nearly every
  function holds `Abort`, or writes its arithmetic as method calls.
- **The enclosing signature chooses.** `+` is tested in a function that
  lists `Abort` and proved elsewhere, which pull request 37 proposed.
  Listing `Abort` for any reason then makes all of a function's arithmetic
  tested, with nothing at an operation to show it, and the rule that picks
  is one the compiler must know about a library type.
- **The scope chooses.** `+` is proved where the bound is a fact in scope
  and tested otherwise. An edit that drops a fact brings a test back
  without an error. It is the kind of dependence on the scope that the
  first part removes for permissions.
- **One entry that is either the permission or the proof.** Not
  `Fungible`, as Interactions says, and erased, so compiled code could not
  depend on which was passed.
- **A bound as an associated proof type**, `type Bound(p: Prop)`, with
  `@True` for `Asserted` and `@p` for `Proved`. Nothing is owed by an
  `Asserted` caller, where the form chosen has it state one fact with a
  lemma. But it needs an associated type that takes a
  proposition, whose written form is the open question of
  [generic-argument-expressions](../../issues/generic-argument-expressions.md);
  two laws, `intro` and `weaken`; and a written `weaken` at each operation
  of a generic function, where `linear` does that work on a disjunction.
- **The assurance as an ordinary argument**, `a.add(b, Asserted)`. It is
  what the rule would require with no explicit parameters. A value is then
  passed, and named at each use in a generic function, to say what a type
  argument says.
- **Keep the everyday containers.** `Vec<T>` stays bound to the system
  allocator and keeps its `Drop`. `?` works with a container live and
  everyday code changes by one line in a signature. But there are two
  families of containers, and which allocator a call uses is not written
  at it.
- **`System` holds `Heap`**, taken by value when it is made, and
  `Allocator` has no `Needs`. Allocating functions then write nothing in
  `needs`. But a root held by value does not compose: `Heap` is granted
  once, so there is one `System`, reached through an exclusive borrow, and
  two threads cannot both allocate; and any other allocator that needs a
  root, as one that maps pages needs `Host`, must own what something else
  already owns. A borrowed `&Heap` is lent to any number at once.
- **Roots declared in the standard library**, through a declaration form
  the entry rule recognizes. A later root then needs no change to the
  core. The core must know `Abort` and `Globals` in any case, since its
  own operations take them (F11).
- **A class of types barred from holding a root.** It would make reach
  readable from a signature. It costs a bound on every type parameter and
  would bar the runtime and the system allocator from holding theirs.
- **`as` bound to an interface.** It would be the one operator a program
  can bind to its own code, and a conversion that keeps the value has
  little use outside integers.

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
allows such a parameter and has the caller write it, which is what this
RFC does.

Languages that resolve implicit arguments by type meet the same question.
Those with type classes or traits require at most one instance for a
type, so the choice cannot matter. Those that search the scope for any
value of the type reject a call when two are found, as Proverb does now.
Verifiers in which permissions are not values, and the proof state holds
them, never choose. Verifiers in which ghost permissions are values have
the programmer pass each one.

Proverb differs in letting permissions be values with names and still
supplying them, and so needs the property stated in the language.

For authority, two families of languages make it visible.

| Language | Aborts and panics | Allocation | Operating system |
|---|---|---|---|
| C, Go | Untracked | Ambient | Ambient |
| Rust | Untracked. Absence of panics is shown, if at all, by inspecting the linked binary | A global allocator. Containers generic over an allocator are not stable | Ambient through the standard library |
| Zig | Untracked | An allocator is passed to whatever allocates, by convention. Nothing stops a function from reaching one another way | Recent versions pass an I/O interface the same way, also by convention |
| Ada with SPARK | Absence of run-time errors is proved, function by function | Restricted | Global state is declared in each contract |
| Koka, and effect systems generally | An effect in the function's type, inferred, with handlers | An effect | An effect |
| Pony, Austral | Untracked | Ambient | A root capability is given to the entry point and passed down. Austral's is a linear value |
| WebAssembly with WASI | A trap | Linear memory | Only handles the host gave the module |

Effect systems add a second type language. Capability systems add
nothing: a function can do what it was given. Proverb takes the second
course and differs from its relatives in two ways. The capability is
erased where it has no state, so passing it costs a line in a signature
and nothing at a call or at run time. And arithmetic is proved as SPARK
proves it, with a test available where the program writes one, so that
the absence of `Abort` means the absence of every abnormal stop and not
only of the explicit ones.

## Unresolved questions

The owner's choices are in
[fungible-contracts](../../issues/fungible-contracts.md), which blocks the
build work. In short, with the recommendation:

| # | Choice | Recommendation |
|---|---|---|
| F1 | The interface, its law and its name | `Fungible: Logical` with `same`, as proposed |
| F2 | Whether every entry must be `Fungible` | Yes; other permissions are parameters |
| F3 | What fixes the type of an entry | What the call writes, never the scope: each generic parameter is determined by an ordinary parameter, or is explicit (D, with F8) |
| F4 | Which candidate is taken | No name first, then the last to come into scope |
| F5 | Whether elaboration calls `same` | No |
| F6 | One decided example retired, six with a call rewritten, and `perm.state.choose` withdrawn | Approve the changes under Rules |
| F7 | How each memory primitive has its indices written | Decided by the owner: the declarations stand, and a call writes a generic argument or passes the permission |
| F8 | A generic parameter, logical or type, that no ordinary parameter determines, in an entry's type | Allowed as an explicit parameter: the call fixes it with a generic argument or a passed entry, or it takes a declared default; nothing in scope fixes it |
| F9 | An entry whose type mentions an earlier entry, and a `gives` entry that mentions the `needs` entries | Allowed, entries taken in order (`fn.contract.determined.gives`) |
| F10 | Where roots are granted | The selected executable `main` and a generated test entry. A designated foreign entry is deferred |
| F11 | How the roots are defined | `Abort`, `Heap` and `Globals` are built-in permissions |
| F12 | `abort` takes `&Abort`, in the core as in the library, and `assert` with it | Yes |
| F13 | No built-in operation tests at run time: arithmetic, a narrowing `as` and signed `MIN / -1` are proved | Yes. Reverses the checked column of `ops.split` |
| F14 | How a test is written and how one function serves both | `Assurance`, with `Proved` and `Asserted` named as a type argument and the bound as `A::exempt() \|\| p`; an `Asserted` caller states `Asserted::exempt()` with a lemma |
| F15 | What `as` converts | Integer types and `char` to `u32`; never a change of value; not an interface |
| F16 | Allocation | One family of containers, each taking its allocator; `Allocator` has a `Needs`, and that of `System` is `Heap` |
| F17 | Authority for other operating-system effects | Deferred with `Host` |
| F18 | Storing a root permission in a field | Allowed. Guarantees are stated over reach |
| F19 | `acquire` of a `static mut` needs `&Globals` | Yes, as a gate on acquisition |
| F20 | A trusted import lists the root of each operation it performs | Yes |
| F21 | `debug` stays ambient | Yes, as a named diagnostic exception |
| F22 | C callbacks | Existing eligibility and entry rules apply |
| F23 | The decided examples the second part changes | Read and classified on 2026-12-08 in [assurance-arithmetic](../../issues/assurance-arithmetic.md); the rewrites are proposed with acceptance as expectation changes |
| F24 | A test inside a function generic in its assurance, in a development build | Kept: one copy with a dictionary, and a test that cannot fire when given `Proved` |
| F25 | `()` as an entry's type and as the `Token` of `Proved` | `()` is both a logical and a runtime type. Its contract position is retained. An omitted unit argument is supplied by the call, including for [generated calls](../../issues/contract-unit-at-generated-calls.md) |

Acceptance criteria: each rule's examples have the verdicts given once
moved to `litmus/`; the F6 examples are changed as listed under Rules,
and the later F23 audit records the migration for root authority and
proved operations; the standard
library's implementations for the memory permissions and `Alive` are
checked, with no trusted declaration added; the model proves the statement
about the abort state and the property of `fail`; and the trust model
names the executable-entry grant.

Limits of what has been verified:

- The [function-kind decision](../../issues/fungible-law-call-kind.md)
  makes abstract `Fungible::same` calls resource steps unless the signature
  establishes a pure kind. The proposed kind fixtures are paper cases.

- The examples are paper fixtures. Parsing and repository checks supply
  fixture validation. Semantic verdicts await the corresponding build.
- In `generic-over-assurance`, the two lemmas' bodies and every hole are
  what `compute` and `linear` are expected to find. That `linear` carries
  a bound of the form `A::exempt() || q` to each operation, which is what
  spares a generic function a written step, has not been tried.
- The examples of the second part were counted against the decided
  examples by a text search. Which of those change verdict is not known.
- A default is used by `fn.contract.determined` and declared by no rule
  yet. `default-taken` uses a default that is a type, which parses; a
  default that is a value does not parse today.
- How a call writes one type argument and leaves another to inference, as
  `u8::narrow<Asserted>(x)` leaves the source type, is not settled by any
  rule here.
- How a closure that is not `move` borrows a root from the function it is
  written in follows `fn.closure` as written and has no example.
- Whether a root permission may be stored in a `static mut` is left as
  ordinary storage rules allow it. A second thread needs access to
  `Abort` as well. Cross-thread root transfer is deferred to threading.
- Stack exhaustion and non-termination are outside every capability here.
- The proofs in `agreeing-state` and the sketch for `PointsTo` are written
  on paper. Whether a hole closes each step as written is not known.
- That the memory permissions and `Alive` have checked implementations
  rests on `perm.define`; `std::mem` and `std::lifetime` do not yet
  declare them.
- That a struct of permissions with dependent fields derives `Fungible`
  through its shape has not been tried.
- The claim of "What is and is not guaranteed" is argued, not proved.
- A fresh-session adversarial review was done on 2026-12-08; its findings
  and their answers are logged in
  [fungible-contracts](../../issues/fungible-contracts.md). The owner
  accepted the RFC on 2026-12-08.

Verification of the build: the examples as litmus programs on every
stage; each new check weakened in turn to see its rejected examples
accepted; the type checker and elaboration compared with their Lean
references on generated programs that put several permissions of one type
in scope; for the second part, core programs with an `abort` and no
operand, and programs whose entry lists no `Abort`, run against the
model's statement.

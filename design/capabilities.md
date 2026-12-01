# Capabilities

- **Status:** proposed

A proposal for how a program comes by the authority to stop abnormally, to
allocate, to reach the operating system and to touch global state, and for
how arithmetic is written in code that has no authority to stop.
Everything here is on paper. Nothing has been checked by a tool.

## The problem

`overview.rule.signatures` says that everything a function needs appears
in its signature and that there are no ambient capabilities. This function
has an empty contract and uses four.

```proverb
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

So a reader of a signature cannot conclude that a function never aborts,
allocates nothing, opens no socket, or returns the same result for the
same arguments. A reviewer reads signatures first, and reads little else
of code that a tool wrote. The more of a program is written that way, the
less a longer signature costs and the more it is worth for a signature to
rule things out.

## What other languages do

| Language | Aborts and panics | Allocation | Operating system |
|---|---|---|---|
| C, Go | Untracked | Ambient | Ambient |
| Rust | Untracked. Absence of panics is shown, if at all, by inspecting the linked binary | A global allocator. Containers generic over an allocator are not stable | Ambient through the standard library |
| Zig | Untracked | An allocator is passed to whatever allocates, by convention. Nothing stops a function from reaching one another way | Recent versions pass an I/O interface the same way, also by convention |
| Ada with SPARK | Absence of run-time errors is proved, function by function | Restricted | Global state is declared in each contract |
| Koka, and effect systems generally | An effect in the function's type, inferred, with handlers | An effect | An effect |
| Pony, Austral | Untracked | Ambient | A root capability is given to the entry point and passed down. Austral's is a linear value |
| WebAssembly with WASI | A trap | Linear memory | Only handles the host gave the module |

Two families make authority visible. Effect systems add a second type
language for what a function does. Capability systems add nothing: a
function can do what the values it was given allow. Proverb already has
the second family's mechanism, a permission in `needs` that is erased, and
an accepted convention that follows it, an allocator and a runtime passed
as arguments. What is missing is that the authority should start at one
place, and that nothing reaches it another way.

## The design

**Authority is a permission or a value, never a name.** It is a permission
where there is nothing to hold at run time, and a value where there is. A
function has it only through its signature, and every chain of signatures
starts at an entry.

### Root permissions

The standard library declares four permission types that no function can
create.

| Permission | Holding it allows |
|---|---|
| `Abort` | Stopping the process abnormally |
| `Heap` | Taking memory from the system allocator |
| `Host` | Calling the operating system |
| `Globals` | Acquiring a `static mut` |

They are ordinary permissions (`perm.value`): never `Copy`, borrowed by
`&` in a `needs` block, found among the permissions in scope by exact type
(`fn.contract.discharge`). So a use costs a line in the signature and
nothing at the call:

```proverb
fn abort() -> ! needs(&Abort)
fn assert(c: bool) needs(&Abort) gives(@c)

fn parse_port(s: &str) -> u16 needs(&Abort) {
    let n = parse_u32(s);
    assert(n < 65536);                 // &Abort found in scope
    n as u16
}
```

### The entry

An executable's entry lists the root permissions the program has, by
value, each at most once, and nothing else in `needs`.

```proverb
fn main() -> u32 needs(Abort, Heap, Host) { .. }   // may stop, allocate and call the system
fn main() -> u32 needs(Abort) { .. }               // computes; no heap, no system
fn main() -> u32 { .. }                            // and is proved never to abort
```

A program's whole authority is that one line. Permissions are erased, so
the launcher's code does not change; the rule is in what the checker
accepts as an entry.

A defined `extern fn` is the other kind of entry. It may list root
permissions in the same way, and a foreign caller is taken to grant them.
Without that an exported function could not allocate.

Only the standard library declares root permissions. A capability of a
program's own is an ordinary permission that its code creates with the
token rules, and needs nothing from the entry.

### Abort

A function reaches the abort state only by holding `&Abort`, because
`abort` needs it and so does everything that calls `abort`. Two things
follow that no test could show:

- a function without `&Abort` never stops the process, whatever it calls;
- a program whose entry does not list `Abort` never reaches the abort
  state. This is a statement about the core that the model can prove.

It does not cover a function that runs forever, a stack that runs out, or
a trusted import whose contract is false.

### Arithmetic

`+` is checked today: it tests at run time and aborts (`ops.split`). If
that needed `&Abort`, nearly every function would need it and it would say
nothing. Code without `&Abort` needs arithmetic as well, and there the
bound has to be a proof obligation with no test.

A function chooses between the two with a type parameter.

```proverb
interface Mode {
    type Token;                                    // a permission type
    type Bound(p: Prop);                           // a proof type: what the caller owes for p

    logic fn intro(p: Prop, h: @p) -> Bound(p);
    logic fn weaken(p: Prop, q: Prop, h: Bound(p), f: @(p ==> q)) -> Bound(q);

    fn fail() -> ! needs(&Token, Bound(False));
}

struct Checked;                                    // the test is made at run time
struct Proved;                                     // the bound is proved, and there is no test

impl Mode for Checked {
    type Token = Abort;
    type Bound(p: Prop) = @True;
    fn fail() -> ! needs(&Abort) { abort() }
}

impl Mode for Proved {
    type Token = ();
    type Bound(p: Prop) = @p;
    fn fail() -> ! needs(@False) { unreachable(_) }
}
```

Each integer operation is a method with a mode:

```proverb
impl u32 {
    pub fn add<M: Mode>(self, b: u32) -> (r: u32)
        needs(&M::Token, M::Bound(self + b < pow2(32)))
        gives(@(r === self + b))
    {
        let (r, over) = self.overflowing_add(b);
        if over { M::fail() }                      // over contradicts the bound: weaken to Bound(False)
        r
    }
}
```

- At `Checked` the contract reduces to `needs(&Abort)`
  (`perm.lookup.normalize`): the test is made and a failure aborts.
- At `Proved` it reduces to `needs(@(self + b < pow2(32)))`: the branch
  cannot be reached and no test is compiled.

**The operator.** `a + b` on integers means `a.add<M>(b)`, and likewise
for the other checked operations of `ops.split`. Where a mode is not
written, at an operator or at any call, it is taken from the signature of
the enclosing function:

1. if the function has a type parameter bounded by `Mode`, that parameter;
2. otherwise, if its `needs` block holds `&Abort`, `Checked`;
3. otherwise `Proved`.

A mode may always be written: `a.add<Proved>(b)` in a function that holds
`&Abort` gives the untested form. Because the default is a function of the
signature alone, it is settled during type checking and does not depend on
which permissions are in scope at the call.

**User code** takes a mode in the same way, and is written once.

```proverb
fn sum<M: Mode>(xs: &[u32]) -> (t: u32)
    needs(&M::Token, M::Bound(total(xs) < pow2(32)))
    gives(@(t === total(xs)))
{
    let mut t = 0u32;
    let mut i = 0;
    while i < xs.len() {
        t = t + xs[i];      // needs M::Bound(t + xs[i] < pow2(32)): weaken, by a lemma on prefixes of total
        i += 1;             // i + 1 < pow2(64) is provable here: intro
    }
    t
}
```

A caller that holds `&Abort` calls `sum(&xs)` and gets tests. A caller
that does not must prove the bound on the total and gets none. The body is
checked once, with `M` abstract, as any generic function is.

**Compilation** is that of any generic (`gen.compile`). A release build
specializes: a mode-generic function used in both modes is compiled twice,
and its `Proved` copy has no tests. A development build passes a
dictionary to a mode-generic function. At a written or defaulted concrete
mode the integer operations are core primitives, as now: the checked one
takes the permission as an operand and the proved one a proof
(`core.check.prim`), so ordinary arithmetic costs nothing new to compile.

### Allocation

The system allocator needs `&Heap`. The `Allocator` interface gains an
associated permission, as `Iterator` has (`gen.interface.perm`):

```proverb
interface Allocator<by: AllocId> {
    type Needs;
    fn alloc(&mut self, size: usize, align: usize) -> (r: Option<Raw<by>>) needs(&Needs, ..) gives(..);
    fn free(&mut self, p: Ptr<u8>, size: usize) needs(Block(by, p.addr, size), ..);
}

impl Allocator<SYS> for System { type Needs = Heap; .. }       // an arena's Needs is ()
```

`System` stays a zero-sized value anyone may make; it is inert without
`&Heap`. `free` needs no root permission: the block token is the authority
to give memory back. So the everyday containers keep their shape and
their `Drop`:

```proverb
impl<T> Vec<T> {
    fn try_push(&mut self, x: T) -> Result<(), T> needs(&Heap)
    fn push(&mut self, x: T) needs(&Heap, &Abort)              // aborts when allocation fails
}
```

A function that takes an allocator states the allocator's need, as a
function that takes an iterator does:
`fn build<A: Allocator<a>>(alloc: &mut A, ..) needs(&A::Needs)`.

### The operating system

Every trusted import of a system call in the standard library needs
`&Host`. A runtime is a value that owns the permission, and that value is
what is passed down.

```proverb
struct Blocking { host: Host, .. }
impl Blocking { fn new() -> Blocking needs(Host) }             // takes it by value
impl Fs for Blocking { .. }
impl Net for Blocking { .. }

fn load<I: Fs>(io: &mut I, path: &str) -> Result<Config, IoError>
```

There are two levels. A subsystem is an interface the runtime implements:
files, the network, the clock, entropy, the environment and arguments,
processes, and the scheduling interfaces of concurrent I/O. A bundle is an
interface that builds on several, with `Io` building on all of them. Code
generic over `I: Fs` cannot open a socket, because there are no interface
values and no way to ask for more than the bound (`gen.no-dyn`). Anything
finer than a subsystem is a value scoped to a resource, such as an open
directory whose methods reach only beneath it. That is library design and
needs no rule.

A runtime is a value and not a permission because it has state at run
time, and because printing already takes one as an argument.

### Global state

`acquire` of a `static mut` needs `&Globals`. `release` needs nothing
beyond the permission it returns. A function without `&Globals` reads
statics and changes none.

### What stays ambient

`debug` (`text.debug`). It changes nothing a contract can see, and a build
setting removes every call.

### Trusted imports

A trusted declaration already asserts a frame: that the function touches
no storage the program holds a permission for, beyond what its `needs`
block takes (`trust.import.all-trusted`). The assertion grows by one
clause: the function does not stop the process, take memory from the
system allocator or call the operating system unless its `needs` block
borrows `Abort`, `Heap` or `Host`. A package that imports `write` with an
empty contract has then stated something false, in the one place where a
false statement is already possible (`trust.no-assume`), and that place is
listed in the build's report of trusted contracts.

Which packages may contain an import block at all is a question for the
package manifest, with the design of packages.

### Storing a capability

Nothing changes: a permission may be a field of any struct (`perm.fields`).
The runtime above depends on it. What a function may do is therefore
bounded by its `needs` block and by what the types of its parameters hold,
so the types are read as well as the contract. A class of types barred
from fields would close that at the cost of a new bound on every type
parameter, and is not proposed.

## What a signature then says

| The signature has | So the function |
|---|---|
| No `&Abort` and no mode parameter | Never stops the process, and contains no overflow test |
| No `&Heap` and no allocator's `Needs` | Takes no memory from the system allocator |
| No runtime parameter | Makes no system call |
| No `&Globals` | Changes no global state |
| None of these, and no parameter whose type holds one | Returns a result that depends only on its arguments, if it returns |

## Options for arithmetic

| Option | For | Against |
|---|---|---|
| A. `+` always needs `&Abort`; untested arithmetic is a named method | No new mechanism | Nearly every function holds `&Abort`, or its arithmetic is unreadable |
| B. Two operations, and the operator picks by the signature | Small. No test without `&Abort` | A library function over numbers is written twice |
| C. A contract with alternatives: `needs(&Abort) or needs(@bound)` | One signature | The body is checked and compiled once per alternative, some proof steps exist in one alternative only, and it is a new general feature |
| D. One erased argument that is either the permission or the proof | One body | Compiled code cannot depend on an erased value, so the test stays even when the proof was passed; and the search for a `needs` entry would have to construct a value |
| E. A mode type parameter (above) | One body, checked once. No test at `Proved`. Compiled as any generic | Authors of mode-generic code meet `Bound` and `weaken`. One rule for the default |

E is recommended. It is D with the choice moved from an erased value to a
type, which is what lets a build specialize on it.

## Options for allocation

| Option | For | Against |
|---|---|---|
| A. One container family: every container takes its allocator at each call, and `System` holds `Heap` | One `Vec`. Which allocator is used is written at every call | No container implements `Drop`, so each is released by hand on every path, and `?` is refused while one is live ([cleanup on early exit](../issues/cleanup-on-early-exit.md)). `Clone`, collecting and formatting to a string need an allocator parameter |
| B. Keep the everyday containers; allocation from the system needs `&Heap` (above) | `Drop` stays. Everyday code changes by a line in the signature. Interfaces change only by an erased `Needs` | Two container families remain (`mem.containers.sys`). `Allocator` gains `Needs` |

B is recommended. Both make allocation visible in every signature; A adds
uniformity and makes the open question on cleanup block all container
code.

## Costs

- **Signatures change in chains.** Adding an abort deep in a call tree
  changes every signature up to the entry. That is the point, and it is
  also the size of the difference a reviewer reads.
- **Interfaces fix what implementations may do.** A method whose contract
  has no `&Abort` cannot abort in any implementation. `Clone` for a
  container allocates, so `Clone` needs an associated `Needs`. `Drop`, the
  comparison interfaces, `Hash` and the formatting interfaces are proposed
  without one, so none of them can abort or allocate from the system.
- **Compile time.** The default mode is read from a signature. Arithmetic
  at a concrete mode is a primitive. A release build compiles a
  mode-generic function once per mode it is used at.
- **One more thing is trusted:** that a root permission exists only where
  an entry was given it.

## What it needs

| Piece | Kind | State |
|---|---|---|
| Root permission types, and an entry that may need them | Language and library | Proposed here. The executable entry and a defined `extern fn` admit no `needs` today |
| `abort` and `assert` need `&Abort` | Library | Proposed here |
| `Mode`, `Checked`, `Proved`; integer operations with a mode parameter | Library | Proposed here |
| The default for an unwritten mode | Elaboration | Proposed here. The first type argument chosen from the enclosing signature |
| For a goal `M::Bound(p)` with `M` abstract: a fact of that type in scope, or else `p` as a hole and `intro` | Elaboration | Proposed here |
| An associated type that is a proof type and takes a `Prop` | Generics | Not in the specification. Associated permission types and opaque logical parameters are (`gen.interface.perm`, `gen.assoc`) |
| The checked core primitives take `&Abort` as an operand | Core | Proposed here |
| `Allocator::Needs`; `&Heap` on the import of the system allocator | Library | Proposed here |
| `&Host` on imports of system calls; runtimes own `Host` | Library | Proposed here |
| `acquire` needs `&Globals` | Language | Proposed here |

## Rules this would change

Nothing is changed by this record while it is proposed.

| Rule | Change |
|---|---|
| `overview.rule.signatures` | Becomes true, with `debug` named as the exception |
| `overview.aborts` | The four ways to stop remain; each needs `&Abort` |
| `ops.split` | The checked column is tested at `Checked` and proved at `Proved` |
| `ops.abort`, `ops.assert` | Need `&Abort` |
| `ops.checked.elide` | Unchanged: a test at `Checked` that is proved unnecessary may still be omitted |
| `compile.overflow` | A `Checked` operation is tested in every build mode; a `Proved` one in none |
| `core.check.prim` | A checked primitive has a permission operand |
| `mem.containers.sys`, `mem.alloc.failure` | The everyday containers need `&Heap` to allocate and `&Abort` to abort on failure |
| `static.mut.acquire` | Needs `&Globals` |
| `trust.import.all-trusted` | The frame gains the clause on root permissions |
| `trust.base` | Gains the creation of root permissions at an entry |
| The entry obligations of [the launcher](executable-entry.md) and the input obligations of [foreign entries](conservative-extern.md) | Root permissions are admitted in `needs` |

## Trust

Two additions to [the trust model](TRUST.md), to be made when this is
accepted.

| Kind | What is asserted |
|---|---|
| Trusted rule | At an entry, one permission of each root type its `needs` block lists comes into being, and a root permission comes into being nowhere else. The types carry no invariant that creating one could break |
| Assumption | Whoever calls an exported function from outside has the authority its `needs` block lists. The wider frame of a trusted import falls under the existing assumption about C contracts |

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| K1 | Authority starts at an entry: an executable's `main` and a defined `extern fn` may list root permissions in `needs`, and nothing else is ambient | Yes |
| K2 | `abort` and `assert` need `&Abort` | Yes |
| K3 | How arithmetic works without `&Abort` | Option E, the mode parameter |
| K4 | The default for an unwritten mode | From the enclosing signature alone, by the three steps above |
| K5 | Which operations take a mode | Only the checked column of `ops.split`. Indexing, division, shifts and `unwrap` stay proved everywhere |
| K6 | Allocation | Option B: `&Heap`, the everyday containers kept, `Allocator` gains `Needs` |
| K7 | The operating system | A `Host` permission owned by a runtime value; subsystems are interfaces, and `Io` builds on all of them |
| K8 | Storing a capability in a field | Allowed, as `perm.fields` says. No class of types barred from fields |
| K9 | `acquire` of a `static mut` needs `&Globals` | Yes |
| K10 | The frame of a trusted import gains the clause on root permissions | Yes. Which packages may import at all goes to the package design |
| K11 | `debug` stays ambient | Yes |
| K12 | Which standard interfaces have a `Needs` | `Iterator`, `Allocator` and `Clone`. Not `Drop`, the comparison interfaces, `Hash` or the formatting interfaces |
| K13 | Names: `Abort`, `Heap`, `Host`, `Globals`; `Mode`, `Checked`, `Proved`, `Bound`, `intro`, `weaken`, `fail` | `Abort` matches `abort()` and `overview.aborts`; the rest are placeholders |

## Not done

- No example here has been checked. `sum` has not been written out with
  its lemma, so the weight of `weaken` in real code is not known.
- How each root permission is defined from `Token`.
- The default rule names `Checked` and `Proved`, and
  `overview.rule.interfaces` says the language knows interfaces and not
  library types. A statement over the interface alone would be: the
  implementation of `Mode` whose `Token` the enclosing `needs` block
  borrows, preferring one that is not `()`.
- The written form of an associated type with a logical argument that is a
  proposition. `Bound(p)` is used here; `gen.assoc` has `Inside<k>`.
- A narrowing `as` and the compound assignments have no method form in
  which to write a mode.
- How the body of a closure that is not `move` reaches `&Abort`. A `move`
  closure's is part of its `Needs` (`fn.closure.move.needs`).
- A second thread needs `&Abort` as well. Whether root permissions can be
  shared or split waits on threads.
- Stack exhaustion and non-termination are outside every capability here.
- Whether a function without `&Abort` may be given a larger share of the
  proof search's time, since each of its arithmetic operations is now an
  obligation.
- Tests as entries: a test that needs no `Host` touches nothing outside
  itself, once there is a test runner to grant what a test lists.

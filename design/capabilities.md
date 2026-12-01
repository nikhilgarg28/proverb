# Capabilities

- **Status:** proposed

A proposal for how a program comes by the authority to stop abnormally, to
allocate, to reach the operating system and to acquire global state, and
for how arithmetic is written in code that has no authority to stop.
Everything here is on paper. No example has been checked by a tool.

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

So nothing about a function's inputs tells a reader that it never aborts,
allocates nothing or opens no socket. A reviewer reads signatures first,
and reads little else of code that a tool wrote. The more of a program is
written that way, the less a longer signature costs and the more it is
worth for a signature to rule things out.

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
function can do what the things it was given allow. Proverb already has
the second family's mechanism, a permission in `needs` that is erased, and
an accepted convention that follows it, an allocator and a runtime passed
as arguments. What is missing is that the authority should start at one
kind of place, and that nothing reaches it another way.

## The design

**Authority is a permission or a value, never a name.** It is a permission
where there is nothing to hold at run time, and a value where there is. It
reaches a function only through that function's inputs, and every chain of
inputs starts at an entry.

### Root permissions

`Abort`, `Heap`, `Host` and `Globals` are permission types declared by the
specification (`mod.std.builtin`), beside `Token`. They take no parameters
and have no fields.

- No token rule mentions them (`perm.rules`), so no Create, Split or
  Update yields one, at any location.
- They are not structs, so no literal builds one.
- No function, trusted or not, returns one that it was not given.

A value of a root type therefore exists only because an entry was granted
it. A root permission is otherwise an ordinary permission (`perm.value`):
move-only, `Discard`, borrowed by `&` in a `needs` block, found among the
permissions in scope by exact type (`fn.contract.discharge`), and allowed
in a field (`perm.fields`). A use costs a line in the signature and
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

A capability of a program's own is not a root. It is an ordinary
permission that the program's code creates with the token rules, and it
needs nothing from an entry.

### What each root authorizes

Each root authorizes one abstract operation. What the operation does
inside the host is part of the operation and needs no second root.

| Authority | Operation | Carried by |
|---|---|---|
| `Abort` | Ending the process abnormally | The core's `abort`, and a trusted import that may end the process |
| `Heap` | Obtaining a block from the system allocator | The trusted import of the allocating function |
| The block token `Block(SYS, a, n)` | Returning that block | The trusted import of `free`. No root: giving back what is owned needs no new authority |
| `Host` | Every other interaction with the operating system | Every other trusted import that makes or may make a system call |
| `Globals` | Acquiring a `static mut` | `acquire` |
| None | Writing a diagnostic line to standard error | `debug`, the one exception (below) |

So the system allocator may map memory, `free` may unmap it and `abort`
may raise a signal, each under its own authority. A function with two
independent effects needs both: an imported function that allocates and
may also end the process needs `&Heap` and `&Abort`.

### Entries

An entry is a function that is entered from outside checked code. There
are two kinds: the function the launcher selects as an executable's
`main`, and every defined `extern fn`.

```proverb
fn main() -> u32 needs(Abort, Heap, Host) { .. }   // may stop, allocate and call the system
fn main() -> u32 needs(Abort) { .. }               // computes; no heap, no system
fn main() -> u32 { .. }                            // and never reaches the abort state

pub extern fn decode(x: u32) -> u32 needs(Abort, Heap) { .. }
```

**The grant.** An entry may list root permissions in `needs`, by value,
each at most once, and nothing else. When it is entered from outside, one
permission of each listed type is present at the start of its body. This
is the only way a root permission comes to exist.

- The grant is not a function and cannot be called. It is a rule about
  the two kinds of declaration, applied where they are classified today:
  entry selection from checked, unerased core, and `core.check.foreign`.
- It belongs to the boundary and not to the function. `main` or an
  `extern fn` called from Proverb code is an ordinary call, and its `needs`
  block is discharged by the caller like any other.
- Every other entry obligation stands: no proofs, no other permissions, no
  logical inputs, and the admitted value types of the foreign boundary.
- Permissions are erased, so the launcher's code does not change.

**A program's authority** is the union of its entries' lists. For an
executable with no defined `extern fn` that is the one line on `main`. A
library has no `main`: each exported function states what its foreign
caller is taken to grant, and each such grant is an assumption about that
caller.

**Callbacks.** A function with a `needs` block does not give a function
pointer (`fn.pointer.from`), so an `extern fn` that lists a root cannot be
passed as a callback address. No exception is proposed. A callback that
needs authority waits for a designed boundary of its own.

### Reach

Root permissions may be stored, lent and captured, so what a function can
do is not read from its `needs` block alone. A function's *reach* for a
root is everything through which it could use one:

| Source | Example |
|---|---|
| Its `needs` block, with tuples and associated types of known implementations reduced (`perm.tuple`, `perm.lookup.normalize`) | `needs(&Abort)`, `needs(&(Abort, Heap))` |
| An associated permission of an abstract implementation | `needs(&A::Needs)`: whatever the caller's allocator names |
| The values of its parameters, `self` included, to any depth of field | A runtime holds `Host`; a struct may hold `Abort` in a private field |
| Closures it is passed | The body borrows permissions from where the closure was written (`fn.closure`), or carries them (`fn.closure.move.capture`) |
| Storage it has a permission for | An initialized cell holds what its stored value holds (`mem.cell.owns`) |
| Global storage, if `Globals` is itself in reach | A `static mut` whose stored value holds a permission |

**The guarantee.** A function performs the operation of a root only if
that root is in its reach. Two weaker statements follow from a signature
alone, without looking inside any type:

- a function cannot ask its caller for a root that its `needs` block does
  not list;
- a function all of whose parameter types hold no permission, take no
  closure and grant no storage has exactly the reach its `needs` block
  states.

Reach through a private field is not visible in a signature. It is
visible in the declarations of the parameter types, and a tool can print
it for a function. Making it empty by rule would take a class of types
barred from holding a root, with a bound on every type parameter. That is
not proposed.

### Abort

**In the core.** The core's `abort` takes the permission as an operand:
`abort(a)` with `a : &Abort`. A checked primitive that may abort takes the
same operand (`core.check.prim`). A core function with an empty `needs`
block and the body `abort` is rejected by the core checker. Elaboration is
not trusted, so the rule has to be here and not only in the declaration of
the library function. `Abort` is recognized by the core as a built-in
type, not by name lookup in a library.

**The statement** for the model to prove, with the trusted imports'
contracts assumed:

> In a run entered at an entry `e`, the abort state is reached only if
> `Abort` is in the reach of `e`: because `e` lists it, or because an
> earlier entry of the same process was granted it and left it in storage
> that `e` can reach.

For an executable with no defined `extern fn` this reads: the program
reaches the abort state only if `main` lists `Abort`.

It does not cover a function that runs forever, a stack that runs out, or
a trusted import whose contract is false.

### Arithmetic

`+` is checked today: it tests at run time and aborts (`ops.split`). If
that needed `&Abort`, nearly every function would need it and it would say
nothing. Code without `&Abort` needs arithmetic as well, and there the
bound has to be a proof obligation.

A function chooses between the two with a type parameter.

```proverb
interface Mode {
    type Token;                                    // a permission type
    type Bound(p: Prop);                           // a proof type: what the caller owes for p

    logic fn intro(p: Prop, h: @p) -> Bound(p);
    logic fn weaken(p: Prop, q: Prop, h: Bound(p), f: @(p ==> q)) -> Bound(q);

    fn fail() -> ! needs(tok: &Token, bound: Bound(False));
}

struct Checked;                                    // the test is made at run time
struct Proved;                                     // the bound is proved

impl Mode for Checked {
    type Token = Abort;
    type Bound(p: Prop) = @True;
    fn fail() -> ! needs(tok: &Abort, bound: @True) { abort() }
}

impl Mode for Proved {
    type Token = ();
    type Bound(p: Prop) = @p;
    fn fail() -> ! needs(tok: &(), bound: @False) { unreachable(bound) }
}
```

`Mode`, `Checked` and `Proved` are declared by the specification
(`mod.std.builtin`). `Checked` and `Proved` are the only implementations
of `Mode`.

**The integer operations** are methods with a mode. In full:

```proverb
impl u32 {
    pub fn add<M: Mode>(self, b: u32) -> (r: u32)
        needs(tok: &M::Token, bound: M::Bound(self + b < pow2(32)))
        gives(@(r === self + b))
    {
        let (r, over) = self.overflowing_add(b);
        // known: r === (self + b) % pow2(32), and over <==> self + b >= pow2(32)
        if over {
            let no: @(self + b < pow2(32) ==> False) = _;          // linear, from over
            M::fail() # {bound: M::weaken(self + b < pow2(32), False, bound, no)}
        }
        prove(r === self + b) by mod_small(self + b, pow2(32), _); // !over: the sum is its own remainder
        r
    }
}
```

At `Checked` the contract reduces to `needs(&Abort)`
(`perm.lookup.normalize`). At `Proved` it reduces to
`needs(@(self + b < pow2(32)))`, and the branch cannot be reached.

**Which operations.** The checked column of `ops.split` and nothing else:

| Operation | Written | Means, at the mode `M` of the place it is written |
|---|---|---|
| `+`, `-`, `*`, negation | `a + b` | `a.add<M>(b)` and so on |
| Compound assignment | `a += b` | `a = a.add<M>(b)`. To write a mode, write the long form |
| Narrowing conversion | `x as T` | `T::narrow<M>(x)`, with the bound that `x` is a value of `T` |
| Signed division and remainder | `a / b` | The divisor is not zero: a proof obligation in every mode. `a === MIN && b === -1` is the overflow case and follows `M` |

Indexing, slicing, shifts, `unwrap` and the rest of the proved column stay
proved in every mode.

**The default.** The mode of an operator or of a call is the first of
these that applies.

1. The mode written at the call: `a.add<Proved>(b)`.
2. A mode that ordinary type inference fixes from the argument types or
   the expected result.
3. If the enclosing function has exactly one type parameter bounded by
   `Mode`, that parameter. If it has more than one, the mode must be
   written, and leaving it out is an error.
4. `Checked`, if the enclosing function's `needs` block lists `Abort`: by
   value, by `&` or by `&mut`, alone or as a component of a tuple, after
   associated types of known implementations are reduced. An associated
   type of an abstract implementation does not count.
5. `Proved`.

The enclosing function of a closure body is the function in which the
closure is written. The rule reads a signature and nothing else, so it is
settled during type checking and does not depend on which permissions
happen to be in scope. A function that holds `Abort` only in a field of a
parameter defaults to `Proved`; where it wants a test it writes
`a.add<Checked>(b) # {tok: &self.abort}`.

No implementation is looked up by its `Token`. Steps 4 and 5 name the two
types the specification declares.

**Discharging a bound.** At `Checked` and `Proved` the type `M::Bound(p)`
reduces, and what is left is `@True` or an ordinary hole for `p`. With `M`
abstract a goal `M::Bound(p)` is met in one of two ways, and by nothing
else: a fact of exactly that type in scope; or `p` discharged as a hole,
and `M::intro`. Getting `M::Bound(q)` from `M::Bound(p)` is never found. It
is written, with `M::weaken` and a proof of `p ==> q`, as in the body of
`add` above and of `sum` below.

**Compilation.**

| | At a concrete mode | In the body of a mode-generic function |
|---|---|---|
| Release build | `Checked`: the checked primitive, tested. `Proved`: the proved primitive, no test | Specialized, so the same as the left column. A function used at both modes is compiled twice |
| Development build | The same: the mode is known where the call is written | One copy that takes a dictionary (`gen.compile`). The test is compiled, and a failure calls the dictionary's `fail`. Called at `Proved`, the test cannot succeed, and it is still there |

So the promise is: a `Checked` operation is tested in every build; a
`Proved` operation at a concrete mode is tested in none; a mode-generic
body has no test at `Proved` in a release build, and in a development
build has one that cannot fire. Development builds keep one compilation
strategy for all generics, at the price of that test.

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
`&Heap`. `free` needs no root. So the allocator-taking containers remain
the underlying form, and the everyday containers keep their shape and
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

This removes ambient allocation without changing how a container is
released. Whether there should be one public family of containers or two
is a separate question, and it belongs with
[cleanup on early exit](../issues/cleanup-on-early-exit.md).

### The operating system

A runtime is a value that owns `Host`, and that value is what is passed
down.

```proverb
struct Blocking { host: Host, .. }
impl Blocking { fn new() -> Blocking needs(Host) }             // takes it by value
impl Fs for Blocking { .. }
impl Net for Blocking { .. }

fn load<I: Fs>(io: &mut I, path: &str) -> Result<Config, IoError>
```

There are two levels. A subsystem is an interface a runtime implements:
files, the network, the clock, entropy, the environment and arguments,
processes, and the scheduling interfaces of concurrent I/O. A bundle is an
interface that builds on several, with `Io` building on all of them.

A bound restricts the caller's side of the interface. Code generic over
`I: Fs` can invoke only the methods of `Fs`, because there are no
interface values and no way to ask for more than the bound (`gen.no-dyn`).
It says nothing about the implementation: a runtime's `Fs` methods hold
the whole of `Host` and may use the network. A value that can only reach
files, or only one directory, is a different type that holds less, and is
library design.

A runtime is a value and not a permission because it has state at run
time, and because printing already takes one as an argument.

### Global state

`acquire` of a `static mut` needs `&Globals`. `release` needs nothing
beyond the permission it returns. `Globals` gates acquisition and nothing
after it: what `acquire` gives is an ordinary memory permission, and
whoever is lent it may write the storage.

```proverb
static mut COUNT: u32 = 0;

fn bump(p: Ptr<u32>) needs(cell: &mut PointsTo<u32>(p.addr, 1)) { .. }   // accept: writes storage it was lent

fn tick() needs(&Globals) {
    match COUNT.acquire() {
        Some(p) => { bump(p); COUNT.release(p); }
        None => {}
    }
}

fn sneak() { let p = COUNT.acquire(); }            // reject: nothing gives &Globals
```

So a function without `Globals` in its reach begins no access to mutable
global storage. It may still change storage that was already acquired and
lent to it.

### What stays ambient

`debug` (`text.debug`) is a diagnostic exception. It writes outside the
program with no authority, changes nothing a contract can see, and a
build setting removes every call. Every statement here that a function or
a program touches nothing outside itself is true up to `debug`.

### Trusted imports

A trusted declaration already asserts a frame: that the function touches
no storage the program holds a permission for, beyond what its `needs`
block takes (`trust.import.all-trusted`). The assertion grows by one
clause: the function performs none of the operations in the table of
roots unless its `needs` block holds the authority that table names for
it. A package that imports `write` with an empty contract has then stated
something false, in the one place where a false statement is already
possible (`trust.no-assume`), and that place is listed in the build's
report of trusted contracts.

Which packages may contain an import block at all is a question for the
package manifest, with the design of packages.

## What can be concluded

| Not in the function's reach | Then, up to `debug` and given true trusted contracts |
|---|---|
| `Abort` | It does not end the process. It may still contain a test, if a mode-generic callee was compiled with a dictionary |
| `Heap` | It takes no block from the system allocator. It may free one it owns |
| `Host` | It makes no system call other than those inside allocation, freeing and abort |
| `Globals` | It acquires no `static mut` |
| Any of the four | Its result, if it returns, depends only on its arguments and on storage it was lent |

From a signature alone, each row holds with "not requested from the
caller" in place of "not in reach".

## Worked example: `sum`

Written once, with the proof steps explicit.

```proverb
logic fn prefix_sum(s: Seq<Nat>, n: Nat) -> Nat {
    if n === 0 { 0 } else { prefix_sum(s, n - 1) + s[n - 1] }
}
logic fn total(s: Seq<Nat>) -> Nat { prefix_sum(s, s.len()) }

logic fn prefix_step(s: Seq<Nat>, n: Nat)
    -> @(prefix_sum(s, n + 1) === prefix_sum(s, n) + s[n]) { _ }

#[decreases(m - n)]
logic fn prefix_mono(s: Seq<Nat>, n: Nat, m: Nat, le: @(n <= m))
    -> @(prefix_sum(s, n) <= prefix_sum(s, m))
{
    if n === m { _ } else { let rest = prefix_mono(s, n + 1, m, _); let one = prefix_step(s, n); _ }
}

fn sum<M: Mode>(xs: &[u32]) -> (t: u32)
    needs(tok: &M::Token, bound: M::Bound(total(xs) < pow2(32)))
    gives(@(t === total(xs)))
{
    let mut t = 0u32;
    let mut i = 0usize;
    let mut le: @(i <= xs.len()) = _;
    let mut acc: @(t === prefix_sum(xs, i)) = _;                  // prefix_sum(xs, 0) is 0

    while i < xs.len() {
        let step = prefix_step(xs, i);                            // the sum through i
        let mono = prefix_mono(xs, i + 1, xs.len(), _);           // is at most the total
        let fits: @(total(xs) < pow2(32) ==> t + xs[i] < pow2(32)) = _;   // linear, from acc, step, mono

        // Bound(total in range) to Bound(this sum in range): written, never found.
        t = t.add<M>(xs[i]) # {bound: M::weaken(total(xs) < pow2(32), t + xs[i] < pow2(32), bound, fits)};

        // i + 1 is in range because i < xs.len(): proved as a hole, then intro.
        // In full: i = i.add<M>(1) # {bound: M::intro(i + 1 < pow2(64), _)};
        i += 1;

        le = _;
        acc = _;                                                  // linear, from the old acc and step
    }
    t                                                             // i === xs.len(), so t === total(xs)
}
```

`tok` is found by type at each call, as any borrowed permission is.

**Callers.**

```proverb
fn report(xs: &[u32]) -> u32 needs(&Abort) { sum(xs) }           // step 4: sum<Checked>; nothing to prove

fn exact(xs: &[u32]) -> u32
    needs(@(total(xs) < pow2(32)))
{ sum(xs) }                                                      // step 5: sum<Proved>; the bound is owed
```

**What is compiled.** Shown as C for illustration.

```c
/* Release, sum<Checked>. */
uint32_t sum_Checked(const uint32_t *xs, size_t n) {
    uint32_t t = 0; size_t i = 0;
    while (i < n) {
        if (__builtin_add_overflow(t, xs[i], &t)) abort_process();
        i += 1;                      /* ops.checked.elide: linear proves i + 1 fits */
    }
    return t;
}

/* Release, sum<Proved>. No test; the loop is free to vectorize. */
uint32_t sum_Proved(const uint32_t *xs, size_t n) {
    uint32_t t = 0;
    for (size_t i = 0; i < n; i += 1) t += xs[i];
    return t;
}

/* Development, both modes: one copy. Token and Bound are erased; fail is what is left. */
struct Mode_dict { void (*fail)(void); };

uint32_t sum(const struct Mode_dict *m, const uint32_t *xs, size_t n) {
    uint32_t t = 0; size_t i = 0;
    while (i < n) {
        uint32_t r; if (__builtin_add_overflow(t, xs[i], &r)) m->fail(); t = r;
        size_t j;   if (__builtin_add_overflow(i, 1, &j))     m->fail(); i = j;
    }
    return t;
}
/* Checked: fail aborts. Proved: fail is a trap that a checked program does not reach. */
```

| | Copies of `sum` | Per call | Per addition |
|---|---|---|---|
| Release | One for each mode used: at most two | Nothing | `Checked`: a test. `Proved`: nothing |
| Development | One | A pointer argument | A test in both modes, with the integer method expanded in place |

## Worked example: a routine that can fail to allocate

Method names on the runtime are illustrative.

```proverb
enum LoadError { Io(IoError), NoMemory }

// Reads `file` to its end, telling `progress` how many bytes have arrived.
fn slurp<I: Fs>(io: &mut I, file: &File, progress: |usize|) -> Result<Vec<u8>, LoadError>
    needs(&Heap)
{
    let mut out: Vec<u8> = Vec::new();                           // owns no block yet
    let mut chunk = [0u8; 4096];
    loop {
        let n = io.read(file, &mut chunk).map_err(|e| LoadError::Io(e))?;        // (1)
        if n == 0 { break }
        out.try_extend(&chunk[0..n]).map_err(|_| LoadError::NoMemory)?;          // (2)
        progress(out.len());                                                     // (3)
    }
    Ok(out)
}

fn main() -> u32 needs(abort: Abort, heap: Heap, host: Host) {
    let mut io = Blocking::new();                                // takes `host`; the runtime owns it now
    let file = ..;
    let mut seen = 0usize;
    let r = slurp(&mut io, &file, |n| {
        assert(n >= seen);                                       // borrows `abort` from main
        seen = n;
    });
    ..
}
```

**Where each authority comes from.**

| Point | What happens | Authorized by |
|---|---|---|
| (1) `io.read` | A system call | `Host`, held by the runtime behind `io`. It reaches `slurp` through a parameter, not through `needs` |
| (2) `try_extend` | A block from the system allocator | `&Heap` in `needs`, found by type |
| (2) on failure | An error value. Nothing aborts | Nothing: `slurp` has no `Abort` to use |
| `chunk[0..n]`, and arithmetic in `slurp` | Proved: `read` gives `n <= chunk.len()`, and the default mode is `Proved` (step 5) | Nothing |
| (3) `progress` | Whatever the closure does. Here it may abort | `abort`, borrowed where the closure was written. Its default mode is `Checked`, from `main` |
| `Blocking::new()` | `Host` moves into the runtime | `host`, by value |

So `Abort` is in the reach of this call of `slurp`, through the closure,
though `slurp` requests nothing of the kind and cannot abort by itself.

**Cleanup on each way out.**

| Exit | What is live | What runs |
|---|---|---|
| `?` at (1) or (2) | `out`, `chunk` | `out` is dropped: `Vec::drop` frees its block if it has one. The block token is the authority, so no root is needed and `Drop` needs no `Needs` |
| `Ok(out)` | `chunk` | Nothing; `out` moves to the caller |
| A failure inside `progress` | Everything | Nothing: an abort unwinds nothing |

`?` is accepted because `Vec<u8>` is `Discard` (`ops.try.linear`). With
only allocator-taking containers `out` would be `!Discard`, both uses of
`?` would be rejected, and each way out would call `out.deinit` with the
allocator.

## Worked example: formatting

```proverb
impl Display for Celsius {
    fn fmt(&self, how: Spec, emit: |&str|) {
        Display::fmt(&self.degrees, how, emit);      // digits: arithmetic at Proved, since fmt lists no Abort
        emit(" C");
    }
}

out.print(&mut io, f"{t}\n")                         // the sink captures `io`, a buffer and an error slot
```

`fmt` has no `needs` block and no runtime parameter, and a call of it ends
in a system call: `emit` is the sink that `print` built, and the sink
holds the runtime. The formatting interfaces having no `Needs` means an
implementation cannot ask its caller for a root. It does not mean
formatting has no effects: they are those of `self` and of the sink.

## Options for arithmetic

| Option | For | Against |
|---|---|---|
| A. `+` always needs `&Abort`; untested arithmetic is a named method | No new mechanism | Nearly every function holds `&Abort`, or its arithmetic is unreadable |
| B. Two operations, and the operator picks by the signature | Small. No test without `&Abort` | A library function over numbers is written twice |
| C. A contract with alternatives: `needs(&Abort) or needs(@bound)` | One signature | The body is checked and compiled once per alternative, some proof steps exist in one alternative only, and it is a new general feature |
| D. One erased argument that is either the permission or the proof | One body | Compiled code cannot depend on an erased value, so the test stays even when the proof was passed; and the search for a `needs` entry would have to construct a value |
| E. A mode type parameter (above) | One body, checked once. No test at a concrete `Proved`, or in a release build | Authors of mode-generic code meet `Bound` and `weaken`. One rule for the default. A development build keeps a dead test in a mode-generic body |

E is recommended. It is D with the choice moved from an erased value to a
type, which is what lets a build specialize on it.

## Options for allocation

| Option | For | Against |
|---|---|---|
| A. One container family: every container takes its allocator at each call, and `System` holds `Heap` | One `Vec`. Which allocator is used is written at every call | No container implements `Drop`, so each is released by hand on every path, and `?` is refused while one is live. `Clone`, collecting and formatting to a string need an allocator parameter |
| B. Keep the everyday containers; allocation from the system needs `&Heap` (above) | `Drop` stays. Everyday code changes by a line in the signature. Interfaces change only by an erased `Needs` | Two container families remain (`mem.containers.sys`). `Allocator` gains `Needs` |

B is recommended as the smaller step. Both make allocation visible in
every signature. A's cost is cleanup, and is better weighed with the
question of cleanup than imposed here.

## Costs

- **Signatures change in chains.** Adding an abort deep in a call tree
  changes every signature up to the entry. That is the point, and it is
  also the size of the difference a reviewer reads.
- **An interface without a `Needs` limits requests, not effects.** An
  implementation of `Drop`, of a comparison interface, of `Hash` or of a
  formatting interface cannot ask its caller for a root. It can still use
  one that its receiver holds or that a closure it is passed carries.
  `Clone` for a container allocates and may abort, so `Clone` needs an
  associated `Needs`.
- **Reach is not in the signature.** It takes the declarations of the
  parameter types, or a tool.
- **Compile time.** The default mode is read from a signature. Arithmetic
  at a concrete mode is a primitive. A release build compiles a
  mode-generic function once per mode it is used at; a development build
  passes it one pointer and keeps its tests.
- **More is trusted:** the grant at an entry, and for an exported function
  the authority of its foreign caller.

## What it needs

| Piece | Kind | State |
|---|---|---|
| Four built-in root permission types | Language and core | Proposed here. `Token` is the one primitive permission type today |
| The grant: root permissions admitted in the `needs` block of an executable's entry and of a defined `extern fn` | Language and core | Proposed here. Both admit no `needs` today |
| `abort` takes `&Abort`, in the core and in the library; `assert` needs `&Abort` | Core and library | Proposed here. The core's `abort` is accepted anywhere today |
| The checked core primitives take `&Abort` as an operand | Core | Proposed here |
| `Mode`, `Checked`, `Proved`, declared by the specification; integer operations with a mode parameter; `T::narrow` | Language and library | Proposed here |
| The default for an unwritten mode | Type checking | Proposed here. The first type argument chosen from the enclosing signature |
| For a goal `M::Bound(p)` with `M` abstract: a fact of that type in scope, or else `p` as a hole and `intro` | Elaboration | Proposed here |
| An associated type that is a proof type and takes a `Prop` | Generics | Not in the specification. Associated permission types and opaque logical parameters are (`gen.interface.perm`, `gen.assoc`) |
| `Allocator::Needs`; `&Heap` on the import of the system allocator | Library | Proposed here |
| `&Host` on imports of system calls; runtimes own `Host` | Library | Proposed here |
| `acquire` needs `&Globals` | Language | Proposed here |

## Rules this would change

Nothing is changed by this record while it is proposed.

| Rule | Change |
|---|---|
| `overview.rule.signatures` | Becomes true, with `debug` named as the exception |
| `overview.aborts` | The four ways to stop remain; each needs `&Abort` |
| `perm.token`, `perm.define` | `Token` and the four roots are the primitive permission types; every other permission is defined from `Token` |
| `mod.std.builtin` | Declares the roots, `Mode`, `Checked` and `Proved` |
| `ops.split` | The checked column is tested at `Checked` and proved at `Proved` |
| `ops.abort`, `ops.assert` | Need `&Abort` |
| `ops.checked.elide` | Unchanged: a test at `Checked` that is proved unnecessary may still be omitted |
| `ops.int.convert` | A narrowing `as` is `T::narrow` at the default mode |
| `compile.overflow` | The promise in the table under Compilation |
| `core.check.prim`, and the core's `abort` | A permission operand |
| `core.check.foreign`, the entry obligations of [the launcher](executable-entry.md) and the input obligations of [foreign entries](conservative-extern.md) | Root permissions by value are admitted in `needs`, and nothing else is |
| `mem.containers.sys`, `mem.alloc.failure` | The everyday containers need `&Heap` to allocate and `&Abort` to abort on failure |
| `static.mut.acquire` | Needs `&Globals` |
| `trust.import.all-trusted` | The frame gains the clause on roots |
| `trust.base` | Gains the grant |

## Examples to write when this is accepted

| Example | Outcome |
|---|---|
| A core function with an empty `needs` block whose body is `abort` | Rejected by the core checker |
| A core function that passes a borrowed `Abort` to `abort` | Accepted |
| A struct literal or a token rule used to make an `Abort` | Rejected |
| `main` with `needs(Abort)`, called from another function that holds no `Abort` | Rejected: an ordinary call discharges `needs` |
| An executable whose `main` lists a proof, or a permission that is not a root | Rejected as an entry |
| `a + b` in a function with no `Abort` and no fact that bounds the sum | Rejected: the bound is owed |
| The same with `needs(&Abort)` | Accepted, and tested |
| A call that leaves the mode out in a function with two mode parameters | Rejected |
| `sum`, as above, with both callers | Accepted |
| `acquire` in a function that holds no `Globals` | Rejected |
| A helper that writes a `static mut` through a permission it was lent, with no `Globals` | Accepted |
| An `extern fn` that lists a root, used where a function pointer is expected | Rejected by `fn.pointer.from` |
| `slurp`, as above | Accepted |

## Trust

Additions to [the trust model](TRUST.md), to be made when this is
accepted.

| Kind | What is asserted |
|---|---|
| Trusted rule | The grant: when an entry is entered from outside, one permission of each root type its `needs` block lists comes into being; a root permission comes into being nowhere else; and the core checker recognizes the four types and the two kinds of entry as built in |
| Assumption | Whoever calls an exported function from outside has the authority its `needs` block lists |
| Assumption, widened | A trusted import performs no operation of a root that its contract does not list. This is part of the existing assumption about C contracts |

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| K1 | Authority starts at an entry: an executable's `main` and each defined `extern fn` may list root permissions, which are granted at the boundary; an ordinary call discharges them as usual | Yes |
| K2 | `abort` needs `&Abort`, in the core as well as in the library, and `assert` with it | Yes |
| K3 | How arithmetic works without `&Abort` | Option E, the mode parameter |
| K4 | The default for an unwritten mode | The five steps, with `Checked` and `Proved` designated by the specification and the only implementations of `Mode` |
| K5 | Which operations take a mode | The checked column of `ops.split`: arithmetic, compound assignment, narrowing `as`, and signed `MIN / -1`. A zero divisor and the rest of the proved column stay proved in every mode |
| K6 | Allocation | Option B as the step now: `&Heap`, the everyday containers kept, `Allocator` gains `Needs`. One family or two is decided with cleanup |
| K7 | The operating system | A `Host` permission owned by a runtime value; subsystems are interfaces, and `Io` builds on all of them. A bound restricts callers, not implementations |
| K8 | Storing a capability in a field | Allowed, as `perm.fields` says. Guarantees are stated over reach. No class of types barred from holding a root |
| K9 | `acquire` of a `static mut` needs `&Globals` | Yes, as a gate on acquisition |
| K10 | A trusted import lists the authority for each operation in the table of roots | Yes. Which packages may import at all goes to the package design |
| K11 | `debug` stays ambient | Yes, as a named diagnostic exception |
| K12 | Which standard interfaces have a `Needs` | `Iterator`, `Allocator` and `Clone` |
| K13 | Names: `Abort`, `Heap`, `Host`, `Globals`; `Mode`, `Checked`, `Proved`, `Bound`, `intro`, `weaken`, `fail`, `narrow` | Keep `Abort`; the rest are placeholders |
| K14 | Tests in a mode-generic body in a development build | Kept: one copy with a dictionary, and a test that cannot fire at `Proved`. The alternative is to specialize on the mode in development builds as well |
| K15 | How roots are defined | A closed set of four built-in permission types. The alternative is a declaration form by which the standard library adds a root |
| K16 | An `extern fn` that lists a root, as a callback | Not admitted. No exception to `fn.pointer.from` |

## Not done

- No example here has been checked. The bodies of the two lemmas and the
  holes in `sum` are what the procedures are expected to find, not what
  they have been seen to find.
- The written form of an associated type with a logical argument that is a
  proposition. `Bound(p)` is used here; `gen.assoc` has `Inside<k>`.
- Whether a root permission may be stored in a `static mut`. It may as
  proposed, which is why the statement about abort speaks of earlier
  entries.
- A second thread needs `&Abort` as well. Whether root permissions can be
  shared or split waits on threads.
- Stack exhaustion and non-termination are outside every capability here.
- Whether a function without `Abort` may be given a larger share of the
  proof search's time, since each of its arithmetic operations is now an
  obligation.
- A tool that prints a function's reach.
- A callback that needs authority.
- Tests as entries: a test that lists no `Host` makes no system call, up
  to `debug`, once there is a test runner to grant what a test lists.

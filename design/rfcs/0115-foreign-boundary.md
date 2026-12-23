# RFC 0115: One boundary for every other language

- **Status:** proposed
- **Issue:** issues/foreign-boundary.md
- **Supersedes:** none

## Summary

This RFC says what may pass between Proverb and code in another language, in
both directions, and what is trusted when it does. It extends chapter 11 from
plain numbers to five kinds of things: plain values, borrowed memory, owned
objects, results that may fail, and callbacks. It also lets foreign code lend
a Proverb function the rights it needs, such as the right to stop the program.

The rules are stated for C. Support for C++, Rust and Lean is meant to be
built on them, each by its own RFC, as a *provider*: a part of the compiler
that turns a declaration for its language into a C declaration under these
rules and writes the code that joins the two. A provider adds no rule about
what may cross, and nothing that is trusted without being listed.

It changes one owner decision. [Conservative foreign entries](../conservative-extern.md)
(2026-11-30) lets a defined `extern fn` take only plain values, because
foreign code cannot be checked. Here it may also take borrowed memory, owned
objects and rights. The promises its callers make are fixed by its signature
and listed as trusted. The rest of that decision stands: no proof is asked of a
foreign caller, and no check is inserted.

It also changes how foreign code is named. `use` is for Proverb modules only,
and declarations of foreign code are written `import c "header.h" { .. }`, with
the language always given.

Nothing in this RFC has been built. The owner made its choices, I1 to I9 in the
issue, on 2026-12-23. I2 keeps what was decided on 2026-11-30.

## Motivation

A trial moved parts of ten LevelDB files to Proverb (`spikes/leveldb-migration`,
pull request 527). C++ calls 25 Proverb functions there, and 21 of them take
a slice:

```proverb
pub extern fn hash_bytes(data: &[u8], seed: u32) -> u32 { .. }
pub extern fn bloom_add(filter: &mut [u8], probes: u32, key: &[u8]) { .. }
```

`trust.abi.values` rejects all 21, so the trial needed a patched compiler. A
second trial gave one Proverb program a growable list held by C, by C++, by
Rust and by Lean in turn. The program did not change, and it met three more
limits:

- Holding one foreign object took a pointer, a permission type, a wrapper
  struct and a method for each function: 34 lines beside the declarations
  themselves.
- A function that may fail needed a struct made for the purpose.
- An exported function cannot call `abort`, so code moved from C++ with its
  checks written as `assert` cannot be exported at all.

Each language would meet the same limits and could answer them differently.
This RFC answers them once.

## Design

### Two programs

C calls Proverb:

```proverb
#[repr(u8)]
#[derive(Copy)]
pub extern enum BlockError { TooShort, BadChecksum }

pub extern fn block_read(file: &[u8], at: usize, out: &mut [u8])
    -> Result<usize, BlockError>
{ .. }

pub struct Parser { .. }                               // no layout is promised
pub extern fn parser_new() -> Box<Parser> needs(&Heap, &Abort) { .. }
pub extern fn parser_feed(p: &mut Parser, text: &[u8]) needs(&Abort) { .. }
pub extern fn parser_free(p: Box<Parser>) { p.into_inner(); }
```

```c
typedef uint8_t BlockError;
enum { BlockError_TooShort = 0, BlockError_BadChecksum = 1 };

typedef struct {
    uint8_t tag;                                       /* 0: ok, 1: err */
    union { size_t ok; BlockError err; };
} Result_usize_BlockError;
Result_usize_BlockError block_read(const uint8_t *file, size_t file_len, size_t at,
                                   uint8_t *out, size_t out_len);

typedef struct Parser Parser;
Parser *parser_new(void);
void parser_feed(Parser *p, const uint8_t *text, size_t text_len);
void parser_free(Parser *p);
```

Proverb calls C:

```proverb
import c "list.h" {
    pub struct list { pub len: Nat }    // C's to look inside; contracts speak of `len`

    trusted "an empty list"
    fn list_new() -> (v: Own<list>) gives(@(v.value().len === 0));
    trusted "adds x at the end"
    fn list_push(v: &mut list, x: i32) gives(@(final!(v).len === v.len + 1));
    trusted "the number of items"
    fn list_len(v: &list) -> (n: usize) gives(@(n === v.len));
    trusted "one item"
    fn list_at(v: &list, i: usize) -> (e: &i32) needs(@(i < v.len));
    trusted "ends the list"
    fn list_free(v: Own<list>);
}

fn fill(v: &mut list) -> i32 {
    list_push(&mut v, 40);
    let first = &list_at(&v, 0);        // proved: the list is not empty
    // list_push(&mut v, 2);            // error: `v` is lent to `first`
    first
}

fn main() -> u32 {
    let mut v = list_new();
    let x = fill(&mut v.get_mut());
    list_free(v);                       // leaving this out is an error
    if x == 40 { 0 } else { 1 }
}
```

### Naming foreign code (`mod.import`)

`use` names Proverb modules and nothing else. Foreign code is declared in an
`import` block, which always says which language it is:

```proverb
import c "stdlib.h" {
    trusted "the absolute value; C leaves the least i32 undefined"
    fn abs(x: i32) -> (r: i32) needs(@(x > -2147483648));
}
```

The word after `import` is the provider's name. This RFC defines `c`, the
provider that is always there. What follows it is up to the provider: for C a
header in quotes, and for Rust it could be a crate. C is not the default, so
`import "stdlib.h" { .. }` is an error that suggests `import c`. A language
that this compiler does not know is an error that lists those it does. The
names of languages are ordinary identifiers everywhere else.

A block is an item, takes no visibility, and holds what a `use "header.h"`
block holds today. `use "header.h" { .. }` becomes an error with a fix-it, as
does `import std::vec;`, which stays one. `export` stays reserved.

`extern fn` names no language. It says that a function can be called from
outside with C's calling convention, which every provider builds on.

### Plain values (`foreign.value`)

These cross by value, as a parameter or a result, in either direction:

| Proverb | C |
|---|---|
| integers up to 64 bits, `usize`, `isize`, `f32`, `f64`, `bool` | the type of that width; `size_t`, `ptrdiff_t`; `bool` |
| `char` | `uint32_t` |
| `Ptr<T>`, `Option<Ptr<T>>` | `T *`, never null and perhaps null |
| `extern fn(..) -> R`, `Option<extern fn(..) -> R>` | a function pointer, likewise |
| an `extern struct` | the C struct with its fields |
| an `extern enum` | its integer type if no variant has a payload, and otherwise a struct of the tag and a union |

An `extern struct` keeps its present rules: it is `Copy` and `Discard`, and
its fields are plain values. An imported struct may also hold arrays, because its
layout is compared with the header's. An `extern enum` names its tag type with `repr`,
which fixes its layout as RFC 0111 (`layout.repr`, draft) says. Its payloads
are plain values. An `extern union` stays an error. So do 128-bit integers and
the 16-bit float, which C compilers do not all have or pass alike.

A trusted declaration may give a right along with a value, as RFC 0090's do for
fresh memory: `Option<(p: Ptr<u8>, block: Fresh<..>)>`. A part of a result that
has no bytes has no C counterpart, and a tuple with exactly one part that has
bytes crosses as that part, so here C returns one pointer that may be null. The
same tuple is an error in the result of a defined `extern fn`, because foreign
code cannot hold a right.

A `Ptr` carries no right to what it points to (`types.ptr`), so taking one
from foreign code asks for nothing but that it is not null.

A parameter of a crossing function has bytes. One whose type is `Phantom`,
such as `&Abort`, would vanish from the C prototype and leave nobody saying
who gave it; rights go in `needs`.

### Borrowed memory (`foreign.borrow`)

A parameter may be a borrow. The loan lasts for the call, or for as long as a
result borrowed from it is in use.

| Proverb | C |
|---|---|
| `&T`, `&mut T` | `const T *`, `T *` |
| `&[T]`, `&mut [T]` | two parameters in this order: the pointer, then the number of elements as a `size_t` |
| `&str` | as `&[u8]`, with `char` for `uint8_t` |

A crossing borrow is always an address, also where Proverb would pass a small
value by copy. Behind a slice, `T` is a plain value, because C steps from one
element to the next. Behind `&` and `&mut` it is a plain value or an object
([below](#objects-foreignobject)).

A result that is a borrow comes from a borrowed parameter, as for any accessor
(`fn.accessor`). One reference is a pointer. A slice is a struct of the
pointer and the length.

**Empty slices.** Foreign code may pass any pointer with length 0, null
included, and the slice is empty. Proverb passes a pointer that is not null
and that C must not read through.

**Matching a header.** An imported function's prototype is compared as
`trust.import.check` says, with two allowances. The header may leave out `const`
for what is lent with `&`, as many C libraries do; the declaration then
promises that C does not write. A borrow of one value matches a pointer to
`void`, and so does a slice of `u8`, which also matches one to any character
type. A slice of wider items does not: such functions count in bytes.

A C function that takes its arguments in another order, or its length as an
`int`, is declared through a one-line `static inline` function in a header of
the package's own, or with `Ptr` and permissions as today.

### Objects (`foreign.object`)

A type that only one side can look inside crosses behind a pointer. This holds
in both directions:

**A foreign object.** `struct sqlite3;` in an import block is a type with no
known size. It may now have logical fields, which say what contracts may speak
of. They are plain data: no function, proof or permission. They have no C counterpart, and the
header check ignores them:

```proverb
pub struct list { pub len: Nat }
```

Such a type is unsized, as `[T]` is. It exists behind a pointer or a borrow, no
expression builds one, and none is copied or moved. It is given for a type
parameter only in `Ptr`, `Own` and `Snap`, so `std::mem::swap` cannot exchange two. It
implements no trait, and code outside `std::ffi` is not generic over `Own<T>`, since
a method could then do the same. Nor
may Proverb code assign one of its logical fields or borrow it with `&mut`: swapping
the `len` of two lists would change what is proved about them and nothing in C. So
the fields change only where a trusted declaration says they do. After a call that takes `&mut list` and gives nothing about it, they may be
anything.

The declared fields are not all there is to the object. If two lists with the
same `len` were one value to a proof, then two declarations that say different
things about them would prove anything. So nothing makes two foreign objects
equal but a contract that says so, and no pattern takes one apart.

**Objects that refer to each other.** `sqlite3_prepare` returns a statement that
keeps a pointer to its database, and `sqlite3_step` changes the database although
only the statement is passed. One permission stands for the two and all that is
connected with them, as `trust.import.state` already does for state in globals:

```proverb
#[derive(Phantom, !Discard)]
pub struct Connected<id: Nat> { _seal: () }

fn db_open() -> (id: Nat, d: Own<db>, right: Connected<id>, is: @(d.value().id === id));
fn db_prepare<id: Nat>(d: &mut db) -> (s: Own<stmt>)
    needs(&mut Connected<id>, @(d.id === id)) gives(@(s.value().of === id), ..);
fn stmt_step<id: Nat>(s: &mut stmt) -> bool
    needs(&mut Connected<id>, @(s.of === id)) gives(@(final!(s).of === s.of));
fn stmt_end<id: Nat>(s: Own<stmt>) needs(&mut Connected<id>, @(s.value().of === id));
fn db_close<id: Nat>(d: Own<db>) needs(right: Connected<id>, @(d.value().id === id));
```

`db_close` takes the permission, so a program that closes the database while a
statement is left cannot end that statement, and does not compile. A text borrowed
from the database borrows the permission too, so it cannot be in use across
`stmt_step`.

Changing an object can also spoil a pointer to it: a vector that grows moves its
items away from under a cursor. A function that does this takes the permission by
value and returns it with another index, `Live<id, now>` for `Live<id, at>`, and the
cursor asks for the index it was made under. So a cursor made before the change is
refused after it.

The rule is `foreign.frame.kept`. It costs the author one permission for each such
library, and callers a proof that `_` finds. It has one limit. A callback cannot have
the permission, because the type of a callback lists roots only. An event loop whose
callbacks stop their own timers is therefore not declared this way yet. Letting a
callback borrow a permission that the import borrows would lift that, and is left for
a later RFC.

**A Proverb object.** Any struct or enum may stand behind `&`, `&mut` or `Box` in
the signature of an `extern fn`. One that is exported by name needs a C name for the
type, so there the type has no parameters. If it is a plain value, C
sees its layout. Otherwise C sees `struct Parser;`, declared and never defined, so
C can hold the pointer and pass it back and nothing else.
The type needs no `extern` for this, because no layout is promised. An imported
function may take one the same way, and can only pass it on to Proverb.

### Owned objects (`foreign.own`)

`Box<T>` and `Own<T>` cross as one pointer that is never null. `Option` of
either is the same pointer, null for `None`.

`Own<T>`, in `std::ffi`, is the right to one object that foreign code made, of a
struct type that an import declares. A number or a text has no such type: which
function frees a `char *` depends on the library that made it, so each library's text
gets a struct of its own. `Own` is linear, so a program that forgets to end the object does not compile, and
neither does one that uses it afterwards. As with `Box`, `get` and `get_mut`
lend the object, and `value` is what it holds, for proofs. Only foreign code makes
an `Own`, and only foreign code consumes it: what ends the object is a foreign
function, named in the program.

`Box<T>` in an `extern fn` gives foreign code a Proverb value to keep. The
package exports the function that takes it back, such as `parser_free` above.
No such function is generated.

Some languages may move an object when it changes. Lean's arrays do. Such a
function takes the `Own` and returns one:

```proverb
fn array_push(v: Own<array>, x: u32) -> (r: Own<array>) gives(@(r.value().len === v.value().len + 1));
```

### Results that may fail (`foreign.result`)

The result of a function that crosses may be `Option<T>` or `Result<T, E>`,
where `T` and `E` are things that may be results, or `()`. C sees a struct of a
tag and a union, as for an `extern enum` with the tag type `u8`, or a nullable
pointer where that is what `Option<T>` is. The tag is the variant's position
in its declaration. A payload of `()` has no member, and there is no union when
no payload has bytes. The struct is named after the type (`foreign.names`), so two
functions with the same result share one. A C function that Proverb imports is compared by the
struct's size, alignment and offsets, as an imported struct is.

The value is converted at the call. So nothing is promised about how an
`Option` lies in memory, and one may not stand in an `extern struct` or behind
a borrow.

### Callbacks (`foreign.callback`)

A callback is an `extern fn` whose address is passed to foreign code. C
libraries pair it with a context pointer that they hand back at each call:

```proverb
import c "sort.h" {
    trusted "calls less with ctx and two items, only during the call"
    fn sort_by<C>(items: &mut [u32], ctx: &mut C,
                  less: extern fn(&mut C, &u32, &u32) -> bool);
}

extern fn by_rank(ranks: &mut Ranks, a: &u32, b: &u32) -> bool { .. }

fn order(items: &mut [u32], ranks: &mut Ranks) { sort_by(&mut items, &mut ranks, by_rank) }
```

- **Context.** An imported function may have type parameters without bounds that
  it uses only behind `&`, `&mut` or `Box`. C sees `void *`, and can only pass it on. The
  types tie the context to the callback, which C's cannot.
- **One C type for each pointer type.** A call through a pointer of another
  function type is undefined in C. So in an `extern fn` pointer every borrow of one
  thing is a `void *`, whatever it points to, and a function that forwards a callback
  of a generic type has the C type right. Many headers are more precise, as
  `sort.h` here, whose `less` takes two `const uint32_t *`. Then the argument is the
  name of a function, or `None` where one may be left out, and the compiler gives C one with the header's type. A callback
  held in a variable is an error there, because its C type is already fixed.
- **Generic callbacks.** An `extern fn` that is not exported by name may have
  type parameters, fixed where its address is taken. A library can then pass a
  closure as its own context. Each use is compiled for its type, in
  development builds too, since C can pass no type at run time.
- **Rights.** A callback may need rights (`foreign.roots`), and its pointer
  type says so: `extern fn(&mut C) needs(&Abort)`.
- **Contexts that foreign code keeps** are owned: `ctx: Box<C>`, with
  callbacks that take `&mut C` and a last one that takes the `Box<C>` back.

What the foreign function does with a callback is part of its trusted
declaration, since only its author knows. The frame below says what it may
always do.

### Rights that a foreign caller lends (`foreign.roots`)

A defined `extern fn` may borrow root permissions with `&` in its `needs`
block, and nothing else:

```proverb
pub extern fn table_check(t: &[u8]) needs(&Abort) { assert(t.len() >= 48); .. }
```

When foreign code calls it, those borrows exist for the length of the call.
No root comes into being: a shared borrow only says that the program allows
the thing, and here the foreign program does. A call from Proverb finds the
borrow in scope, as any call does.

A program whose `main` is Proverb keeps what `main`'s signature says. If
`main` does not take `Abort`, no import it calls may borrow `&Abort`, and
`trust.import.roots` says that such an import does not stop the program. This
RFC adds that calling a Proverb function counts as doing what that function
needs. So an import that calls `table_check` must itself borrow `&Abort`. Where the
type of a callback parameter lists a root, the compiler sees this and demands it.

A root by value or by `&mut` stays an error, since nothing stops foreign code
from calling twice.

### What a foreign caller promises (`foreign.caller`)

A caller that is not Proverb cannot be checked. When it calls an `extern fn`,
by name or through a pointer, it promises:

1. **Values.** Each argument is a value of its type: a pointer that is not
   null where the type is not an `Option`, a `bool` that is 0 or 1, a tag that
   names a variant, a `char` that is one, text that is UTF-8, a function pointer
   that is one of a function with its type, which keeps the frame below.
2. **Borrowed memory.** It is live, aligned and holds an initialised value of its
   type. While the loan lasts nobody writes to what was lent with `&`, and nobody
   else reads or writes what was lent with `&mut`. Two arguments of which one
   is `&mut` do not overlap. What comes back as a borrow is used only while the
   loan is kept, and holds a value of its type when the caller has written to it.
3. **Objects.** A pointer to an object is one that was given out for that type, and
   the object is still live. A `Box` was given out as one and has not been given back
   since. An `Own` has no other owner. Neither overlaps another argument or is used
   afterwards.
4. **Rights.** The program may do what the borrowed roots allow.
5. **Order.** Promises 2 and 3 cover other threads too. Two calls that take an
   object or a context, or that borrow `&Globals`, do not run at the same time on
   two threads. No signal handler calls a function that takes one of these or
   borrows any root: it might interrupt the allocator.

These are the only promises. They follow from the signature, so the source
needs no further mark, and the generated header states them above each
function. A signature of integers, floats, `bool`, which a C compiler makes 0 or
1 itself, `extern struct`s of these and `Option<Ptr<T>>` asks for nothing.

Promise 2 asks that a buffer for output be filled before the call, with zeros for
example. A form for memory that is only written has to wait for one in Proverb.

A condition such as "`i` is less than the length" is not among them. A `needs`
proof on a defined `extern fn` stays an error. The function tests it, or
returns an error:

```proverb
pub extern fn restart_at(s: &[u8], i: usize) -> Option<u32> {
    if i >= s.len() { return None; }
    Some(restart(s, i))                 // `restart` needs the proof
}
```

Promise 5 is what makes the machine model's single thread enough. A function
that takes numbers and slices, as every export of the LevelDB port does, may run
on many threads at once: no two of them touch the same memory while it is
written. A function that takes an object may not, not even with two objects,
because two Proverb values can share a counter behind them and no type says yet
that they do not. The design in `issues/threads.md` is to say so, and will
weaken this promise.

### What a trusted declaration promises (`foreign.frame`)

`trust.import.all-trusted` says that an imported function touches only memory
that its `needs` block takes. That sentence becomes a list, for the forms this
RFC adds. An imported function:

- writes to what it is lent only where it is lent with `&mut`, and looks inside
  neither a Proverb object nor a context, whose layout it does not know;
- touches nothing else for which Proverb holds a right, except what a permission in
  its `needs` block stands for and by calling Proverb functions. It calls those as
  `foreign.caller` says. Its library's own state,
  `errno` and the C heap are not such things;
- leaves a value of the type in all it was lent with `&mut`, and returns a value
  of its result type. An `Own` that it returns has no other owner;
- keeps no pointer to what it was lent after it returns, except through its result
  or another object, tied by a permission as above. What a borrowed result covers
  stays live and unchanged while it is in use;
- calls Proverb functions only on the thread that called it;
- returns, or ends the program and borrows `&Abort`. It does not unwind into
  Proverb code, and no `longjmp` skips a Proverb function. Nor does Proverb
  unwind into foreign code.

What the function leaves running when it returns, such as a thread or a signal
handler, is bound by the same list.

The second point matters most for a library that stores callbacks and keeps its
state in C globals:

```proverb
trusted "runs every handler that is due"
fn run_due() needs(&Abort);
```

A handler that calls `run_due` can be started again while it runs, and then two
calls hold one `&mut` context. The declaration is false, although no line of C
looks wrong. Making the state an object rules this out: `run_due(l: &mut
event_loop)` lends the loop for the whole step, so no handler can have it to
call `run_due` again. Where the C API has only globals, a permission stands for
them (`trust.import.state`).

### The trust list (`foreign.report`)

A build's trust report has one entry for every promise of foreign code that
the program relies on:

| From | Entries |
|---|---|
| a trusted declaration | its reason; its frame; each `gives` clause; its prototype and types |
| a defined `extern fn` that is exported or whose address is taken | the promises of `foreign.caller` that its signature asks for |

Each entry names the declaration, its place in the source, and who stands
behind it:

| Evidence | Meaning | In C |
|---|---|---|
| `compiler` | the other language's compiler refuses code that breaks it | prototypes, struct layouts, constants |
| `proved` | a named proof checker accepted it as a theorem | none |
| `tested` | a named test compared it with running code | none yet |
| `assumed` | nobody checked | everything else |

Evidence changes the report and nothing else. A proof may use a clause
whatever stands behind it, and a build accepts the same programs. So a
provider that overstates its evidence misleads a reader but cannot make the
compiler accept more. A tool can read the report and hold a package to a
minimum. The compiler has no setting for that.

### Naming a library (`pkg.native.link`)

An import block names a header and not the library behind it. A package names
the library in its manifest:

```toml
[native.sqlite3]
link = "sqlite3"                    # as in -lsqlite3
kind = "static"                     # or "dynamic", the default
search = ["vendor/sqlite/lib"]      # inside the package
headers = ["vendor/sqlite/include"]
```

`sqlite3` in the table's name is the link identity of `pkg.native.providers`.
Two packages may both name the system's library, and two that bring different
ones are reported before linking. Building
foreign sources is a build task (`pkg.build-task`) and stays deferred.

### Names in C (`foreign.names`)

The header needs names for things that have none in C: `Option_u8`,
`Result_unit_Fault`, `Slice_u8`, the constant `Fault_Short`, the length `data_len`.
They are fixed by the rule, because C code is written against them. A result made of
built-in types alone is defined under a guard, so the headers of two packages can be
included together. Two types with one C name in a header are an error.

### What a provider does

This section describes and does not bind. Each provider has its own RFC.

A provider reads the `import` blocks for its language and produces a C import block that
follows the rules above, together with source files in that language for its
compiler to build. In the other direction it reads the `extern fn`s of a
package and writes an interface in its language over the C header. It answers
five questions:

| Question | C | C++ | Rust | Lean |
|---|---|---|---|---|
| Where do declarations come from? | the header | the header, with contracts by hand | the crate's public API | the compiled module |
| How is an object held? | `Own<T>` | `Own<T>`, or in place where Proverb is emitted as C++ | `Own<T>` over a Rust `Box` | `Own<T>` over a counted reference |
| How does a call fail? | by its return value | an exception becomes `Err`; one that the declaration does not mention ends the program, so it needs `&Abort` | `Result`; a panic is treated as an exception | `Option`, `Except` |
| What starts first? | nothing | nothing | nothing | the runtime, and each foreign thread |
| What can its compiler confirm? | prototypes | types | types, ownership, lifetimes | the contract |

The second trial stands behind the table. Its generated joining code was 14
lines for C++, 13 for Rust and 24 for Lean, for one interface of six
functions.

## Rules

| Rule | Examples |
|---|---|
| `mod.import` | `litmus-packages/foreign-boundary/import-c.accept.json`, `litmus-packages/foreign-boundary/import-with-visibility.reject.json`, `litmus-packages/foreign-boundary/use-a-header.reject.json` |
| `mod.import.language` | `litmus-packages/foreign-boundary/import-c.accept.json`, `litmus-packages/foreign-boundary/language-as-a-name.accept.json`, `litmus-packages/foreign-boundary/import-unknown-language.reject.json`, `litmus-packages/foreign-boundary/import-without-language.reject.json` |
| `foreign.value` | `litmus-packages/foreign-boundary/plain-values.accept.json`, `litmus-packages/foreign-boundary/array-by-value.reject.json`, `litmus-packages/foreign-boundary/wide-integer.reject.json` |
| `foreign.value.struct` | `litmus-packages/foreign-boundary/imported-struct-with-an-array.accept.json`, `litmus-packages/foreign-boundary/extern-struct-with-ordinary-field.reject.json` |
| `foreign.value.enum` | `litmus-packages/foreign-boundary/enum-with-tag.accept.json`, `litmus-packages/foreign-boundary/enum-with-ordinary-payload.reject.json`, `litmus-packages/foreign-boundary/enum-without-tag.reject.json` |
| `foreign.value.phantom` | `litmus-packages/foreign-boundary/roots-lent.accept.json`, `litmus-packages/foreign-boundary/right-as-parameter.reject.json` |
| `foreign.borrow` | `litmus-packages/foreign-boundary/slices.accept.json`, `litmus-packages/foreign-boundary/option-behind-a-borrow.reject.json`, `litmus-packages/foreign-boundary/slice-of-objects.reject.json` |
| `foreign.borrow.empty` | `litmus-packages/foreign-boundary/empty-slice.accept.json` |
| `foreign.borrow.result` | `litmus-packages/foreign-boundary/borrowed-result.accept.json`, `litmus-packages/foreign-boundary/mutable-borrowed-result.accept.json`, `litmus-packages/foreign-boundary/borrowed-result-in-use.reject.json` |
| `foreign.borrow.header` | `litmus-packages/foreign-boundary/header-bytes-as-void.accept.json`, `litmus-packages/foreign-boundary/header-without-const.accept.json`, `litmus-packages/foreign-boundary/header-items-as-void.reject.json`, `litmus-packages/foreign-boundary/header-length-as-int.reject.json`, `litmus-packages/foreign-boundary/header-write-through-const.reject.json` |
| `foreign.object` | `litmus-packages/foreign-boundary/context-with-parameters.accept.json`, `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/proverb-object.accept.json`, `litmus-packages/foreign-boundary/proverb-object-by-value.reject.json`, `litmus-packages/foreign-boundary/proverb-object-with-parameter.reject.json` |
| `foreign.object.foreign` | `litmus-packages/foreign-boundary/foreign-object-behind-borrows.accept.json`, `litmus-packages/foreign-boundary/foreign-object-as-type-argument.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built-in-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built.reject.json`, `litmus-packages/foreign-boundary/foreign-object-by-value.reject.json`, `litmus-packages/foreign-boundary/foreign-objects-exchanged.reject.json`, `litmus-packages/foreign-boundary/own-in-generic-code.reject.json`, `litmus-packages/foreign-boundary/trait-for-a-foreign-object.reject.json` |
| `foreign.object.fields` | `litmus-packages/foreign-boundary/foreign-fields-in-contracts.accept.json`, `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/foreign-field-changed.reject.json`, `litmus-packages/foreign-boundary/foreign-field-holds-a-function.reject.json`, `litmus-packages/foreign-boundary/foreign-field-holds-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-fields-after-a-call.reject.json`, `litmus-packages/foreign-boundary/foreign-fields-mixed.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built-in-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-object-taken-apart.reject.json` |
| `foreign.own` | `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/own-in-a-borrow.accept.json`, `litmus-packages/foreign-boundary/own-built.reject.json`, `litmus-packages/foreign-boundary/own-forgotten.reject.json`, `litmus-packages/foreign-boundary/own-of-a-proverb-object.reject.json`, `litmus-packages/foreign-boundary/own-used-after-its-end.reject.json` |
| `foreign.own.cross` | `litmus-packages/foreign-boundary/box-may-be-null.accept.json`, `litmus-packages/foreign-boundary/kept-context.accept.json`, `litmus-packages/foreign-boundary/proverb-object.accept.json`, `litmus-packages/foreign-boundary/box-after-it-was-given.reject.json` |
| `foreign.result` | `litmus-packages/foreign-boundary/names-in-c.accept.json`, `litmus-packages/foreign-boundary/result-with-error.accept.json`, `litmus-packages/foreign-boundary/option-as-parameter.reject.json`, `litmus-packages/foreign-boundary/option-behind-a-borrow.reject.json` |
| `foreign.result.right` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/right-beside-a-result.accept.json`, `litmus-packages/foreign-boundary/right-from-an-export.reject.json` |
| `foreign.callback` | `litmus-packages/foreign-boundary/context-with-parameters.accept.json`, `litmus-packages/foreign-boundary/context-without-bytes.accept.json`, `litmus-packages/foreign-boundary/kept-context.accept.json`, `litmus-packages/foreign-boundary/typed-context.accept.json`, `litmus-packages/foreign-boundary/context-of-another-type.reject.json`, `litmus-packages/foreign-boundary/import-with-a-bound.reject.json`, `litmus-packages/foreign-boundary/type-parameter-by-value.reject.json` |
| `foreign.callback.generic` | `litmus-packages/foreign-boundary/closure-as-context.accept.json`, `litmus-packages/foreign-boundary/context-without-bytes.accept.json`, `litmus-packages/foreign-boundary/exported-generic.reject.json` |
| `foreign.callback.type` | `litmus-packages/foreign-boundary/callback-in-a-variable.accept.json`, `litmus-packages/foreign-boundary/callback-left-out.accept.json`, `litmus-packages/foreign-boundary/callback-variable-of-another-type.reject.json` |
| `foreign.callback.pointer` | `litmus-packages/foreign-boundary/callback-with-a-root.accept.json`, `litmus-packages/foreign-boundary/pointer-type-in-parentheses.accept.json`, `litmus-packages/foreign-boundary/callback-needs-more.reject.json` |
| `foreign.roots` | `litmus-packages/foreign-boundary/roots-lent.accept.json`, `litmus-packages/foreign-boundary/extern-asks-for-a-proof.reject.json`, `litmus-packages/foreign-boundary/lent-root-from-proverb.reject.json`, `litmus-packages/foreign-boundary/other-right-in-needs.reject.json`, `litmus-packages/foreign-boundary/root-by-exclusive-borrow.reject.json` |
| `foreign.roots.import` | `litmus-packages/foreign-boundary/callback-with-a-root.accept.json`, `litmus-packages/foreign-boundary/import-that-calls-back.accept.json`, `litmus-packages/foreign-boundary/callback-root-not-borrowed.reject.json` |
| `foreign.names` | `litmus-packages/foreign-boundary/names-in-c.accept.json`, `litmus-packages/foreign-boundary/names-collide.reject.json` |
| `foreign.caller` | `litmus-packages/foreign-boundary/empty-slice.accept.json`, `litmus-packages/foreign-boundary/extern-tests-a-condition.accept.json`, `litmus-packages/foreign-boundary/mutable-borrowed-result.accept.json`, `litmus-packages/foreign-boundary/extern-asks-for-a-proof.reject.json` |
| `foreign.frame` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/state-as-an-object.accept.json` |
| `foreign.frame.kept` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/pointer-kept-until-a-change.accept.json`, `litmus-packages/foreign-boundary/object-ended-while-kept.reject.json`, `litmus-packages/foreign-boundary/pointer-kept-over-a-change.reject.json` |
| `foreign.report` | `litmus-packages/foreign-boundary/evidence-is-only-reported.accept.json` |
| `pkg.native.link` | `litmus-packages/foreign-boundary/native-library.accept.json`, `litmus-packages/foreign-boundary/native-named-twice.accept.json`, `litmus-packages/foreign-boundary/native-absolute-path.reject.json`, `litmus-packages/foreign-boundary/native-outside-the-package.reject.json`, `litmus-packages/foreign-boundary/native-two-providers.reject.json`, `litmus-packages/foreign-boundary/native-without-link.reject.json` |

Three rules have examples on one side only. What a foreign caller passes for an
empty slice (`foreign.borrow.empty`), what a trusted declaration asserts
(`foreign.frame`) and what a report says (`foreign.report`) reject no program,
since the compiler cannot see a promise broken in C.

The rules these amend are listed at the end of
[the proposed chapter](../../spec/115-proposed-foreign-boundary.md) with their new
words: `mod.use.c`, `mod.use.reserved`, `syntax.lex.names`, `syntax.item`,
`syntax.type`, `trust.abi`, `trust.base`, `types.param.type`,
`types.logical.snapshot`, `types.logical.model.structural`, `trust.import.check`, `trust.import.struct`,
`trust.import.all-trusted`, `trust.abi.definition`, `trust.abi.values`,
`trust.abi.type`, `trust.abi.checks`, `trust.abi.callback`, `trust.abi.foreign`,
`fn.pointer.from`, `fn.pointer.extern`, `core.check.fn-address`, `erase.phantom`, `fn.entry.roots`, `pkg.native.providers`
and `core.check.foreign`. They keep their text until the owner decides.

## Decided examples this changes

They stay as they are until the owner decides.

| Example | Change |
|---|---|
| `litmus/conservative-extern/borrow.reject.prvb` | becomes accepted: `&mut u32` crosses |
| `litmus-packages/rust-spellings/use-c-keyword.accept.json` | becomes rejected, with the fix-it `import c` |
| `litmus-packages/rust-spellings/import-c-keyword.reject.json` | stays rejected, for a missing language; its error text changes |
| `litmus/conservative-extern/extern-enum.reject.prvb` | stays rejected, for a missing `repr`; its error text changes |
| `litmus/conservative-extern/needs-proof.reject.prvb` | stays rejected; its error text, "no nonempty needs block", changes |
| `litmus-packages/fn-entry/extern-cannot-request-root.reject.json` | stays rejected, since it asks for `Abort` by value; its error text changes |
| each of the 16 other examples with a C block | the spelling only |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Own<T>` in `std::ffi`. Imported structs may have logical fields and are unsized. `extern fn` pointer types may list borrowed roots. |
| Contracts, logic and proofs | Contracts on imports speak of a foreign object's logical fields as of any value's. No new form of proof. |
| Ownership and permissions | Loans across the boundary are ordinary loans. `Own` is linear. No permission crosses except borrowed roots. |
| Erasure and runtime behavior | Logical fields and rights erase. `Option` and `Result` are converted at a crossing call. Nothing is checked at run time. |
| Modules, compilation and caching | `use` no longer takes a header. A provider's output is cached by the block, the foreign compiler and its inputs (`pkg.build-task.inputs`), so an edit elsewhere builds no foreign code. |
| C interoperability | This RFC. |
| Diagnostics | The old spelling of a C block, and a block without a language, are P0017 with a fix-it. A type that cannot cross is reported at the parameter, with the form that can. |
| Trust model and Lean model | One trusted type is added, `Own`. `assumed.foreign-callers` states the five promises, and `assumed.c-contracts` the frame. Core's check of a foreign entry admits the new forms. |

RFC 0090 lets C give and take whole blocks of raw memory, with the allocator
that frees them in the type. This RFC does not touch that. RFC 0060 sets the
float controls on entry from foreign code, and applies to every entry here.

## Alternatives

**Keep `use "header.h"`, or make C the default after `import`.** Both are
shorter. The first gives one word two meanings: a name that the compiler
checked, and a claim about code it cannot see. The second treats one language
as special in a design whose point is that none is. RFC 0004 chose `use` for C
blocks "for now" and reserved `import` for this.

**A design for each language.** Each could fit its language better. But what
may cross, who may touch lent memory and what is trusted are the same
questions, and four answers would be four things to trust.

**Keep plain values only.** The author writes a C function that takes a
pointer and a length and hands Proverb one number at a time. It trusts C as
much as this RFC does, and no list shows it.

**A mark with a reason on each exported function that trusts its caller**, as
imports have. An import's reason says something new, what the C function does.
An export's would mostly repeat what the signature says. `extern` already marks
the functions that foreign code may call.

**Let a foreign caller promise any `needs` proof.** It saves a test per call.
It also moves the promises from a fixed list, about memory, to whatever a
contract says, where nobody would see a broken one. A function that cannot
afford the test can take a slice in place of an index.

**Check what can be checked on entry**, such as null pointers and tags. The
accepted decision is that no check is inserted. A debug build could add them
later without changing a rule.

**A slice as one struct parameter.** It keeps the pointer and length together,
as Diplomat does. C functions take two parameters, so no existing function
could be imported with a slice.

**A wrapper struct for each foreign type in place of `Own`.** It needs no new
type and is what the trial did. Each binding repeats it, and the module that
declares the wrapper can forge one with no `trusted` in sight.

**End foreign objects automatically.** `Own` could run a named function when
it goes out of scope. It needs a trait that says which, and a rule for one that
needs rights. Nothing here prevents adding it, and the C++ provider will want
it for destructors.

**The WebAssembly component model.** It has records, variants, results and
owned and borrowed handles, close to the five kinds here. Its lists are copied
at each call and it has no exclusive loan.

## Prior art

Rust's `extern "C"` admits any type and trusts the author of each `unsafe`
block. Tools built on it reach forms much like these.
[Diplomat](https://docs.rs/diplomat-runtime) passes objects behind pointers,
a slice as a struct of a pointer and a length, and a result as a struct of a
flag and a union, and writes interfaces in several languages from one
description. [Swift](https://swift.org/documentation/cxx-interop/safe-interop/)
reads bounds and lifetimes from annotations in C and C++ headers, and in its
strict mode treats a pointer without them as unsafe. Lean marks a foreign
parameter as owned or borrowed. None of them states a contract on what the
foreign function does, or lists what a program trusts.

## Unresolved questions

No owner choice is open. I1 to I9 are in [the issue](../../issues/foreign-boundary.md)
with the answers.

**What has been run.** No compiler reads this syntax. The accepted examples were
checked on `main` (`d4ebe1587`) with foreign code replaced by ordinary functions
and types of the same signatures and `extern` removed. 36 of the 38 pass; the
pointer types that list a root, in `callback-with-a-root` and
`pointer-type-in-parentheses`, have no counterpart there. That tests the Proverb
around the boundary and none of the new rules.

**What reviews found.** Two reviews in fresh sessions read the chapter. The first
covered all of it and reported 20 findings, 7 of them serious. The second covered
the rules changed in answer to the first and reported 12, 6 of them serious. The
serious ones were ways to prove something false by exchanging, comparing or rebuilding
foreign objects; promises that left out `Box`, borrowed results and signal handlers;
and pointers that one object keeps to another. All are answered in the text, and each
one that a compiler can see has an example. The answers to the second review were
checked by their author only. Neither review read the Lean model, RFC 0111's layouts
or real headers, and of the C only the header
above and those in the examples were compiled, as C11 and as C++17.

**Proofs through `Own`.** In the same trial, with `Own` as an ordinary struct, `_`
did not prove `v.x.len === 1` after `list_push(&mut v.x, 40)`, though it proves the
like of a parameter `v: &mut list`. So the first program here does its work in
`fill`. `Box` meets the same limit. RFC 0104 (open) widens what `_` may do with
equations, and step 3 of the build has to show that a program can prove something
about an object it holds, by `_` or by a short written proof.

The build, in order:

1. The `import c` spelling, with every block in the repository rewritten in
   the same change.
2. Plain values, borrowed parameters and borrowed roots in defined
   `extern fn`s, in the Lean model's foreign entry first. The LevelDB port
   then builds without a patch.
3. Borrowed parameters in imports, foreign objects and `Own`. The compiler
   first has to reject such an object by value
   ([issue](../../issues/imported-opaque-struct-by-value.md)).
4. `extern enum`, `Option` and `Result`, after RFC 0111's layouts.
5. Callbacks. Generic ones depend on RFC 0062.
6. The trust list and `[native]`.

Verification: each accepted example is compiled as a library, called from a C
program and run with the C compiler's sanitizers, on every backend. Each
generated header is compiled as C11 and as C++17, with GCC and with Clang.

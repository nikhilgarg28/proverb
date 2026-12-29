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
rules and writes the code that joins the two. A provider may refuse more than
these rules do, and allows nothing that they refuse. It adds things to trust, the
code that it generates among them, and the trust report lists each.

It changes one owner decision. [Conservative foreign entries](../conservative-extern.md)
(2026-11-30) lets a defined `extern fn` take only plain values, because
foreign code cannot be checked. Here it may also take borrowed memory, owned
objects and rights. The promises its callers make are fixed by its signature
and listed as trusted. The rest of that decision stands: no proof is asked of a
foreign caller, and no check is inserted.

It also changes how foreign code is named. `use` is for Proverb modules only,
and declarations of foreign code are written `import c "header.h" { .. }`, with
the language always given.

Most of this RFC is built in draft pull requests on top of its own, from 725 on, and
its export half has been tried on seven real packages in five languages
([below](#what-was-tried-on-real-programs)). The owner made the choices I1 to I12 in
the issue on 2026-12-23, and I13 to I15 since then; I2 keeps what was decided on
2026-11-30.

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
pub extern fn parser_new() -> Box<Parser, Malloc> needs(&Heap, &Abort) { .. }
pub extern fn parser_feed(p: &mut Parser, text: &[u8]) needs(&Abort) { .. }
pub extern fn parser_free(p: Box<Parser, Malloc>) { let _ = p.into_inner(); }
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
    pub trusted "a list keeps nothing outside itself, and only list_push changes one"
    struct list { pub len: Nat }        // C's to look inside; contracts speak of `len`

    trusted "an empty list"
    fn list_new() -> (v: Foreign<list>) gives(@(v.value().len === 0));
    trusted "adds x at the end"
    fn list_push(v: &mut list, x: i32) gives(@(final!(v).len === v.len + 1));
    trusted "the number of items"
    fn list_len(v: &list) -> (n: usize) gives(@(n === v.len));
    trusted "one item"
    fn list_at(v: &list, i: usize) -> (e: &i32) needs(@(i < v.len));
    trusted "ends the list"
    fn list_free(v: Foreign<list>);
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
layout is compared with the header's. An `extern enum` names its tag type with `repr`:
`#[repr(u8)]` if no variant has a payload, and otherwise `#[repr(C, u8)]`. That
fixes its layout as RFC 0111 (`layout.repr`, proposed) says. Its payloads
are plain values. A tag that names no variant is not a value of the type, so a C
enum that holds flags or may grow is declared as its integer type instead. An
`extern union` stays an error. So do 128-bit integers and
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
| `&CStr` | `const char *`, to text that ends with a zero byte |

A crossing borrow is always an address, also where Proverb would pass a small
value by copy. Behind a slice, `T` is a plain value, because C steps from one
element to the next. Behind `&` and `&mut` it is a plain value or an object
([below](#objects-foreignobject)).

A result may be a borrow, as for any accessor (`fn.accessor`). One reference is a
pointer. A slice is a struct of the pointer and the length. In a declaration there
is no body that shows where the result comes from, so the signature has to: a `&mut`
result needs something that is borrowed with `&mut`, and it covers a part of that and
nothing else. tinyxml2's `XMLNode::Parent()` shows why. As `fn parent(n: &mut node) -> &mut
node` it would hand out a node that another borrow may have, and two borrows of one
number are enough to prove something false. A `&` result where nothing is borrowed is
something that always lives, as the text of `zlibVersion()` does.

**C strings.** `std::ffi::CStr` is the bytes up to a zero byte, and `&CStr` crosses
as one pointer. A literal `c"text"` is one, and `CStr::from_bytes` turns bytes that
end with a zero into one without a copy, given the proof `c_string`. Until now the
design had C strings as `[u8]` with that proof in the contract. This cannot work for
an exported function, since foreign code gives no proofs. The type covers both
directions, and it needs nothing in the core that foreign objects do not need
already.

**Empty slices.** Foreign code may pass any pointer with length 0, null
included, and the slice is empty. Proverb passes a pointer that is not null
and that C must not read through.

**Matching a header.** An imported function's prototype is compared as
`trust.import.check` says, with two allowances. The header may leave out `const`
for what is lent with `&`, as many C libraries do; the declaration then
promises that C does not write. A borrow of one value matches a pointer to
`void`, and so does a slice of `u8`, which also matches one to any character
type, as `&CStr` does. A slice of wider items does not: such functions count in bytes.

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
parameter only in `Ptr`, `Foreign` and `Snap`, so `std::mem::swap` cannot exchange two. It
implements no trait, and code outside `std::ffi` is not generic over `Foreign<T>`, since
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

pub struct db<id: Nat>;
pub struct stmt<id: Nat>;

fn db_open() -> (id: Nat, right: Connected<id>, d: Foreign<db<id>>);
fn db_prepare<id: Nat>(d: &mut db<id>) -> Foreign<stmt<id>> needs(&mut Connected<id>);
fn stmt_step<id: Nat>(s: &mut stmt<id>) -> bool needs(&mut Connected<id>);
fn stmt_end<id: Nat>(s: Foreign<stmt<id>>) needs(&mut Connected<id>);
fn db_close<id: Nat>(d: Foreign<db<id>>) needs(right: Connected<id>);
```

A foreign type may have logical parameters like `id`, for what never changes while
the object lives. C sees none of them, and callers do not write them. `db_close`
takes the permission, so a program that closes the database while a statement is
left cannot end that statement, and does not compile. A text borrowed from the
database borrows the permission too, so it cannot be in use across `stmt_step`.

Changing an object can also spoil a pointer to it: a vector that grows moves its
items away from under a cursor. A function that does this takes the permission by
value and returns it with another index, `Live<id, now>` for `Live<id, at>`, and the
cursor asks for the index it was made under. So a cursor made before the change is
refused after it.

The rule is `foreign.frame.kept`. It costs the author one permission for each such
library.

**Objects with several owners, and changes that nobody sees.** RE2's `Match` is
`const` and fills a cache. A `shared_ptr`, a Rust `Arc` and every Lean object count
their owners, and copying one through `&` writes the count. So a function may change
its own object behind `&` as long as no declared field and no borrowed result in use
shows it, and several `Foreign`s may stand for one object (`foreign.frame.shared`). A
contract then speaks only of what the other owners cannot change. And `&mut` to such an
object does not mean that nobody else has it: another `Foreign` may lead there. So no function
relies on that, and none returns a `&mut` result into it. Two such results out of two
copies of one handle would prove that a number is 1 when it is 9. For the same reason
no backend may tell its C compiler that what `&list` points to stays the same, as the
LLVM backend does for Proverb's own types today.

**A Proverb object.** Any struct or enum may stand behind `&`, `&mut` or `Box` in
the signature of an `extern fn`. One that is exported by name needs a C name for the
type, so there the type has no parameters. If it is a plain value, C
sees its layout. Otherwise C sees `struct Parser;`, declared and never defined, so
C can hold the pointer and pass it back and nothing else.
The type needs no `extern` for this, because no layout is promised. An imported
function may take one the same way, and can only pass it on to Proverb.

### Owned objects (`foreign.own`)

`Box<T, A>` and `Foreign<T>` cross as one pointer that is never null. `Option` of
either is the same pointer, null for `None`.

`Foreign<T>`, in `std::ffi`, is the right to one object that foreign code made, of a
struct type that an import declares. A number or a text has no such type: which
function frees a `char *` depends on the library that made it, so each library's text
gets a struct of its own. `Foreign` is linear, so a program that forgets to end the object does not compile, and
neither does one that uses it afterwards. As with `Box`, `get` and `get_mut`
lend the object, and `value` is what it holds, for proofs. Only foreign code makes
a `Foreign`, and only foreign code consumes it: what ends the object is a foreign
function, named in the program.

A `Box` in an `extern fn` gives foreign code a Proverb value to keep, whatever its
allocator is. The package exports the function that takes it back, such as `parser_free`
above. An imported function may return a `Box` too, one that it was given earlier.
No such function is generated.

Some languages may move an object when it changes. Lean's arrays do. Such a
function takes the `Foreign` and returns one:

```proverb
fn array_push(v: Foreign<array>, x: u32) -> (r: Foreign<array>) gives(@(r.value().len === v.value().len + 1));
```

### Results that may fail (`foreign.result`)

The result of a function that crosses may be `Option<T>` or `Result<T, E>`,
where `T` and `E` are things that may be results, or `()`. C sees a struct of a
tag and a union, as for an `extern enum` with the tag type `u8`, or a nullable
pointer where that is what `Option<T>` is. The tag is the variant's position
in its declaration. A payload of `()` has no member, and there is no union when
no payload has bytes. The struct is named after the type (`foreign.names`), so two
functions with the same result share one. Only exports return one: no struct in the header of an
imported function is known to be this one.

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
- **Rights.** A callback may need rights, and its pointer type says so:
  `extern fn(&mut C) needs(&Abort)`. It may also borrow a permission that the import
  itself borrows, as was decided for Rust on 2026-12-10. So a timer's callback can stop
  its own timer: `extern fn(&mut C, &timer<id, t>) needs(&mut Timers<id>, &Current<t>)`.
- **Contexts that foreign code keeps** are owned: `ctx: Box<C, Malloc>`, with
  callbacks that take `&mut C` and a last one that takes the `Box` back.

- **Functions that foreign code hands over.** Proverb code calls one as it calls any
  function pointer, in ordinary code:

  ```proverb
  pub extern fn smaller(a: u32, b: u32, less: extern fn(u32, u32) -> bool) -> u32 {
      if less(a, b) { a } else { b }
  }
  ```

  That `less` behaves as its type says is one of the promises of the foreign caller, and
  the header and the trust report list it. `trust.abi.call` asked for a `trusted`
  function around each such call, whose reason could only repeat the promise.

What the foreign function does with a callback is part of its trusted
declaration, since only its author knows. The frame below says what it may
always do.

### Rights that a foreign caller lends or gives (`foreign.roots`)

An exported function may borrow root permissions with `&` in its `needs`
block, or take them by value as `main` does. It may also borrow the `Current`
of its thread, and `Suspend` if it may wait:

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

A function that borrows a root has it for the length of the call. One that starts work
which goes on after it returns needs its own, so it takes the root by value:

```proverb
pub extern fn pool_start(threads: u32) -> Box<Pool, Malloc> needs(Heap, Abort, Spawn) { .. }
```

Each call gets new ones. This RFC first refused it, because nothing stops foreign code
from calling twice, and then the program has two. That is harmless now: RFC 0134 lets a
program make a second `Heap`, `Abort`, `Spawn` or `Globals` from one that it has
(`duplicate(&mut self)`), so holding one never meant that nobody else does. What a root
means is that the program allows the thing. Here the foreign program does, for as long as
it runs, and the header says so. An import that calls such a function takes the root by
value too. `Current<t>` is still only lent, and `&mut` on a root stays an error, since a
function that wants more than a borrow takes the root.

### What a foreign caller promises (`foreign.caller`)

A caller that is not Proverb cannot be checked. When it calls an `extern fn`,
by name or through a pointer, it promises:

1. **Values.** Each argument is a value of its type: a pointer that is not
   null where the type is not an `Option`, a `bool` that is 0 or 1, a tag that
   names a variant, a `char` that is one, text that is UTF-8, a function pointer
   that is one of a function with its type, which keeps the frame below and can be called
   until the program ends.
2. **Borrowed memory.** It is live, aligned and holds an initialised value of its
   type. While the loan lasts nobody writes to what was lent with `&`, and nobody
   else reads or writes what was lent with `&mut`. Two arguments of which one
   is `&mut` do not overlap. What comes back as a borrow is used only while the
   loan is kept, and holds a value of its type when the caller has written to it.
3. **Objects.** A pointer to an object is one that was given out for that type, and
   the object is still live. A `Box` was given out as one and has not been given back
   since. A `Foreign` has no other owner. Neither overlaps another argument or is used
   afterwards.
4. **Rights.** The program may do what the roots allow, during the call and, for a root
   that the function takes by value, also after it. If the function borrows `&mut Suspend`,
   the thread may wait.
5. **Threads.** All this holds against other threads too. A function that borrows
   `Current<t>` is called on thread `t`, with objects that were given out for that thread,
   or on it where their type lacks `Send`, and stays on it until it returns.
   No signal handler calls a
   Proverb function: it might interrupt the allocator, or a C function that the Proverb
   function calls too. Nothing cancels a thread in the middle of a Proverb function, since
   what the function holds would never be given back.
6. **The process.** The library is not unloaded while its code or a thread that it started
   runs, or before the threads that called it have ended: RFC 0134's `ThreadLocal<T>` is
   made on a foreign thread when it is first used there, and cleaned up by the operating
   system's hook at the end of that thread. A child made by `fork` calls no Proverb
   function, since it has only one of the parent's threads and locks may stay held.

These are the only promises. They follow from the signature, so the source
needs no further mark, and the generated header states them above each
function. A signature of integers, floats, `bool`, which a C compiler makes 0 or
1 itself, `extern struct`s of these and `Option<Ptr<T>>` asks for nothing but the last
two of them.

Promise 2 asks that a buffer for output be filled before the call, with zeros for
example. Every language tried here hands out such buffers unfilled: Node's
`allocUnsafe`, Python's `PyBytes_FromStringAndSize`, Rust's `with_capacity`. The glue
has to fill them, which costs a `memset`, until Proverb has a form for memory that is
only written.

A condition such as "`i` is less than the length" is not among them. A `needs`
proof on a defined `extern fn` stays an error. The function tests it, or
returns an error:

```proverb
pub extern fn restart_at(s: &[u8], i: usize) -> Option<u32> {
    if i >= s.len() { return None; }
    Some(restart(s, i))                 // `restart` needs the proof
}
```

In return, a defined `extern fn` promises more than its C type says, since it is
checked: its `gives` block holds, it writes only to what was lent with `&mut`, and it
keeps no pointer to it (`foreign.definition`). A generated interface can say so, for
example with Rust's lifetimes.

### Threads (`foreign.thread`)

When this RFC was written Proverb had no threads, but the programs that call it did. The first version of this
RFC let two calls that take objects never overlap, not even with two objects. Ordinary
programs break that. In a run of LevelDB with two writers, 33,738 calls of such
functions overlapped. In Node with four workers, each with objects of its own, 196,191
of 235,264 did.

Rust answers this with two facts about a type, `Send` and `Sync`: whether its values may
move to another thread, and whether several threads may read one. Proverb says it about
the code instead, with the rights that a function borrows.

**`&` means that others may have it too, and `&mut` that nobody else has.** That is what
the two mean on one thread, and here they mean it for all threads. In Rust a type can
change behind `&`, as `Cell` does, so `Sync` has to say which types do not. Checked
Proverb code never writes through `&`, so there is nothing to say. A trusted declaration
promises the same: two threads may be in the function at once with one object lent by
`&`. If its author cannot promise that, the function borrows with `&mut`. One whose
library keeps something unguarded in its globals, such as the state of `rand`, borrows a
permission that the binding declares for it, as today for any state of a library
(`trust.import.state`). A `static mut` can keep that permission and give it to one
caller at a time. For this its `acquire` and `release` become atomic, since `&Globals` may
now be in use on several threads.

**`Current<t>` is the right to run on thread `t`.** Some things belong to one thread: a
window, an OpenGL context, a lock that the thread which took it has to release. The type
of such an object names the thread, and the functions that need to run there borrow its
`Current`:

```proverb
import c "window.h" {
    pub struct window;                               // tied to its thread
    trusted "draws the window"
    fn window_draw(w: &mut window);
}

#[derive(!Discard)]
pub struct Editor<t: ThreadId> { view: Foreign<window<t>>, lines: u32 }

pub extern fn editor_lines<t: ThreadId>(e: &Editor<t>) -> u32 { e.lines }      // on any thread
pub extern fn editor_draw<t: ThreadId>(e: &mut Editor<t>) needs(&Current<t>) {    // on thread t
    window_draw(&mut e.view.get_mut());
}
```

The `Editor` itself may be moved, stored and read anywhere. Only what touches the window
is held to the thread. `main` and each exported function can borrow the `Current` of the
thread that runs them, and nothing else makes one.

**A `Current` never leaves its thread.** It is only ever lent, with `&`, so no value can
carry it. What is left is generic code that hands a loan of anything to other threads:

```proverb
import c "pool.h" {
    trusted "calls work with ctx and each number below n, on several threads at once, and waits until all are done"
    fn pool_run<C: ?Discard>(n: u32, ctx: &C, work: extern fn(&C, u32)) needs(&mut Suspend);
}

pool_run(4, &editor, count)        // the workers carry the window, and cannot draw it
pool_run(4, &current, draw)           // error: `Current<t>` is not `Send`
```

So there is a class `Send` after all. This RFC first defined it, and RFC 0134 has it now, with
`Current<t>` itself (`types.class.send`, `thread.current`). It asks what Rust's asks, whether
another thread may use this. The answer is no for the right, for an `Rc`, whose count has no guard, and for what holds one of
them. Those cross only in a function that borrows a `Current` (`foreign.thread.send`). It is yes for a
window, since whoever wants to touch it has to have the right as well. Every type parameter has
`Send` unless it is marked `?Send`, as `Sized` works in Rust, so ordinary code never writes it.

**A foreign object is tied to its thread unless its declaration says otherwise.** For
`struct window;` the compiler adds the parameter `t`, and `&Current<t>` to each function
that takes or returns one. So an object is safe before anyone has thought about threads.
Nothing is added to a callback, which a library may well call on a thread of its own, as
`uv_queue_work` does. A callback that touches the object is refused until the declaration
says that it runs on the object's thread. `trusted` before the struct claims that its
functions run anywhere:

```proverb
import c "expat.h" {
    pub trusted "a parser keeps all its state in itself"
    struct XML_ParserStruct;
}
```

A function can also list `t: ThreadId` itself, to say where its callback runs or that it
may be called from anywhere. Then nothing is added to it, and it says what it needs. So a
worker can post to the loop of another thread:

```proverb
import c "loop.h" {
    pub struct main_loop;
    trusted "runs what is posted, one after the other, until there is no more"
    fn loop_run(l: &main_loop);                              // on the thread of the loop
    trusted "keeps ctx and done for loop_run; a lock guards the queue"
    fn loop_post<t: ThreadId, C>(l: &main_loop<t>, ctx: Box<C, Malloc>,
                                 done: extern fn(Box<C, Malloc>) needs(&Current<t>));   // on any
}
```

A function without an object says nothing of the kind, and nothing can be added to it:
`fn glfwPollEvents();` claims to run on any thread. The trust report shows which
functions claim that.

What this costs: a type that holds something tied to a thread shows it, as `Editor<t>`
does, and so does every function between the thread's entry and the call that needs it.
A call that has no argument with `t` in its type writes it, as `window_open<t>()` does,
or passes the right, as `window_open() # (&current)` does (`fn.contract.determined`). Code
that touches no such object sees none of this.

A generated interface passes on what the types say. Rust gets a type that is not `Send`
where a `ThreadId` is among the parameters or the Proverb type lacks `Send`, and one that is
`Send` and `Sync` elsewhere.
Python and JavaScript, whose types cannot say it, get a test at each call. Their garbage
collectors matter most. In a Python test, 150 objects made on one thread were ended on
another even with the global lock. An interface keeps such an object until its own thread
can end it.

Why this is enough for proofs that know one thread: a checked body touches only what it
has a right to, and the rights of two calls that run at once have nothing in common, or
share what neither changes. So neither can tell that the other runs. This is the
argument of concurrent separation logic. The Lean model has one thread and does not
prove it yet, so `assumed.foreign-callers` states it until the model has RFC 0134's threads.

### What a trusted declaration promises (`foreign.frame`)

`trust.import.all-trusted` says that an imported function touches only memory
that its `needs` block takes. That sentence becomes a list, for the forms this
RFC adds. An imported function:

- writes to what it is lent only where it is lent with `&mut`, or where nobody can see
  it, as above, and looks inside neither a Proverb object nor a context, whose layout
  it does not know;
- touches nothing else for which Proverb holds a right, except what a permission in
  its `needs` block stands for and by calling Proverb functions. It calls those as
  `foreign.caller` says. Its library's own state,
  `errno` and the C heap are not such things;
- leaves a value of the type in all it was lent with `&mut`, and returns a value
  of its result type;
- keeps no pointer to what it was lent after it returns, except through its result
  or another object, tied by a permission as above. What a borrowed result covers
  stays live and unchanged while it is in use;
- may run on any thread unless it borrows a `Current`, and at the same time as other calls,
  unless one of them has something with `&mut` that the other has too. A function borrows
  the `Current` if it depends on which thread calls it, such as one that reads what an
  earlier call left in `errno`. RFC 0150 counts on this: a call that waits is made on a
  helper thread when a fiber makes it, unless it borrows a `Current`. So the declaration of
  a function that borrows `&mut Suspend` and no `Current` names only types with `Send`;
- lends Proverb code on another thread no `Current` but that of the thread;
- waits for nothing, such as a lock, a time or input, unless it borrows `&mut Suspend`,
  and waits for what may be held by code that waits itself, as a lock may be, only if it
  borrows `&Deadlock` too. These permissions are
  those of RFCs 0150 and 0134. A lock held
  briefly, and never while waiting, is not waiting, so `malloc` may take its own;
- returns, on the thread that called it, or ends the program and has `Abort`. It
  does not unwind into Proverb code, and no `longjmp` skips a Proverb function. Nor does
  Proverb unwind into foreign code.

What the function leaves running when it returns, such as a thread or a signal
handler, is bound by the same list. So is code that no declaration names, such as the
constructors of a C++ library's globals.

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
them (`trust.import.state`), which the pointer types of its callbacks do not list.

### The trust list (`foreign.report`)

A build's trust report has one entry for every promise of foreign code that
the program relies on:

| From | Entries |
|---|---|
| a trusted declaration | its reason; its frame; each clause of its contract; its prototype and types |
| a foreign struct declared with `trusted` | its reason |
| a defined `extern fn` that is exported or whose address is taken | the promises of `foreign.caller` that its signature asks for |
| a provider | each file that it generated |
| the link | each library and foreign package, with its version |

Each entry for a declaration names the declaration, its place in the source, and who stands
behind it:

| Evidence | Meaning | In C |
|---|---|---|
| `compiler` | the other language's compiler refuses code that breaks it | prototypes, struct layouts, constants |
| `proved` | a named proof checker accepted it as a theorem, listed with its axioms | none |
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
included together. Two types with one C name in a header are an error, and one of them
can then give its own (`trust.abi.export`).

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
| How is an object held? | `Foreign<T>` | `Foreign<T>` | `Foreign<T>` over a Rust `Box` | `Foreign<T>` over a counted reference |
| How does a call fail? | by its return value | an exception becomes `Err`; one that the declaration does not mention ends the program, so it needs `&Abort` | `Result`; a panic is treated as an exception | `Option`, `Except` |
| What starts first? | nothing | nothing | nothing | the runtime, and each foreign thread |
| What can its compiler confirm? | prototypes | types | types and ownership; not lifetimes that pass through a raw pointer | the contract |

Python, JavaScript and Zig need the second direction only, and a script of
90 lines wrote it for the trial below. What the trial and the reviews showed that such
an interface must do itself:

- **Overlap.** `ws`, the usual WebSocket package for Node, passes one buffer as source
  and as output. No type there says that it may not, so the interface compares the
  addresses of what is lent with `&mut`, and copies or refuses.
- **Memory that others can change.** A `SharedArrayBuffer` or a buffer that Python code
  still holds is copied, or locked for the call.
- **One call at a time for each object.** An object that is in a `&mut` call, on another
  thread or further up the stack, refuses a second call, as PyO3 does.
- **Its own trust.** The interface is code that nobody proved. It is listed.

## What was tried on real programs

The LevelDB port tried the export half on C++. A second trial
(pull request 567) moved a part of seven packages to Proverb, through
the C code that a patched compiler generates, and ran each package's own tests:

| Package | What Proverb does | Its tests |
|---|---|---|
| zlib (C) | `adler32` | all pass |
| adler2 (Rust) | the checksum | 10 of 10, and the crate itself still forbids `unsafe` |
| `bufferutil` and `ws` (JavaScript, also as WebAssembly) | masks and unmasks | 6 of 6 and 426 of 428; the same 2 fail without Proverb |
| `websockets` (Python) | masks and unmasks | 768 pass, 7 are skipped |
| MarkupSafe (Python) | escapes | 78 of 78 |
| websocket.zig (Zig) | masks | 39 of 39 |
| lean-zip (Lean) | the overlapping copies of inflate | all pass |

Every signature there fits the rules: slices, numbers and `bool`. A slice also asks
the interface for the true length of each buffer. `bufferutil` trusts the length that
its caller names, and its new interface compares the two.

For the import half, the types of the 3,292 public functions of ten C libraries were
compared with the rules, by shape alone and without contracts:

| Form | Functions that fit |
|---|---|
| without `&CStr` | 73% |
| with `&CStr` | 85% |
| if a length could also be another type than `size_t` | 89% |
| if a value could also be returned through a pointer to unset memory | 93% |

A `static inline` function in a header of the package covers the last two and the
functions with variable arguments.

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
| `foreign.borrow.text` | `litmus-packages/foreign-boundary/c-string.accept.json`, `litmus-packages/foreign-boundary/c-string-lent-to-be-changed.reject.json`, `litmus-packages/foreign-boundary/c-string-with-a-zero-inside.reject.json` |
| `foreign.borrow.result` | `litmus-packages/foreign-boundary/borrowed-result.accept.json`, `litmus-packages/foreign-boundary/c-string.accept.json`, `litmus-packages/foreign-boundary/mutable-borrowed-result.accept.json`, `litmus-packages/foreign-boundary/result-that-always-lives.accept.json`, `litmus-packages/foreign-boundary/borrowed-result-in-use.reject.json`, `litmus-packages/foreign-boundary/exclusive-result-of-a-shared-loan.reject.json`, `litmus-packages/foreign-boundary/import-returns-a-slice.reject.json` |
| `foreign.borrow.header` | `litmus-packages/foreign-boundary/header-bytes-as-void.accept.json`, `litmus-packages/foreign-boundary/header-without-const.accept.json`, `litmus-packages/foreign-boundary/header-items-as-void.reject.json`, `litmus-packages/foreign-boundary/header-length-as-int.reject.json`, `litmus-packages/foreign-boundary/header-write-through-const.reject.json` |
| `foreign.object` | `litmus-packages/foreign-boundary/callback-with-a-permission.accept.json`, `litmus-packages/foreign-boundary/context-with-parameters.accept.json`, `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/proverb-object.accept.json`, `litmus-packages/foreign-boundary/proverb-object-by-value.reject.json`, `litmus-packages/foreign-boundary/proverb-object-with-parameter.reject.json` |
| `foreign.object.foreign` | `litmus-packages/foreign-boundary/foreign-object-behind-borrows.accept.json`, `litmus-packages/foreign-boundary/foreign-object-as-type-argument.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built-in-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built.reject.json`, `litmus-packages/foreign-boundary/foreign-object-by-value.reject.json`, `litmus-packages/foreign-boundary/foreign-objects-exchanged.reject.json`, `litmus-packages/foreign-boundary/foreign-in-generic-code.reject.json`, `litmus-packages/foreign-boundary/trait-for-a-foreign-object.reject.json` |
| `foreign.object.fields` | `litmus-packages/foreign-boundary/foreign-fields-in-contracts.accept.json`, `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/foreign-field-changed.reject.json`, `litmus-packages/foreign-boundary/foreign-field-holds-a-function.reject.json`, `litmus-packages/foreign-boundary/foreign-field-holds-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-fields-after-a-call.reject.json`, `litmus-packages/foreign-boundary/foreign-fields-mixed.reject.json`, `litmus-packages/foreign-boundary/foreign-object-built-in-a-proof.reject.json`, `litmus-packages/foreign-boundary/foreign-object-taken-apart.reject.json` |
| `foreign.own` | `litmus-packages/foreign-boundary/foreign-object.accept.json`, `litmus-packages/foreign-boundary/foreign-in-a-borrow.accept.json`, `litmus-packages/foreign-boundary/foreign-of-plain-data.accept.json`, `litmus-packages/foreign-boundary/several-owners.accept.json`, `litmus-packages/foreign-boundary/foreign-built.reject.json`, `litmus-packages/foreign-boundary/foreign-forgotten.reject.json`, `litmus-packages/foreign-boundary/foreign-of-a-proverb-object.reject.json`, `litmus-packages/foreign-boundary/foreign-used-after-its-end.reject.json` |
| `foreign.own.cross` | `litmus-packages/foreign-boundary/box-may-be-null.accept.json`, `litmus-packages/foreign-boundary/kept-context.accept.json`, `litmus-packages/foreign-boundary/proverb-object.accept.json`, `litmus-packages/foreign-boundary/box-after-it-was-given.reject.json` |
| `foreign.result` | `litmus-packages/foreign-boundary/names-in-c.accept.json`, `litmus-packages/foreign-boundary/result-with-error.accept.json`, `litmus-packages/foreign-boundary/option-as-parameter.reject.json`, `litmus-packages/foreign-boundary/option-behind-a-borrow.reject.json`, `litmus-packages/foreign-boundary/import-returns-a-result.reject.json` |
| `foreign.result.right` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/right-beside-a-result.accept.json`, `litmus-packages/foreign-boundary/right-from-an-export.reject.json` |
| `foreign.callback` | `litmus-packages/foreign-boundary/context-on-other-threads.accept.json`, `litmus-packages/foreign-boundary/context-with-parameters.accept.json`, `litmus-packages/foreign-boundary/context-without-bytes.accept.json`, `litmus-packages/foreign-boundary/kept-context.accept.json`, `litmus-packages/foreign-boundary/typed-context.accept.json`, `litmus-packages/foreign-boundary/context-of-another-type.reject.json`, `litmus-packages/foreign-boundary/import-with-a-bound.reject.json`, `litmus-packages/foreign-boundary/type-parameter-by-value.reject.json` |
| `foreign.callback.generic` | `litmus-packages/foreign-boundary/closure-as-context.accept.json`, `litmus-packages/foreign-boundary/context-without-bytes.accept.json`, `litmus-packages/foreign-boundary/exported-generic.reject.json` |
| `foreign.callback.type` | `litmus-packages/foreign-boundary/callback-in-a-variable.accept.json`, `litmus-packages/foreign-boundary/callback-left-out.accept.json`, `litmus-packages/foreign-boundary/callback-variable-of-another-type.reject.json` |
| `foreign.callback.pointer` | `litmus-packages/foreign-boundary/callback-with-a-permission.accept.json`, `litmus-packages/foreign-boundary/callback-with-a-root.accept.json`, `litmus-packages/foreign-boundary/pointer-type-in-parentheses.accept.json`, `litmus-packages/foreign-boundary/callback-needs-more.reject.json`, `litmus-packages/foreign-boundary/callback-on-a-pool.reject.json`, `litmus-packages/foreign-boundary/callback-runs-its-loop.reject.json`, `litmus-packages/foreign-boundary/window-used-by-workers.reject.json` |
| `foreign.roots` | `litmus-packages/foreign-boundary/callback-with-a-permission.accept.json`, `litmus-packages/foreign-boundary/roots-lent.accept.json`, `litmus-packages/foreign-boundary/roots-taken.accept.json`, `litmus-packages/foreign-boundary/exported-index.reject.json`, `litmus-packages/foreign-boundary/exported-thread-that-nothing-names.reject.json`, `litmus-packages/foreign-boundary/extern-asks-for-a-proof.reject.json`, `litmus-packages/foreign-boundary/lent-root-from-proverb.reject.json`, `litmus-packages/foreign-boundary/other-right-in-needs.reject.json`, `litmus-packages/foreign-boundary/root-by-exclusive-borrow.reject.json`, `litmus-packages/foreign-boundary/two-threads-at-once.reject.json` |
| `foreign.roots.import` | `litmus-packages/foreign-boundary/callback-with-a-permission.accept.json`, `litmus-packages/foreign-boundary/callback-with-a-root.accept.json`, `litmus-packages/foreign-boundary/import-that-calls-back.accept.json`, `litmus-packages/foreign-boundary/posted-to-its-thread.accept.json`, `litmus-packages/foreign-boundary/callback-root-not-borrowed.reject.json`, `litmus-packages/foreign-boundary/callback-takes-what-is-lent.reject.json` |
| `foreign.thread` | `litmus-packages/foreign-boundary/library-state.accept.json`, `litmus-packages/foreign-boundary/object-for-any-thread.accept.json`, `litmus-packages/foreign-boundary/library-state-shared.reject.json` |
| `foreign.thread.current` | `litmus-packages/foreign-boundary/closure-with-a-current.accept.json`, `litmus-packages/foreign-boundary/current-to-marked-code.accept.json`, `litmus-packages/foreign-boundary/permission-of-a-job.accept.json`, `litmus-packages/foreign-boundary/window-on-its-thread.accept.json`, `litmus-packages/foreign-boundary/current-as-a-context.reject.json`, `litmus-packages/foreign-boundary/current-behind-an-associated-type.reject.json`, `litmus-packages/foreign-boundary/current-given-back.reject.json`, `litmus-packages/foreign-boundary/current-lent-to-be-changed.reject.json`, `litmus-packages/foreign-boundary/current-taken.reject.json`, `litmus-packages/foreign-boundary/current-to-generic-code.reject.json`, `litmus-packages/foreign-boundary/mark-beside-an-unmarked-trait.reject.json`, `litmus-packages/foreign-boundary/marked-parameter-to-a-pool.reject.json`, `litmus-packages/foreign-boundary/two-threads-at-once.reject.json`, `litmus-packages/foreign-boundary/window-on-another-thread.reject.json`, `litmus-packages/foreign-boundary/window-without-its-thread.reject.json` |
| `foreign.thread.send` | `litmus-packages/foreign-boundary/one-thread-object-on-its-thread.accept.json`, `litmus-packages/foreign-boundary/one-thread-object-anywhere.reject.json` |
| `foreign.thread.other` | `litmus-packages/foreign-boundary/context-on-other-threads.accept.json`, `litmus-packages/foreign-boundary/loan-used-by-workers.accept.json`, `litmus-packages/foreign-boundary/window-carried-by-workers.accept.json`, `litmus-packages/foreign-boundary/current-as-a-context.reject.json`, `litmus-packages/foreign-boundary/marked-parameter-to-a-pool.reject.json`, `litmus-packages/foreign-boundary/window-used-by-workers.reject.json` |
| `foreign.thread.object` | `litmus-packages/foreign-boundary/callbacks-in-a-struct.accept.json`, `litmus-packages/foreign-boundary/function-with-its-own-rules.accept.json`, `litmus-packages/foreign-boundary/object-for-any-thread.accept.json`, `litmus-packages/foreign-boundary/foreign-of-plain-data.accept.json`, `litmus-packages/foreign-boundary/posted-to-its-thread.accept.json`, `litmus-packages/foreign-boundary/struct-that-names-a-tied-object.accept.json`, `litmus-packages/foreign-boundary/window-carried-by-workers.accept.json`, `litmus-packages/foreign-boundary/window-on-its-thread.accept.json`, `litmus-packages/foreign-boundary/any-thread-claimed-for-a-proverb-type.reject.json`, `litmus-packages/foreign-boundary/callback-on-a-pool.reject.json`, `litmus-packages/foreign-boundary/foreign-of-plain-data-without-a-claim.reject.json`, `litmus-packages/foreign-boundary/thread-named-by-a-callback-alone.reject.json`, `litmus-packages/foreign-boundary/tied-object-without-its-thread.reject.json`, `litmus-packages/foreign-boundary/window-on-another-thread.reject.json`, `litmus-packages/foreign-boundary/window-without-its-thread.reject.json` |
| `foreign.names` | `litmus-packages/foreign-boundary/names-in-c.accept.json`, `litmus-packages/foreign-boundary/names-collide.reject.json` |
| `foreign.caller` | `litmus-packages/foreign-boundary/function-from-a-caller.accept.json`, `litmus-packages/foreign-boundary/empty-slice.accept.json`, `litmus-packages/foreign-boundary/extern-tests-a-condition.accept.json`, `litmus-packages/foreign-boundary/mutable-borrowed-result.accept.json`, `litmus-packages/foreign-boundary/extern-asks-for-a-proof.reject.json` |
| `foreign.frame` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/state-as-an-object.accept.json` |
| `foreign.frame.shared` | `litmus-packages/foreign-boundary/several-owners.accept.json` |
| `foreign.frame.kept` | `litmus-packages/foreign-boundary/object-that-keeps-another.accept.json`, `litmus-packages/foreign-boundary/pointer-kept-until-a-change.accept.json`, `litmus-packages/foreign-boundary/callback-runs-its-loop.reject.json`, `litmus-packages/foreign-boundary/object-ended-while-kept.reject.json`, `litmus-packages/foreign-boundary/pointer-kept-over-a-change.reject.json` |
| `foreign.definition` | `litmus-packages/foreign-boundary/export-that-gives-a-fact.accept.json`, `litmus-packages/foreign-boundary/export-that-gives-too-much.reject.json` |
| `foreign.report` | `litmus-packages/foreign-boundary/evidence-is-only-reported.accept.json` |
| `pkg.native.link` | `litmus-packages/foreign-boundary/native-library.accept.json`, `litmus-packages/foreign-boundary/native-named-twice.accept.json`, `litmus-packages/foreign-boundary/native-absolute-path.reject.json`, `litmus-packages/foreign-boundary/native-outside-the-package.reject.json`, `litmus-packages/foreign-boundary/native-two-providers.reject.json`, `litmus-packages/foreign-boundary/native-without-link.reject.json` |

Four rules have examples on one side only. What a foreign caller passes for an
empty slice (`foreign.borrow.empty`), what a trusted declaration asserts
(`foreign.frame`, `foreign.frame.shared`) and what a report says (`foreign.report`)
reject no program, since the compiler cannot see a promise broken in C.

The rules these amend are listed at the end of
[the proposed chapter](../../spec/115-proposed-foreign-boundary.md) with their new
words: `mod.use.c`, `mod.use.reserved`, `text.lit.bare`, `syntax.lex.names`, `syntax.item`,
`syntax.type`, `trust.abi`, `trust.base`, `types.param.type`, `types.logical.snapshot`,
`types.logical.model.structural`, `trust.import.check`, `trust.import.struct`,
`trust.import.all-trusted`, `trust.abi.definition`, `trust.abi.values`, `trust.abi.type`,
`trust.abi.checks`, `trust.abi.callback`, `trust.abi.call`, `trust.abi.foreign`,
`fn.pointer`, `fn.pointer.from`, `fn.pointer.extern`, `core.check.fn-address`,
`core.check.call-pointer`, `erase.phantom`, `fn.entry.roots`, `env.birth`,
`pkg.native.providers` and `core.check.foreign`. They keep their text until the owner decides.

## Decided examples this changes

They stay as they are until the owner decides.

| Example | Change |
|---|---|
| `litmus/conservative-extern/borrow.reject.prvb` | becomes accepted: `&mut u32` crosses |
| `litmus-packages/rust-spellings/use-c-keyword.accept.json` | becomes rejected, with the fix-it `import c` |
| `litmus-packages/rust-spellings/import-c-keyword.reject.json` | stays rejected, for a missing language; its error text changes |
| `litmus/conservative-extern/extern-enum.reject.prvb` | stays rejected, for a missing `repr`; its error text changes |
| `litmus/conservative-extern/needs-proof.reject.prvb` | stays rejected; its error text, "no nonempty needs block", changes |
| `litmus-packages/fn-entry/extern-cannot-request-root.reject.json` | becomes accepted: an exported function may take `Abort` by value |
| `litmus/trust-abi/extern-fn-call-untrusted.reject.prvb` | becomes accepted: ordinary code may call an `extern fn` value |
| each of the 16 other examples with a C block | the spelling only |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Foreign<T>` and `CStr` in `std::ffi`. Imported structs may have logical fields and parameters and are unsized. `extern fn` pointer types may list borrowed rights. Tied objects use `Current<t>`, `ThreadId` and `Send` of RFC 0134. |
| Contracts, logic and proofs | Contracts on imports speak of a foreign object's logical fields as of any value's. No new form of proof. |
| Ownership and permissions | Loans across the boundary are ordinary loans. `Foreign` is linear. No permission crosses except roots, `Current`, `Suspend` and, to a callback, what the import borrows. |
| Erasure and runtime behavior | Logical fields and rights erase. `Option` and `Result` are converted at a crossing call. Nothing is checked at run time. |
| Modules, compilation and caching | `use` no longer takes a header. A provider's output is cached by the block, the foreign compiler and its inputs (`pkg.build-task.inputs`), so an edit elsewhere builds no foreign code. |
| C interoperability | This RFC. |
| Diagnostics | The old spelling of a C block, and a block without a language, are P0017 with a fix-it. A type that cannot cross is reported at the parameter, with the form that can. |
| Threads and fibers | RFC 0134 has `Current<t>`, `Send` and the threads that Proverb starts, and RFC 0150 says where a call that waits runs when a fiber makes it (`suspend.foreign`). This RFC says which foreign objects and functions are tied to a thread. |
| Trust model and Lean model | One trusted type is added, `Foreign`, and claims that a foreign object is tied to no thread. `assumed.foreign-callers` states the six promises, and `assumed.c-contracts` the frame. Core's check of a foreign entry admits the new forms. |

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

**A wrapper struct for each foreign type in place of `Foreign`.** It needs no new
type and is what the trial did. Each binding repeats it, and the module that
declares the wrapper can forge one with no `trusted` in sight.

**Say nothing about threads, or take one lock.** The first leaves every caller to
find out which Proverb types may share something, which only the compiler knows. The
second, one lock that every generated interface takes, is the easiest to prove. Nothing
runs in parallel then, and a call that waits for a thread which calls Proverb
waits for ever.

**A class of types, as `Send` and `Sync` are.** An earlier draft had one, `AnyThread`,
which the compiler worked out for each type and a declaration could claim. It costs less
to write: nothing at all where it holds. But it says more than is true, since a value
that holds a window can be moved and read anywhere. Every generic function that starts a
thread, and every trait value that reaches one, has to repeat the bound. And it cannot
say what a paused fiber holds, because the frames on its stack have no type, which would
rule it out for the fibers of the study in pull request 177. PyO3 shows both halves: a
token that a function must have to touch Python's objects, and `Send` borrowed as a bound
to keep the token off other threads, which its documentation calls unsound together with
a crate that wraps types to be `Send`. The owner chose `Current` (2026-12-23, 19:18Z).

**`Current` without a class.** The first version of these rules had none. Then nothing says
of a generic function whether a loan of a `Current` may be inside what it is given. So each
function that hands work to other threads has to borrow `&mut Current<t>`, a parallel sort
too, and so do all its callers, and none of them can be used while a window is lent. A
review also found ways round it, through an associated type and through a borrowed result.

**`Current` with `&mut`, or by value.** Neither has a use that a permission declared for the
purpose does not serve better, and each lets code move the right out of its place and
pass it on. An earlier version allowed `&mut` and had a class of types that can be moved.
It forbade much more, such as returning an `Alive<k>`.

**Let the author write everything about threads.** Without the added `t`, a binding
whose author did not think of threads would claim of each object that it can be used
anywhere.

**`&mut Globals` for a library that must be alone.** A callback that a library keeps and
calls from its own thread is lent `&Globals` there, whatever the rest of the program has.
So a root can give leave and never exclusion.

**Only borrowed roots for exported functions**, which was the rule until 2026-12-25. A
library that keeps threads or grows a pool after the call would need an import that hands
it a root, with a trusted claim in each such library.

**A mark for foreign types that change behind `&`.** `shared struct regex;` would
make the author say that `&` does not mean read-only. It would add a word to most C++
and Rust bindings, and no proof would use it. The mark can be added later.

**C strings as `[u8]` with a proof**, which was the design until now. See
[borrowed memory](#borrowed-memory-foreignborrow): it covers imports only.

**End foreign objects automatically.** `Foreign` could run a named function when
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

I1 to I15 are in [the issue](../../issues/foreign-boundary.md). The owner has answered
them all. None waits.

**What has been run.** The Lean model and the compiler have the chapter built, on a branch that
stays apart until this RFC is accepted: steps 1, 2 and 5 of the build below, and 3, 4 and 6 in
part. 96 of the 145 examples give the result that they should there. The others wait for work
that is not done:

| Examples | What they wait for |
|---|---|
| 40 | `Send`, `std::thread`, `Current<t>` and `Suspend` of RFCs 0134 and 0150, and `needs` on an `extern fn` pointer |
| 5 | `kind`, `search` and two providers in `[native]` |
| 2 | `c".."` literals |
| 2 | floats across the boundary |

C programs call and are called by the built forms on all three backends. Parts of 15
of LevelDB's 38 source files run in Proverb with this compiler and no patch. They own memory, hold
C++ objects, and are held by C++ classes. LevelDB's own tests pass, and 100,000 rounds of random
input give what the original gives.

**What reviews found.** Two reviews in fresh sessions read the chapter for C. The first
reported 20 findings, 7 of them serious, and the second, on the rules changed in answer
to it, 12, 6 of them serious. The serious ones were ways to prove something false by
exchanging, comparing or rebuilding foreign objects; promises that left out `Box`,
borrowed results and signal handlers; and pointers that one object keeps to another.
Three more reviews then read the RFC for C++, for Rust and for Lean, each with real
libraries at hand. All three found that it was wrong about threads and about changes
behind `&`, and that providers add things to trust. C++ also showed that a borrowed
result could cover too much, and Rust that a callback needs the permissions agreed
for it on 2026-12-10. The text and the examples answer these. A sixth
review read only what had changed and reported 15 findings, 6 of them serious: `&mut` to
an object with a second owner, `&mut` results out of something lent with `&`, and four
ways past the thread rule, through a pointer, a sealed permission, a context that holds
`Globals`, and a `static mut` given back on another thread. A seventh read only the
answers to these and found 8 gaps in them, 5 serious, such as two objects that share a
part without being one object.

Then `Current<t>` took the place of a class of types that are good for any thread, and three
more reviews read the new rules on threads. The first reported 18 findings, 4 of them ways
to use something on two threads at once: a function that returns on another thread than
it was called on, `&mut Globals`, a borrowed result that carries a loan beyond the call,
and an associated type that stands for a `Current`. The second read the answers and reported
12, one of them such a way, the hidden type of a trait value. It tried the permissions of
the standard library one by one and found no other. A third read the class in the form
that it has here, and found no checked program that breaks it. Its 10 findings were about
declarations and clarity. The most serious was that the compiler added a `Current` to the
callbacks of a declaration, where it is a promise that nobody made. The answers to these
were checked by their author only.

An eleventh review read what changed after that, when RFCs 0134, 0135 and 0150 were accepted. It
reported 13 findings, 3 of them serious: `Rc` lacks `Send` there too, and could reach two threads
through an object that foreign code holds; a marked type parameter in a permission did the same;
and nothing said how long a function pointer from foreign code can be called. `foreign.thread.send`,
`foreign.callback` and `foreign.caller` answer them.

A twelfth read only those answers and reported 10 findings, 2 of them serious: a function pointer
that an import returns, and a value without `Send` that an import returns on another thread than it
was given on. Both were promises missing from `foreign.frame`, and it has them now. The rules on
threads and on several owners are the newest part of this RFC and the part most
worth a proof in Lean when it is built.

**What does not fit yet.** Each of these can be added without changing a rule here:

- An exported function that keeps, in one object, a pointer to another, or that takes
  foreign objects which are connected. At least 18 classes of LevelDB hold pointers to
  what they do not own, so the C++ RFC has to say how. It is the most important item for
  moving C++ code bit by bit.
- A `&mut` result that comes out of a permission can be read and written, but not passed
  to a function that needs the same permission, because the result holds it.
- A foreign object that keeps a pointer into Proverb's memory, as Rust's
  `Regex::find_iter` does. It needs `Ref<k, T>` to cross. About 13% of the functions
  of the Rust crates that were read return a borrow, though not all of this kind.
- An imported function that returns a slice, or an `Option` or `Result` that is not one nullable
  pointer. Its header has a struct of its own for that, or a pointer and an output parameter, and
  the binding turns either into the Proverb type. A provider for C++ or Rust, which generates the
  C side, can use the structs of `foreign.names`.
- A type parameter in the result of an import, as in `HashMap::remove`.
- A context whose type lacks `Send`, such as one that holds an `Rc`, for a callback that runs on
  the thread of its window. The type parameter would need the mark `?Send`, which is safe where
  the import and the callback borrow the `Current` of one thread. An `Arc` in place of the `Rc` crosses.
- A function pointer that an exported function uses only during the call, such as one that
  Python's `ctypes` makes and frees. Its type would need a lifetime, as a `Ref` has.
- A callback that a library calls on a thread of its own and that needs the `Current` of
  that thread, as one does that opens a window there. Its pointer type would have to name
  a thread that is known only at the call.
- Getting back to an object of a thread where nothing says any more which thread it is,
  as in a callback without a context. `std::thread` can later have a key for the thread
  that runs, and two equal keys then prove that two threads are one.
- A right that the host of a program has when it calls, such as that Python's global lock
  is held or that a graphics context is current. A foreign caller gives only roots and the
  `Current`. For now such a right is the result of an imported function that asks for it, as
  `PyGILState_Ensure` does. The functions that use it also borrow `&Current<t>`, since the
  right itself is `Send`.
- Work that one call starts, that borrows from its caller, and that another call joins.
- What a library keeps for each thread and overwrites, such as the text that `dlerror`
  returns. No function can lend it, since the next call on the thread changes it. The
  binding copies it out, or declares a permission for it.
- A borrowed result that may be missing, as in `getenv`, since no value of Proverb is
  an optional borrow.

**Proofs through `Foreign`.** The build answers this. With `value()` as the model of the
object, and the step of RFC 0141 that gives equal fields from equal structs, `_` proves
`final!(v).value().len === v.value().len + 2` for a function that calls
`list_push(&mut v.get_mut(), x)` twice. If `value()` gave a snapshot, it would not, since
nothing connects the fields of an object's snapshot to those of its model. That is why
`Foreign` differs here from `Box`.

The build, in order:

1. The `import c` spelling, with every block in the repository rewritten in
   the same change.
2. Plain values, borrowed parameters and roots in defined
   `extern fn`s, in the Lean model's foreign entry first. The LevelDB port
   then builds without a patch.
3. Borrowed parameters in imports, foreign objects, `Foreign` and `Current`. The
   compiler first has to reject such an object by value
   ([issue](../../issues/imported-opaque-struct-by-value.md)).
   A parameter that borrows a foreign object gets none of the attributes that the
   LLVM backend gives other borrows (`noalias`, `readonly`, `writable`,
   `dereferenceable`), since C may write to the object behind `&`
   (`foreign.frame.shared`).
4. `extern enum`, `Option` and `Result`, after RFC 0111's layouts, and `CStr`.
5. Callbacks. Generic ones depend on RFC 0062.
6. The trust list and `[native]`.

Verification: each accepted example is compiled as a library, called from a C
program and run with the C compiler's sanitizers, on every backend. Each
generated header is compiled as C11 and as C++17, with GCC and with Clang. The seven
ports of the trial are rebuilt without a patch.

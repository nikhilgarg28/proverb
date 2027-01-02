# 115. Proposed: one boundary for every other language (RFC 0115)

**Every rule in this chapter is from
[RFC 0115](../design/rfcs/0115-foreign-boundary.md), which the owner accepted on
2026-12-29. They are being built.** When they are, these rules join chapter 11, `mod.import`
joins chapter 16 and `pkg.native.link` chapter 17, and the amendments at the end
are made. They follow the options that the owner chose on
[foreign-boundary](../issues/foreign-boundary.md).

A function **crosses** if it is a function declared in an `import` block, a
defined `extern fn`, or a function called through an `extern fn` pointer. The
rules say which types the signature of such a function may have, what each is in
C, and what is trusted.

## Naming foreign code

r[mod.import]
`import <language> <source> { .. }` declares functions, types and constants of
another language. `<language>` is the name of a provider, a part of the compiler
for that language. This specification defines one, `c`, whose source is a header
in quotes: `import c "header.h" { .. }` ([trust.import](11-trust-and-c.md)). An
`import` takes no visibility. `use` names Proverb modules and declarations only.

```proverb
import c "stdlib.h" {
    trusted "C standard: the absolute value; the least i32 has none"
    fn abs(x: i32) -> (r: i32) needs(@(x > -2147483648)) gives(@(r >= 0));
}
```

r[mod.import.language]
The language is always written. An `import` without one is an error that suggests
`import c` when a string follows. A name that is no provider of this compiler is
an error that lists those there are. The name of a provider is an ordinary name
everywhere else.

## Plain values

r[foreign.value]
A **plain value** is a value of one of these types. It crosses by value, as a
parameter or a result.

| Type | In C |
|---|---|
| `u8` to `u64`, `i8` to `i64`, `f32`, `f64` | `uint8_t` to `uint64_t`, `int8_t` to `int64_t`, `float`, `double`; in an import, a name of `trust.import.types` stands for its C type |
| `usize`, `isize` | `size_t`, `ptrdiff_t` |
| `bool`, `char` | `bool`, `uint32_t` |
| `Ptr<T>`, `Option<Ptr<T>>` | a pointer that is not null; one that may be. It points to `T`'s C type, or to `void` if `T` has none |
| `extern fn(..) -> R`, `Option<extern fn(..) -> R>` | a function pointer that is not null; one that may be |
| an `extern struct`, or an imported struct declared with its fields (`foreign.value.struct`) | that struct |
| an `extern enum` (`foreign.value.enum`) | its tag, or a struct |

`()` is a result only, C's `void`. No other type is a plain value: not a 128-bit
integer, `f16`, an array, a union, a struct with no fields, or a type with a
logical part.

r[foreign.value.struct]
An `extern struct` is `Copy` and `Discard` and has at least one field, and the
type of each field is that of a plain value. An imported struct declared with its
fields is a plain value under the same conditions, except that a field may also be
an array of plain values, since the layout is compared with the header's. One that
does not meet them crosses only as what a `Ptr` points to.

r[foreign.value.enum]
An `extern enum` names the integer type of its tag with `repr` and is `Copy`. It
writes `#[repr(u8)]` if no variant has a payload, and otherwise `#[repr(C, u8)]`, with
any integer type that `layout.repr.tag` allows in the place of `u8`. That fixes its
layout (`layout.repr`, RFC 0111). The payloads of its variants are plain values. An `extern enum` without `repr` is an error, and so is
an `extern union`. A tag that names no variant is not a value of the type. So a C
enum that holds flags, or that a later version of its library may extend, is declared
as its integer type.

r[foreign.value.phantom]
A parameter of a crossing function whose declared type is `Phantom` is an error,
whatever its mode. It would have no counterpart in C, so nothing would show that
the caller has to provide it. A right is written in the `needs` block
(`foreign.roots`). A logical parameter in angle brackets, which an import may
have, is no parameter in this sense.

## Borrowed memory

r[foreign.borrow]
A parameter of a crossing function may be a borrow of these forms.

| Parameter | In C |
|---|---|
| `x: &T`, `x: &mut T` | `const T *x`, `T *x` |
| `x: &[T]`, `x: &mut [T]` | `const T *x, size_t x_len`; `T *x, size_t x_len` |
| `x: &str` | `const char *x, size_t x_len` |
| `x: &CStr` | `const char *x` (`foreign.borrow.text`) |

`T` is a plain value. Behind `&` and `&mut`, though not in a slice, it may also be
an object (`foreign.object`), or a type parameter where `foreign.callback` allows
one. The length of a slice is its number of elements. A
borrow crosses as an address also where a call between Proverb functions would
pass the value itself. The loan lasts for the call, and for as long as a result
borrowed from it is in use (`fn.accessor`).

r[foreign.borrow.empty]
Foreign code may pass any pointer, null included, with length 0; the slice is
empty. For an empty slice Proverb passes a pointer that is not null and that
nothing may be read or written through.

r[foreign.borrow.text]
`std::ffi::CStr` is text as C writes it: bytes that end with the first zero byte. They
need not be UTF-8. It has no known size, so it stands only where
`foreign.object.foreign` lets a foreign object stand, but its bytes do not change while
it is lent, and it is tied to no thread (`foreign.thread.object`). It crosses only
behind `&`, as a parameter or a result, as one pointer to its first byte that is not
null. A literal `c".."` (`text.lit.c`) may be written where a `&CStr` is expected.
Text that may be missing, or that somebody has to free, has no form here.

```proverb
impl CStr {
    pub logic fn bytes(self: Snap<Self>) -> Snap<[u8]>;      // with the zero
    pub fn from_bytes(b: &[u8]) -> (s: &CStr)
        needs(@(c_string(b))) gives(@(s.bytes() === snap!(b)));
    pub fn to_bytes(&self) -> (b: &[u8])                     // counts them
        gives(@(c_string(b)), @(snap!(b) === self.bytes()));
}
```

r[foreign.borrow.result]
A crossing function may return a borrow. `-> &T`, `-> &mut T` and `-> &CStr` are one
pointer that is not null. `-> &[T]`, `-> &mut [T]` and `-> &str` are a struct of the
pointer and the length, in this order. The generated header declares that struct
(`foreign.names`), so only a defined `extern fn` returns one. In the declaration of an imported
function such a result is an error, also in the type of a callback: no struct of its header is
known to be this one. No `extern fn` pointer type returns a borrow, as no `fn` pointer does
(`fn.pointer`).

A defined `extern fn` returns one under the rules of any accessor (`fn.accessor`). A
declaration has no body to check, so its signature decides:

- A `&mut` result needs a parameter lent with `&mut`, or a permission borrowed so in
  the `needs` block. Without one the declaration is an error.
- A `&mut` result covers a part of what was lent with `&mut`, or of what a permission
  borrowed so stands for, and nothing else. A `&` result covers a part of anything that
  was lent, or that a borrowed permission stands for. So a function from a node to its parent is not
  `fn parent(n: &mut node) -> &mut node`: the parent is no part of the node, and
  another borrow may have it.
- A `&` result where nothing is borrowed covers what lives as long as the program and
  never changes.

r[foreign.borrow.header]
The comparison of a declaration with its header (`trust.import.check`) makes
these allowances for a parameter or result that is a borrow, a `Box` or a `Foreign`,
and no others:

- For what is lent with `&`, the header may leave out `const`. The declaration
  then asserts that the function does not write through the pointer, apart from what
  `foreign.frame.shared` allows.
- A borrow of one value or object, a `Box` and a `Foreign` match a pointer to `void`.
- `&[u8]`, `&mut [u8]` and `&str` match a pointer to `void` or to any character
  type. `&CStr` matches a pointer to any character type.

The parameter of a slice's length must be a `size_t`.

## Objects

r[foreign.object]
An **object** is something that only one side of the boundary can look inside. It
crosses behind a pointer and never by value.

A **foreign object** has a struct type that an import block declares with no
fields, or with logical fields only. The type may have logical parameters, as
`struct stmt<id: Nat>;` does, for what never changes while an object lives. C sees
neither. A **Proverb object** has the type of a struct
or enum that Proverb code declares, and that is neither a plain value nor
`Phantom`. For a Proverb object, C sees `struct Name`, declared and never defined;
nothing is promised about its layout. In the signature of an imported function, or
of one that is exported by name, the type of a Proverb object has no parameters but
logical ones of the type `ThreadId` (`foreign.thread.current`). It needs a name in C, which
leaves these out.

r[foreign.object.foreign]
The type of a foreign object has no known size. It may stand behind `&` and
`&mut`, and as the argument of `Ptr`, `Foreign` and `Snap`, and nowhere else: not as
the type of a parameter by value, a local or a field. No expression builds a
foreign object, its snapshot or its model, and none is moved, copied or exchanged
with another. An implementation assumes nothing about its bytes, not even that they
stay the same while it is lent with `&` (`foreign.frame.shared`).

A type parameter stands for one only in the declarations, implementations and
members of `Ptr`, `Foreign` and `Snap` in the standard library. To give one to any other
type parameter, written or inferred, is an error, and so is a trait implementation
for one. Outside `std::ffi`, no type parameter is the argument of `Foreign`.

r[foreign.object.fields]
The logical fields of a foreign object say what contracts may speak of. They have
no counterpart in C, and the header check passes over them. A struct with logical
and other fields in one import is an error.

- A logical field is data. Its type is `Int`, `Nat`, the snapshot type of a plain
  value, a collection of `std::logical` of such types, or a tuple of such types or a
  struct or enum declared `Logical` with fields of such types and at least one
  variant. A function type, a proof and a permission are errors at any depth.
- Proverb code reads the fields in logical code and changes none. One that is
  assigned, moved out or borrowed with `&mut` is an error.
- The fields are not all there is to the object. That two objects agree in every
  declared field proves neither their snapshots nor their models equal, and no
  pattern takes a foreign object, its snapshot or its model apart.
- A call that borrows the object with `&mut` may change every field, and what the
  declaration gives is all that is known afterwards. No other call changes one.

```proverb
import c "list.h" {
    pub struct list { pub len: Nat }

    trusted "adds x at the end"
    fn list_push(v: &mut list, x: i32) gives(@(final!(v).len === v.len + 1));
    trusted "the number of items"
    fn list_len(v: &list) -> (n: usize) gives(@(n === v.len));
}
```

r[foreign.own]
`std::ffi::Foreign<T>` is the right to use one object that foreign code made and the duty
to have foreign code end it. `T` is a struct type that an import declares, with its fields or as a foreign
object. A `Foreign` is not `Discard`, and its fields are private to `std::ffi`, which
has no function that makes or ends one. So one comes only from foreign code, as the
result of a trusted declaration or as an argument of a defined `extern fn`, and is
given up only to foreign code. A declaration that ends a `Foreign<T>` asserts that it
can end every `Foreign` of this `T`, whichever function made it.

```proverb
impl<T> Foreign<T> {
    pub logic fn value(self: ModelOf<Self>) -> ModelOf<T>;
    pub fn get(&self) -> (e: &T) gives(@(e === self.value()));
    pub fn get_mut(&mut self) -> (e: &mut T)
        gives(@(e === self.value()), @(final!(self).value() === final!(e)));
}
```

`value()` is the model of the object, so `v.value().len` is the `len` that a contract
names on a borrow `&list` from `v.get()`. The model of a `Foreign` is that of its object.

r[foreign.own.cross]
`Foreign<T>` and `Box<T, A>` cross as one pointer that is not null, and `Option` of
either as one pointer, null for `None`, as parameters and as results. Passing one
gives it up. `T` of a crossing `Box` is an object or a plain value of Proverb, or
a type parameter where `foreign.callback` allows one. `A` is any allocator, since only
Proverb code frees the box. A function that takes a `Box` back from foreign code is
written and exported like any other; none is generated.

## Results that may fail

r[foreign.result]
A crossing function may return `Option<T>` or `Result<T, E>`, where `T` and `E` are
`()`, a plain value, `Box`, `Foreign`, or again such an `Option` or `Result`. Where
`Option<T>` is not itself one nullable pointer (`foreign.value`,
`foreign.own.cross`), C sees a struct: a `uint8_t tag`, which is the variant's
position in its declaration, then a union with one member for each payload that is
not `()`. So `Some` and `Ok` are 0, and `None` and `Err` are 1. The members are
`some`, `ok` and `err`. Without such a payload there is no union. The generated header declares
the struct (`foreign.names`), so in the declaration of an imported function a result that needs one
is an error, also in the type of a callback. Such a function returns a struct or an enum of its header, or one nullable pointer.

The value is converted at the call. Nothing is promised about how `Option` and
`Result` lie in memory otherwise, so in a crossing signature they stand nowhere
else: not in an `extern` type, nor behind a borrow, nor, unless it is one nullable
pointer, as a parameter.

r[foreign.result.right]
A trusted declaration may return a right beside a value, in a tuple. A part of a
result that is `Phantom` has no counterpart in C, and a tuple with exactly one
other part crosses as that part: `Option<(p: Ptr<u8>, block: Fresh<..>)>` is one
pointer that may be null. In the signature of a defined `extern fn` such a tuple is
an error, because foreign code cannot hold a right.

## Callbacks

r[foreign.callback]
An imported function may have type parameters. Each stands only behind `&`, `&mut`
or as the argument of `Box`, in the function's parameters and in those of its
`extern fn` pointer types, and has no bound but `?Discard`. C sees `void *`, or
`const void *` for `&`. The argument for one is any type but that of a foreign
object. It crosses as an address also when the type is `Phantom`; that address is
not null, and nothing may be read or written through it.

C sees nothing of a permission or a logical type. A type parameter that only such
types name, as in `fn pool_put<S: Charter, l: Asset<S>, x: S>() needs(s: Share<S, l, x>)`,
may stand anywhere in them and have any bound, but not the mark `?Send`.

```proverb
import c "sort.h" {
    trusted "calls less with ctx and two items of the array, and only during the call"
    fn sort_by<C>(items: &mut [u32], ctx: &mut C,
                  less: extern fn(&mut C, &u32, &u32) -> bool);
}
```

A context passed by borrow is lent for the call. One that foreign code keeps is
passed as a `Box<C, A>`, and comes back as one to a callback that ends it.

r[foreign.callback.generic]
A defined `extern fn` that is not exported by name may have type parameters, with
bounds. In its signature each stands where `foreign.callback` allows one. Its
address is taken with every parameter determined, and each choice of them is
compiled separately, in every build mode. So a choice mentions a type parameter of the
code around it only if that is bounded `Closed` ([gen.any.closed](23-trait-values.md)). An unrestricted `pub extern fn` with a
type parameter is an error.

r[foreign.callback.type]
Each `extern fn` pointer type has one C type. Its parameters and result are what
the tables above say, except that a borrow of one value or object, a `Box` and a
`Foreign`, also in an `Option`, are `void *` there, or `const void *` for `&`, whatever
they point to. So the
C type does not depend on what a type parameter stands for.

Where the header gives a function pointer another C type, `foreign.borrow.header`
applies to its parameters, and there `void` also matches a pointer to anything. The
argument is then the name of a function, `Some` of one, or `None`, and C receives the
address of a function that has the header's type. Any other argument is an error, and
so is such a difference in a result or in the field of a struct.

r[foreign.callback.pointer]
An `extern fn` pointer type may have a `needs` block. It lists roots, as
`foreign.roots` allows, and sealed permissions (`perm.struct`) borrowed with `&` or
`&mut`: `extern fn(&mut C) needs(&Abort, &mut Loop<id>)`. Their indices are written
with the logical parameters of the declaration around the type. Where such a type is
expected, the name of a function gives its address under the conditions of
`fn.pointer.from`, except that the function may need the listed rights, and nothing
else. A call through such a pointer passes the entries as `fn.pointer.call` says. After the result type of a function, a `needs` block is the function's; a
pointer type there that has one of its own is in parentheses.

## Rights

r[foreign.roots]
The `needs` block of a defined `extern fn` may list roots ([perm.root](18-proposed-fungible-contracts.md)),
each at most once, borrowed with `&` or by value. When foreign code calls the
function, a shared borrow of each root listed with `&` exists for the length of the call,
and each root listed by value is a new one, which belongs to that call. The function may
keep it after it returns, as for a thread that it starts. A
call from Proverb code is an ordinary call and discharges the block as any does.
The block may also borrow the `Current` of the thread that runs the call, with `&`
(`foreign.thread.current`), and `Suspend` with `&mut` (`perm.suspend`). A root by `&mut`, any
other permission, and a proof are errors.

A function that is exported by name may have logical parameters
of the type `ThreadId`, in angle brackets, and no others. Each occurs in the type of a
parameter or in that `Current`, so that a call says which thread it is.

The generated header says of a function that takes a root by value that the program may
do what the root authorizes also after the call.

A function that is not exported by name may also borrow sealed permissions, and may
have logical parameters for their indices. Foreign code calls such
a function only through a pointer whose type lists them (`foreign.callback.pointer`).

r[foreign.roots.import]
A Proverb function that an imported function calls, through a pointer or by name,
counts as part of what the imported function does. So a trusted declaration
lists every root that such a function needs ([trust.import.roots](18-proposed-fungible-contracts.md)),
by value if the function takes it by value, or borrows it and may run after the import has
returned, unless the import that then runs it lists the root;
the `Current` of its thread if one needs it there, and `&mut Suspend` if one lists it. Once there is
a root `Host` (RFC 0019, not accepted yet), it lists `&Host` for what it does by itself
(`trust.import.roots.direct`), not for what such a function does.
It is an error if the type of a parameter lists a root, as
`f: extern fn(&u32) needs(&Abort)` does, at any depth, that the declaration does not
list in that mode or by value. It may list another permission. If the declaration has that in its own `needs`
block, in that mode or a stronger one, the function may call the pointer. If not, it does
not call it, but may keep it for an imported function that has the permission, or for a call
from none that `foreign.thread.other` allows. (The loop
is tied to a thread, which only `timer_start` has to name, for its callback,
`foreign.thread.object`.)

```proverb
import c "loop.h" {
    pub struct event_loop<id: Nat>;
    pub struct timer<id: Nat>;

    trusted "keeps ctx, and calls due with it and the timer from loop_run"
    fn timer_start<id: Nat, t: ThreadId, C>(
        of: &timer<id, t>, ctx: Box<C, Malloc>,
        due: extern fn(&mut C, &timer<id, t>) needs(&mut Timers<id>, &Current<t>),
    ) needs(&mut Timers<id>, &Current<t>);
    trusted "the timer is not due any more"
    fn timer_stop<id: Nat>(t: &timer<id>) needs(&mut Timers<id>);
    trusted "calls what is due, one after the other"
    fn loop_run<id: Nat>(l: &mut event_loop<id>) needs(&mut Timers<id>);
}

extern fn tick<id: Nat, t: ThreadId>(c: &mut Count, of: &timer<id, t>)
    needs(&mut Timers<id>, &Current<t>)
{
    if c.left == 0 { timer_stop(&of); } else { c.left = c.left - 1; }
}
```

## Threads

r[foreign.thread]
Proverb code runs on threads that it starts itself (`thread.start`) and on those of the code around
it. What code
has with `&`, a value or a right, may be in use on other threads at the same time. What
it has with `&mut` or by value is in use nowhere else, except that a root never excludes
anyone: others may have the same one. Checked code is safe under this on whatever thread
it runs. It writes nothing through `&`, and a change of memory takes the whole right to it.

A trusted function, imported or not, asserts as much of itself. It may be called on any
thread, and at the same time as every other function, itself included, unless one of the
two calls has with `&mut` or by value some memory, an object or a permission that the
other has too. A number is none of these, whatever it stands for in the library. A
function for which that is false asks for more:

- with `&mut`, for what it must have alone, such as an object that it changes without a
  guard, or a permission for what its library keeps in its globals without one
  (`trust.import.state`);
- for the `Current` of a thread, if it has to run on that one.

r[foreign.thread.current]
[`Current<t>`](134-proposed-threads.md) (`thread.current`) is the right to do what has to be done
on thread `t`. A defined `extern fn` borrows that of the thread that runs the call, and C sees
nothing of it: foreign code promises to be on that thread (`foreign.caller`). So a function that
only holds or reads an object which is tied to a thread runs anywhere, and one that uses what is
tied borrows the `Current`.

```proverb
use std::ffi::Foreign;
use std::thread::{Current, ThreadId};

import c "window.h" {
    pub struct window;                       // tied to its thread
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

r[foreign.thread.send]
A type that lacks `Send` (`types.class.send`), such as `Rc<T>` and what holds one, has nothing
that keeps two threads apart. So such a type stands in the signature of a crossing function, as
the type of a parameter or a result, behind a borrow or a pointer, or in a permission, only if the
function borrows the `Current` of a thread. An `extern fn` pointer type counts as a function of
its own. What has the type then stays on that thread: foreign code passes it only to calls, and
returns it only from calls, on the thread on which it got it. `Current` and `Suspend` themselves are the exceptions, and stand where
`foreign.roots` allows them.

```proverb
use std::rc::Rc;
use std::thread::{Current, ThreadId};

pub struct Doc { parts: Rc<u32>, count: u32 }

pub extern fn doc_parts<t: ThreadId>(d: &Doc) -> u32 needs(&Current<t>) { d.count }
```

r[foreign.thread.other]
An imported function may call Proverb functions on other threads, with what it was given
and, while it or a borrowed result of it has the loan, with what it was lent. It passes there
nothing whose type lacks `Send`, and no `Current` but that of the thread that runs the call.

A call that comes from no imported function, as one of a kept callback may, passes no
permission but the roots that the pointer type lists, the `Current` of the thread that
runs it and, if that thread may wait, a `Suspend`.

```proverb
import c "pool.h" {
    trusted "calls work with ctx and each number below n, on several threads at once, and waits until all are done"
    fn pool_run<C: ?Discard>(n: u32, ctx: &C, work: extern fn(&C, u32)) needs(&mut Suspend);

    trusted "the same, for work that uses what the caller has lent for k"
    fn pool_scope<k: Lifetime, C: ?Discard>(
        n: u32, ctx: &C, work: extern fn(&C, u32) needs(&Alive<k>),
    ) needs(&Alive<k>, &mut Suspend);
}
```

r[foreign.thread.object]
A foreign object is **tied to its thread**, unless `trusted "reason"` stands before its
struct in the import. The functions of a tied one run on that thread, except those that say
otherwise. `trusted` claims that the functions declared for the struct keep to
`foreign.thread` with what each of them asks for, so that an object of it may be made on
one thread and used and ended on others.

```proverb
import c "expat.h" {
    pub trusted "a parser keeps all its state in itself"
    struct XML_ParserStruct { pub done: Bool }
}
```

The type of a tied object has a last logical parameter of the type `ThreadId` that its
declaration does not list, as in `window<t>`. So has a struct of the block with a field in
whose type such a type occurs. An imported function whose signature has a type with such a
parameter does one of two things:

- It lists a logical parameter of the type `ThreadId`. Then it writes the argument of each
  such type, and nothing is added. Its `needs` block says whether it has to run on that
  thread.
- It lists none, and leaves the arguments out. Then it gets a last logical parameter of
  the type `ThreadId`, which has no name, as the argument of each such type. `&Current<..>`
  of it is added as the last entry of the function's `needs` block.

Nothing is added to a function pointer type, since a library may call a callback on a
thread of its own. A declaration whose callback runs on the thread of the object lists
that thread and says so.

A struct that is not a foreign object may do the first of the two as well, and has to if
one of its fields is a function pointer that needs a `Current`. A foreign object may list a
`ThreadId` only if it is `trusted`. Each `ThreadId` that an imported function lists occurs
in the type of a parameter, outside every function pointer type, or in the `Current` that the
function borrows. Otherwise the caller could choose any thread for it.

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

A struct that an import declares with the fields it has in C, and without such a
parameter, is data and tied to no thread. `Foreign` of one is an error unless `trusted` stands
before the struct. `trusted` before a struct outside an import is an error.

## Names in C

r[foreign.names]
The generated C header gives a name to what has none of its own in C:

| In Proverb | In C |
|---|---|
| the result `Option<T>`, `Result<T, E>` | `Option_T`, `Result_T_E` |
| the result `&[T]`, `&mut [T]`, `&str` | `Slice_T`, `SliceMut_T`, `Str`, with the members `ptr` and `len` |
| the variant `V` of an `extern enum E` | the constant `E_V` |
| the payload of the variant `FarAway` of an `extern enum` | the member `far_away`, beside the member `tag`; if there are several values, a struct with the members `_0`, `_1`, .. |
| the length of a slice `x` | the parameter `x_len` |

In such a name, a scalar, a struct and an enum stand by their own name, `()` by
`unit`, `Ptr<T>`, `Box<T, A>` and `Foreign<T>` by `Ptr_T`, `Box_T` and `Foreign_T`, `&T` and
`&mut T` by `Ref_T` and `RefMut_T`, a slice, a text, an `Option` and a `Result` by the
names above, and a function pointer by `Fn` and the names of its parameters and
result. What a pointer points to stands by `void` where it has no C type. A parameter whose name
is a reserved word of C or is taken gets an underscore at its end. A type has its own
name in C, or the one that its declaration gives, as a function has
(`trust.abi.export`). A struct whose
name contains built-in types only is defined under a guard, so the headers of two
packages may both define it. One C name for two things in one header is an error.

## What is trusted

r[foreign.caller]
A caller outside checked code is not checked, and nothing is inserted to check it.
When it calls a defined `extern fn`, by name or through a pointer, it promises:

1. **Values.** Each argument is a value of its type: a pointer that may not be
   null is not null, a `bool` is 0 or 1, a tag names a variant, a `char` is one,
   a `&str` is UTF-8, and a `&CStr` ends with a zero byte. A function pointer is that of a function with its C type,
   which behaves as `foreign.frame` says and lists what `foreign.roots.import` asks of an import.
   It can be called until the program ends, since its type does not say how long Proverb code
   keeps it. So one that is made at run time and freed again, or that belongs to a library which
   is unloaded, is not such a function.
2. **Borrowed memory.** What a borrow or a slice covers is live and aligned and
   holds initialised values of its type, also where it is lent to be overwritten.
   While the loan lasts, and apart from what `foreign.frame.shared` allows a library,
   nothing writes to what is lent with `&`, and nothing but this call reads or writes
   what is lent with `&mut`. Two arguments do not overlap
   if one of them is lent with `&mut`. The caller uses a borrowed result only while
   it keeps the loan, and leaves a value of the type in what a `&mut` result covers.
3. **Objects.** A pointer to an object points to a live object of that type: a
   Proverb object that Proverb gave out, or a foreign one from its library. A
   pointer passed as a `Box` was given out as one and has not been given back since.
   An object passed as a `Foreign` has no other owner but those that
   `foreign.frame.shared` allows. A `Box`, and a `Foreign` with no other owner, overlaps no
   other argument. The caller does not use what it passed as either afterwards.
4. **Rights.** The program may do what the listed roots authorize, during the call and,
   for a root by value, at any time after it. If the function lists `&mut Suspend`, the
   thread may wait, and if the call comes from an imported function, that one lists it too. Any
   other sealed permission except a `Current` is one that the import from which the call comes has in its `needs`
   block, with the same arguments. So a kept callback is not called after an index in
   its permission has changed. While the call has a permission with `&mut`, nothing else
   uses what it stands for, and no other argument covers a part of that. An argument may
   be an object to which the permission belongs, if every function that ends such an
   object asks for the permission by value. It counts as one with several owners
   (`foreign.frame.shared`), since what stands for a type parameter may own it too.
5. **Threads.** Promises 2 to 4 hold against every thread, and what another thread did
   to the memory, the object or what a right stands for is complete and visible before
   the call. A call stays on one thread until it returns. A logical parameter `t` of the
   type `ThreadId` is one thread for the whole call. It is the one that runs the call if
   the function borrows `Current<t>`, and each object whose type has `t` was given out for
   it. An object whose type lacks `Send` was given out on the thread that runs the call. What interrupts a thread, as a signal handler does, calls no Proverb function.
   Nothing ends a thread while a Proverb function runs on it, as `pthread_cancel` does.
6. **The process.** The library stays loaded while a Proverb function runs, while a thread
   runs that one started, and until each thread that has called one has ended. A child
   process that `fork` made calls no Proverb function before it runs another program.

The signature says which of these a function asks for, and nothing else in the
source does. A function whose parameters are integers, floats, `bool` and
structs of these, and which has no `needs` block, asks only for
what promises 5 and 6 say of the thread that runs it and of the process. No `needs` proof can be asked of a foreign caller: a function
that depends on a condition tests it, or returns an error.

r[foreign.frame]
A trusted declaration of an imported function asserts its contract and this frame,
whatever its signature is. The function:

- writes to what it is lent only where it is lent with `&mut`, apart from what
  `foreign.frame.shared` allows, and neither reads nor writes inside a Proverb object
  or a type parameter, whose layout it cannot know;
- touches nothing else for which Proverb code holds a right, except what a
  permission in its `needs` block stands for, as that permission allows, and except
  by calling Proverb functions. What its library keeps for itself, `errno` and the C
  heap are not such things, unless a declaration makes them so
  (`trust.import.state`), and neither is what `foreign.frame.shared` lets a library
  change;
- leaves a value of the type in all that it is lent with `&mut`, and returns a
  value of its result type, so an object with the declared fields exists. What it
  returns or passes on as a `Box` was given to it as one and has no other owner, and
  what it returns or passes on as a `Foreign` has none but those that
  `foreign.frame.shared` allows. Where the type of an object has a thread as an argument,
  the object is one that can be used there. Where its type lacks `Send`, foreign code got the
  object on the thread that runs the call. A function pointer that it returns, or leaves where
  Proverb code can read it, is one that `foreign.caller` 1 describes;
- waits for nothing, such as a lock, a time or input, unless its `needs` block lists
  `&mut Suspend`, with what follows for the types it names (`suspend.foreign`), and waits
  for something that may be held by code which waits itself, as a lock may be, only if that lists
  `&Deadlock` too (`perm.root.deadlock`). A lock that a
  function holds briefly, and never while it waits, is not waiting: `malloc` may take its own;
- keeps no pointer into what it is lent after it returns, except in a borrowed
  result or as `foreign.frame.kept` allows. What a borrowed result covers is live,
  and nothing changes it while the result is in use;
- keeps to `foreign.thread`: unless it borrows a `Current`, it may be called on any thread,
  and at the same time as any other call that has nothing which one of the two must have
  alone. So a function borrows the `Current` if its result or effect depends on which
  thread calls it: it reads what an earlier call left in `errno`, uses a handle that
  its library keeps for each thread, or belongs to the thread of a window;
- calls Proverb functions as `foreign.caller` says, and on another thread as
  `foreign.thread.other` says;
- returns, on the thread that called it, or ends the process and has `Abort`, borrowed or by
  value. It does
  not unwind into
  Proverb code, and no jump skips a Proverb function.

A foreign object is everything that its library reaches through the pointer to it,
except other objects: one to which it keeps a pointer under `foreign.frame.kept`, and
one of which it is a part, as a node is of its parent. Whatever
the function leaves behind when it returns, such as a thread, a signal handler or a
stored callback, is bound by the same list. So is code of a linked library that no
declaration names, such as what runs when the library is loaded and when the program
ends. Proverb code does not unwind into foreign code.

r[foreign.frame.shared]
A library may change what is its own where Proverb code cannot see it. A declaration
is true although

- the function changes an object that it is lent with `&`, as one that fills a cache or
  counts owners does, or a thread of the library changes an object at any time, as one
  that tidies up a database does, if no declared field of an object changes, and nothing
  that a borrowed result in use covers;
- several `Foreign`s stand for one foreign object, or for foreign objects with a common
  part, as the copies of a counted handle do, if each may be ended whatever becomes of
  the others.

The library itself keeps such changes apart from each other and from its other
functions, on every thread on which the object may be used. For an object that is tied to
its thread, that takes no guard unless a function is declared for it that asks for no
`Current`.

Where this may be so, having one of them with `&mut` or by value is no sign that nobody
else has what they share. In `foreign.frame`, `foreign.frame.kept` and
`foreign.thread`, what they share counts as lent with `&`, and no function returns a
`&mut` result that covers any of it. A declared field says what never changes while the
object lives, or what this one `Foreign` decides alone. A function that changes something
through one `Foreign` changes nothing that a field, or a borrowed result in use, shows through
another.

r[foreign.frame.kept]
Foreign objects may keep pointers to one another, as a statement does to its
database. The module with the import then declares one sealed permission
(`perm.struct`) for all the objects that are connected in this way, directly or
through others, as `trust.import.state` does for state. Every declared function that
uses one of these objects, through a kept pointer or directly, has the permission in
its `needs` block:

- with `&` if it changes none of them;
- with `&mut` if it changes one and every kept pointer stays good;
- by value if a kept pointer does not stay good, because the function ends, moves or
  replaces what it points to. If objects remain in use, the function returns the
  permission with another index, and every function that uses a kept pointer asks for
  the index under which the pointer was made.

An object that connects two such groups, as a copy from one database to another does,
asks for the permission of each.

A function changes nothing that a contract says of the fields of an object unless it
borrows that object with `&mut`. What another function may change is an index of the
permission, not a field.

```proverb
#[derive(Phantom, !Discard)]
pub struct Connected<id: Nat> { _seal: () }

import c "db.h" {
    pub struct db<id: Nat>;
    pub struct stmt<id: Nat>;

    trusted "opens a database"
    fn db_open() -> (id: Nat, right: Connected<id>, d: Foreign<db<id>>);
    trusted "the statement keeps a pointer to the database"
    fn db_prepare<id: Nat>(d: &mut db<id>) -> Foreign<stmt<id>> needs(&mut Connected<id>);
    trusted "changes the database that the statement was made for"
    fn stmt_step<id: Nat>(s: &mut stmt<id>) -> bool needs(&mut Connected<id>);
    trusted "ends the statement"
    fn stmt_end<id: Nat>(s: Foreign<stmt<id>>) needs(&mut Connected<id>);
    trusted "ends the database"
    fn db_close<id: Nat>(d: Foreign<db<id>>) needs(right: Connected<id>);
}
```

A program that closes the database first has no permission left with which to end
the statement, and a `Foreign` that is never ended is an error. A callback has the
permission if its pointer type lists it (`foreign.callback.pointer`). One that has it
with `&mut` may call every function that borrows it. So a function that must not be
called again from its own callbacks, such as `loop_run`, asks for something that they
do not get, such as the loop itself with `&mut` if it has one owner only.

r[foreign.definition]
A defined `extern fn` is checked, so to a caller that keeps the promises of
`foreign.caller` it promises more than its C type says. If it returns, what its `gives`
block says is so, and its result is a value of its type. It writes to what it is lent
only where it is lent with `&mut`, apart from what the library of a foreign object does
with it, keeps no pointer to it except in a borrowed result,
and leaves a value of the type there. It ends the process only if it has `Abort`,
borrowed or by value, or if a resource that no signature shows is used up, as the stack is. A
thread that keeps an `Abort` which it took by value may end the process later. A provider may tell the other language so.

r[foreign.report]
The trust report of a build ([trust.assume.report](11-trust-and-c.md)) has an entry
for each of these:

- a trusted declaration, with its reason, its prototype and types, its frame, each
  clause of its `needs` and `gives` blocks, and whether it may be called on any thread;
- a struct that an import declares with `trusted`, with its reason;
- a defined `extern fn` that is exported or whose address is taken, with the promises
  of `foreign.caller` that its signature asks for;
- a file that a provider generated and a foreign compiler compiled;
- a library or foreign package that the artifact links, with its version where it has
  one.

Each entry of the first three kinds names the declaration, its place, and its evidence:

| Evidence | Meaning |
|---|---|
| `compiler` | The foreign compiler refuses code that breaks it, as it does for a prototype compared with a header |
| `proved` | A named proof checker accepted it as a theorem, whose name and axioms the entry gives |
| `tested` | A named test compared it with running code |
| `assumed` | None of these |

Evidence changes the report and nothing else. Which programs are accepted, and
what a proof may use, does not depend on it. The generated C header states above
each function the promises that a caller makes, and above each object whether it is
tied to a thread, which it is if its type has a parameter of the type `ThreadId` or lacks `Send`.

## Naming a library

r[pkg.native.link]
A manifest names each native library that the package links in a table
`[native.<identity>]`. The identity is the one of `pkg.native.providers`.

| Key | Value |
|---|---|
| `link` | The name the linker is given; required |
| `kind` | `"dynamic"`, the default, or `"static"` |
| `search` | Directories of the package in which the linker looks first |
| `headers` | Directories of the package in which an `import c` looks for its header, after the importing file's own |

Two tables with one identity name the same provider when `link` and `kind` are
equal and neither has `search`. Two different providers of one identity in a linked
artifact are an error, reported before linking. A path that is absolute or leaves
the package is an error.

```toml
[native.sqlite3]
link = "sqlite3"
kind = "static"
search = ["vendor/sqlite/lib"]
headers = ["vendor/sqlite/include"]
```

## Amended rules

`mod.use.c` is replaced by `mod.import`, and `mod.use.reserved` becomes "`export` is
a reserved word. It is no name and begins no declaration". Every `use "header.h"`
block in the specification is written `import c "header.h"`. In
`syntax.lex.names`, `import` joins the keywords. In `syntax.item`, the second form
of `use` goes and an item may be

```
import      = `import` name string `{` (item | `..`)* `}`   -- mod.import
```

without a visibility. In `syntax.type`, a type of an `extern fn` pointer may end in a `needs`
block, as that of an `fn` pointer may in a contract (RFC 0135), and `fn.pointer` no longer says that
it has none. In `syntax.item`, `struct` may have
`trusted string` before it, after the visibility, as `fn` may (`foreign.thread.object`).

`trust.abi`: "Every input and result type qualifies as an extern type under the
rules below (unit is allowed only as a void result)" becomes "Every parameter and
result has a form of `foreign.value` to `foreign.result`".

`trust.base`: "the trusted C declarations the program imports" gains ", with the
frame of each, and what foreign callers promise (`foreign.caller`)".

`trust.import.check` gains "with the allowances of `foreign.borrow.header`".

`trust.import.struct`: "or it is declared with none, as `struct sqlite3;`, and is
then a type that exists only behind a pointer" becomes "or it is declared with
none, or with logical fields only, and is then a foreign object
(`foreign.object`)".

`text.lit.bare` gains: "A literal `c".."` may be written where `&CStr` is expected".

`trust.import.all-trusted`: its second and third sentences are replaced by
`foreign.frame`. That every imported function which Proverb code calls is declared
`trusted` stays. The last paragraph of `foreign.thread` holds for a `trusted` function
with a body as well.

`trust.abi.definition` becomes: "The signature of a defined `extern fn` has the
parameters and results of `foreign.value` to `foreign.result`, type parameters as
`foreign.callback.generic` allows, and a `needs` block and logical parameters as
`foreign.roots` allows. No parameter in parentheses has a logical type. The body is checked like any other. Only pure
propositions may occur in its `gives` block. Neither block may contain an elision
(`..`)."

`trust.abi.values` is replaced by `foreign.value`. `trust.abi.type` refers to it, and
admits an `extern enum` as `foreign.value.enum` says. `trust.abi.checks`: "even a
trivially provable `needs` entry is rejected" becomes "even a trivially provable
proof in `needs` is rejected".

`trust.abi.callback`: "satisfies the same conservative entry rules as a named
export" becomes "satisfies `trust.abi.definition`", and "Calling a callback requires
no permission or proof from C" becomes "What C promises when it calls one is in
`foreign.caller`".

`trust.abi.call` becomes: "A value of an `extern fn` type is called as one of an `fn`
type is ([fn.pointer.call](04-functions.md)), in any function. That it behaves as its
type says is promised where Proverb code got it: by the caller of an exported function
(`foreign.caller`), or by the trusted declaration of an import (`foreign.frame`). The
address of a defined `extern fn` needs no promise". `core.check.call-pointer`: "There is
no call through a value of an `extern fn` type" becomes "A value of an
`extern fn(M1 T1, .., Mn Tn) -> R` is called in the same way".

`trust.abi.foreign`: "Generic functions, traits and contracts do not cross the
boundary" gains ", except as `foreign.callback` says for type parameters".

`fn.pointer.from` and `fn.pointer.extern` gain the `needs` block of
`foreign.callback.pointer`. `core.check.fn-address`: "`g` has no `needs`" gains ", or is
an `extern fn` whose `needs` holds roots and borrows of roots and sealed permissions", and "or
`extern fn(T, ..) -> T`" becomes "or `extern fn(M T, ..) -> T`, where the entries of its `needs`
block are the last parameters". No function is made in between, as RFC 0135 has it for an `fn`
pointer: the entries erase, so the address is that of `g` itself.

`erase.phantom`: "A reference to a `Phantom` value passed as a parameter or a `needs`
entry erases too" gains ", except one whose declared type in a crossing function is a
borrow of a type parameter (`foreign.callback`)".

`types.borrow.still` ([RFC 0134](134-proposed-threads.md)) gains: "Of a foreign object
(`foreign.object`) this is said of its declared fields only. The rest may change as
`foreign.frame.shared` says".

`suspend.foreign` ([RFC 0150](150-proposed-waiting-and-fibers.md)) gains: "A call through an
`extern fn` pointer that lists `&mut Suspend` is an ordinary call also in a fiber, so what it waits
for stops the thread".

`types.param.type`, as RFC 0052 amends it to let a type parameter stand for a sized
type only, gains the exception of `foreign.object.foreign`. `types.logical.snapshot`
and `types.logical.model.structural` gain: "The snapshot and the model of a foreign
object (`foreign.object`) are abstract types with its logical fields. They have
further content that no field shows."

`fn.entry.roots`: "A root permission comes to exist in no other way" gains "; a
defined `extern fn` that foreign code calls has the roots, and the shared borrows of
roots, that foreign code is trusted to give and to lend (`foreign.roots`)".

`env.birth` gains: "A trusted declaration in any module may give a `Foreign<T>`
(`foreign.own`) in its results or `gives`, since only foreign code knows that it made an
object. It may lend a `CStr`, which claims that text is there (`foreign.borrow.text`). The
result of an imported function may be a `Box`, or an `Option` of one, since the
function gives back one that it was given (`foreign.frame`)".

`pkg.native.providers`: "The exact provider/declaration encoding is deferred in
package-formats" becomes "Its encoding is `pkg.native.link`".

`core.check.foreign`: "It checks complete input and result types, by-value modes,
absence of logical parameters and nonempty `needs`" becomes "It checks that each
parameter and result has a form of `foreign.value` to `foreign.result`, that no
parameter is `Phantom`, that every logical parameter of an exported function is a
`ThreadId`, and that `needs` holds distinct roots, by value or as shared borrows, at most one of
a `Current` and one `&mut Suspend`, and, unless the function is exported, borrows of other sealed permissions, and
nothing else". Core does not know which structs are the roots. It admits as a root, and as
the borrow of one, any sealed `Phantom` struct that has no parameters and whose fields are all `()`:
holding one says nothing that a proof could use. That the struct is one of the roots is
checked with the types.

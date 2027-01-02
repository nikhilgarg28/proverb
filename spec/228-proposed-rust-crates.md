# 228. Proposed: Rust crates in a Proverb program (RFC 0228)

**This chapter is from [RFC 0228](../design/rfcs/0228-rust-crates.md), which Nikhil
accepted on 2026-12-31. It is being built.**

A **Rust item** is an item written in Rust, in a crate that the package lists or depends on
through one, or in Rust's `std`. The **bridge** is what the compiler makes so that Proverb
code can use one: C functions written in Rust, and a Proverb module that calls them as
[RFC 0115](115-proposed-foreign-boundary.md) says.

## Crates and names

r[rust.package]
Each table of Proverb dependencies may hold a table `rust` that lists Rust crates, and may turn on Rust's `std` ([rust.std](249-proposed-rust-std.md)): `dependencies.rust`,
`dev-dependencies.rust`, and the same in the tables of a library, a binary, a test and a target. An entry for a crate is written
as in Cargo's own `[dependencies]`, and a `path` is relative to the manifest. It has the scope that a Proverb dependency has
in the same place. A package that lists one has trusted code, so the packages that depend on it need to approve it as such. `rust` is the key of no Proverb dependency. A package's own Rust code
is a crate that it lists by its path. A crate without a library can't be listed.

r[rust.resolve]
Cargo chooses the versions and features of the Rust crates, once for the whole program, from what all its
packages list. What its lock file says is the table `cargo` of `Proverb.lock`, and `--locked`, `--offline` and
`--frozen` cover it. A lock file of a listed crate isn't used. Cargo runs the build
scripts and procedural macros of the crates when it builds them.

r[rust.toolchain]
Each release of Proverb names the one version of Rust that it uses. A build that needs a Rust crate or Rust's `std` downloads
that version if Proverb doesn't have it yet, into a folder of Proverb's own. It uses no other installed Rust and
changes none, except that the environment variable `PROVERB_RUST` may name an installed Rust of the same version. The Rust side is built for the
program's target. A crate that asks for a newer Rust in its `rust-version` is an error. A build without Rust crates needs no Rust, unless Rust's `std` is turned on in a scope that is built.

r[rust.bridge]
The bridge is made in the build directory and is made again when the crates or the names that the program uses
change. It is no part of a package's source: nothing written into it is kept, and a program can't name its C functions.

`proverb cargo tree` and `proverb cargo update` run that command of Cargo on the program's Rust crates, with the
arguments as Cargo takes them. After an update, `Proverb.lock` has what Cargo locked. `proverb bridge show <path>` prints the
declarations that Proverb code sees of a Rust crate, module or item, and each item that is left out, with the reason. `proverb bridge status` prints a line for each Rust crate that a package of the
program lists, with its version, and how many of its functions cross and how many are left out. `proverb bridge generate` makes the
bridge without building the program, and prints the folder that has it.

r[rust.names]
In a package that lists Rust crates or turns on Rust's `std`, `rust` is a module. It has one module for each crate in scope, by the key of its entry
with `-` as `_`, with the public items of that crate, and `std` for Rust's `std`, which was named `rust_std`. Only what is public in Rust can be named. A name
that is a reserved word of Proverb gets an underscore at its end. A name in it that the bridge leaves out is an
error that says why (`rust.unsupported`).

## Types

r[rust.types]
A Rust struct, enum or union is a type of the same name in Proverb, a **handle**: a value
that has the Rust value, which stays where Rust put it. Its fields and variants are not
visible. It is moved, lent and given away as any value is. A Rust type that is `Copy` is
not `Copy` as a handle.

r[rust.types.copied]
A struct whose fields are all public, or an enum, is instead the same type in Proverb, and is copied
at each call, if each field is an integer, a float, a `bool` or again such a type, it has
no lifetime parameter, needs no destructor, and isn't `#[non_exhaustive]`. The fields of an enum's
variants have no names. Integers, floats, `bool`, `char`, tuples, `Option` and `Result` cross as
the types of the same name, and `&str` as text.

r[rust.types.slices]
A shared slice `&[T]` crosses in both directions without a copy, if `T` is an integer that crosses, `f32`,
`f64`, `bool` or `char`. So does `&mut [T]` as a parameter that is borrowed for the call, whose elements Rust can then change. Only a header that the compiler makes for a Rust crate may have
a function that returns `&str` or `&[T]`: Rust's own types guarantee that the text or the elements are
valid. An `import c` that a person writes may not. A slice of any other type, and a `&mut [T]`
that Rust returns, doesn't cross.

r[rust.instances]
Each instance of a generic Rust type is a type of its own, named by its arguments, as
`HashMap_String_u32`, or by a `pub type` in a Rust crate. A generic function has one form
for each argument that its bounds allow among `&str`, `usize`, `u32`, `i32`, `u64`, `i64`, `f64`,
`bool` and `String`. The first in this order has the function's name, and the others have the
argument's name added, as `get_usize`. A type parameter that has no bound but `Sized` and isn't
given by the type is not decided, and the function is left out.

## Borrows

r[rust.references]
A lifetime of Rust is a key of Proverb. A reference in a parameter is a borrow for the call,
`&T`, if its lifetime occurs nowhere else in the signature, bounds included, or if it is that of `self` and otherwise only that of a whole result `&str` or `&[T]`. Otherwise it is `Ref<k, T>` or
`RefMut<k, T>`, a type `X<'a>` is `X<k>`, and the function needs `&Alive<k>`. A Rust value that
holds references lives as Rust says: whether its destructor may read them decides whether
dropping it needs `&Alive<k>`.

r[rust.references.copied]
A reference to a type that is copied (`rust.types.copied`), in a parameter, is one to a copy made for the call. If Rust could keep
it, since its lifetime occurs elsewhere in the signature, the function is left out. A `&mut` to such a type isn't a parameter
that crosses. A number, a `bool` or a `char` behind a reference that Rust returns is copied, so its lifetime doesn't count.

r[rust.references.mut]
A `&mut T` that Rust returns, where `T` is a handle, has the methods of `T` that borrow `self` for the call only and return
neither text nor a slice. It never gives
`&mut T` to the handle, since the handle could then be moved out and outlive the borrow.

r[rust.references.checked]
For each function the bridge has another one in safe Rust, never called, with the same
parameters and exactly the lifetimes that Proverb is told, whose body is the call. If rustc
refuses it, the function is left out. What is lent for the call, a callback too, has a lifetime of its own there.

rustc believes what the types of a signature say about lifetimes, as `'b: 'a` for `&'a X<'b>`. So if one key would have to outlive
another for these types, the function crosses only if the type of a handle that is passed, by value or by reference, says so
too. An `Option` that may be `None` doesn't show it.

A parameter whose type Rust wants to be `'static` can
be given only an owned value.

r[rust.drop]
Dropping a handle runs the Rust destructor. It needs what a call needs (`rust.rights`), and `&Alive<k>` where
`rust.references` says so.

## Calls

r[rust.rights]
`rust::Rust` is a type alias for the tuple of all roots ([perm.root](18-proposed-fungible-contracts.md)). `Suspend` is no root, and isn't in it.
They include `Host`, the root for every effect on the operating system that no other root covers.
Each Rust function needs `&Rust`, which a caller has if it has each root.

r[rust.rights.stated]
A function of a Rust crate may have the attribute `#[proverb::needs(..)]`, which lists what a call of it needs in
place of `&Rust`: roots, `Rust` for all of them, and `Suspend`. A list without `Rust` has a reason, `why = ".."`. That the
function uses no other root is then trusted, and is in the trust report. A list with neither `Rust`, `Deadlock` nor `Suspend` also claims that the
function doesn't wait. A list that has `Spawn` and not `Rust` has `Host`, as `trust.import.roots.direct` asks of an import. The
attribute counts in every Rust crate of the program, wherever it comes from. A method of a trait can't have the
attribute. A function that takes a callback can't list less than `Rust`, and one whose result has a handle lists at least
`Heap` and `Abort`. Dropping a handle needs `&Rust` in any case.

r[rust.waits]
A call into Rust may stop its thread without `&mut Suspend`, as an exception to
[suspend.foreign](150-proposed-waiting-and-fibers.md). A function whose attribute lists `Suspend`
needs `&mut Suspend`, and then all that `suspend.foreign` says holds for it. If one of its parameters or its result has a type that isn't `Send` in Rust,
it is left out, since the call may run on another thread.

r[rust.async]
A function that returns a future, as an `async fn`, an `impl Future` or a boxed one, is a function that returns what
the future gives, and needs `&mut Suspend` besides its other permissions. The call ends when the future is done. It
may borrow for as long as it runs. In a fiber, the other fibers of the thread go on in the meantime. If the fiber
is cancelled, the call still ends when the future is done. A function whose future isn't `Send` in Rust needs `&Current<t>` for its thread `t`, so the
future stays there, and `suspend.foreign` doesn't ask for `Send`. A type that is itself a future has a method `wait`, which takes it.
If the locked crates have Tokio, the bridge starts one runtime of it before the first call of a function whose crate
uses Tokio, and every such call is made inside that runtime.

r[rust.callbacks]
A Rust trait whose methods have forms here is a trait in Proverb. Each method has
`needs(&Rust)`, and a Proverb type implements it as any trait. Where a Rust function takes
`&dyn Trait` or `&mut dyn Trait`, or a parameter bounded by `Fn` or `FnMut`, a program passes a borrow of a value
that implements the trait, or a closure. What the closure needs is covered by `&Rust` and by what it has itself. In particular
it can't need `&mut Suspend`. Rust can call it during the call only. If Rust asks for `Send`, `Sync` or
`'static`, or takes the callback in another form, as `FnOnce` or `Box<dyn Fn()>`, the function is left out. So is one that takes a trait that is
`unsafe` to implement.

r[rust.threads]
A handle has `Send` if rustc says that its type is both `Send` and `Sync` whatever its lifetimes are, and lacks it otherwise.

r[rust.threads.stay]
A handle whose type isn't `Send` in Rust belongs to a thread. It has a parameter `t: ThreadId` for it, after its keys. A
function that takes or returns one, and dropping one, needs `&Current<t>`, as [foreign.thread.send](115-proposed-foreign-boundary.md) asks of C.

r[rust.panic]
A panic that reaches the bridge ends the program, as `abort` does. Nothing unwinds into Proverb code.

r[rust.claims]
The bridge's functions have no `gives` about values. Nothing is known of a result but its type.

r[rust.unsupported]
A Rust item with no form in this chapter is left out, and the rest of its crate can be used. These have none:
`unsafe` functions, callbacks that are `async`, `impl Trait` in a result unless it is a future, constant parameters, `i128` and `u128`, a value that holds
a `'static` reference, a lifetime that must outlive another, a function with two undecided type parameters, and a callback
that takes or returns an owned handle.

## Existing rules that this chapter changes

| Rule | Change |
|---|---|
| `mod.import` | `use` also names the module `rust`, which the compiler makes |
| `perm.root` | `Host` is one more root, for effects on the operating system that no other root covers |
| `foreign.borrow.result` | an import in a header that the compiler makes for a Rust crate may return `&str` or `&[T]` (`rust.types.slices`) |
| `suspend.foreign`, and with it `perm.suspend`, `trust.import.roots` and `foreign.frame` | a function that calls Rust may stop its thread without listing `&mut Suspend` (`rust.waits`) |

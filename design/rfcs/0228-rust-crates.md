# RFC 0228: Rust crates in a Proverb program

- **Status:** accepted
- **Issue:** issues/rust-crates.md
- **Supersedes:** none

## Summary

A Proverb program can use a Rust crate, from crates.io or a local folder, without
bindings written by hand. The compiler asks rustc about the types and makes the bridge.
Proverb is the program and Rust is a leaf.

This is the first of three steps that
[Nikhil decided](https://github.com/nikhilgarg28/proverb/pull/1194) for work with Rust.
Readable Rust printed from Proverb and mixed crates ([RFC 0226](https://github.com/nikhilgarg28/proverb/pull/1189))
come later. It takes the place of the unaccepted draft RFC 0016
([PR 105](https://github.com/nikhilgarg28/proverb/pull/105)).

Nikhil decided the choices in [the issue](../../issues/rust-crates.md), two of them as a direction whose defaults may change,
and accepted the RFC as a whole on 2026-12-31. It changes things that were accepted before. The chapter ends with
[the list](../../spec/228-proposed-rust-crates.md#existing-rules-that-this-chapter-changes). The two that matter most:

- Rust code may stop its thread without `&mut Suspend`, where `suspend.foreign` asks
  every imported function that waits for it.
- Building a package may run code of its Rust crates.

A spike, [PR 1194](https://github.com/nikhilgarg28/proverb/pull/1194), runs `regex`,
`serde_json` and a local crate. [What it covers](#what-has-been-run) is less than these rules.

## Motivation

Proverb has few libraries. With RFC 0115 a program can use a C library after somebody
has written its declarations, and has to trust each of them. Rust's signatures already say what
is borrowed, for how long, and what is given away. So they can be read, and rustc can
check that we read them correctly.

## Design

### What it looks like

```toml
[dependencies.rust]
regex = "1"
tokio = { version = "1", features = ["net"] }
helpers = { path = "rust/helpers" }

[dev-dependencies.rust]
tempfile = "3"
```

```proverb-loose
use rust::Rust;
use rust::regex::Regex;

fn digits<r: Lifetime, h: Lifetime>(re: Ref<r, Regex>, text: Ref<h, str>) -> usize
    needs(&Alive<r>, &Alive<h>, &Rust)
{
    let mut found = Regex::find_iter(re, text);
    let mut n = 0usize;
    loop {
        match found.next() {
            Some(m) => { n = n.wrapping_add(m.as_str().get().len()); }
            None => break,
        }
    }
    n
}
```

An entry is written as in Cargo's `[dependencies]`, so a line from a crate's README can be copied. It has the scope of the
table that it's in, as a Proverb dependency has, for tests, one binary or one target.

`helpers` is ordinary Rust, in a folder of the package, and is listed like any other crate. It holds what is easier to say
in Rust: a name for an instance, such as `pub type Counts = HashMap<String, u32>`, or a call to a macro. Many programs need none.

### What crosses

| Rust | Proverb |
|---|---|
| `struct Regex { .. }` with private fields | `Regex`, a handle that Proverb drops |
| `struct Span { pub start: u32, pub end: u32 }` | the same type, copied |
| `fn is_match(&self, text: &str) -> bool` | the same, with `needs(&Rust)` |
| `fn find<'h>(&self, text: &'h str) -> Option<Match<'h>>` | `text: Ref<h, str>`, `Option<Match<h>>`, and `&Alive<h>` |
| `fn total(xs: &[u32]) -> u32` | the same, with `needs(&Rust)`; the slice isn't copied |
| `trait Keep { fn keep(&self, n: u32) -> bool; }` | a trait whose method has `needs(&Rust)` |
| `Value`, an enum that owns data | a handle, without `match` |

If references with lifetimes are adopted ([PR 1192](https://github.com/nikhilgarg28/proverb/pull/1192)), the right column of the
`find` row becomes the left one.

### Why it is safe

The bridge could tell Proverb something false about a lifetime, and a program that Proverb accepts
would then read freed memory. So for each function it writes down what Proverb is told, as
safe Rust that is compiled and never called:

```rust
fn check11_iter<'k1>(a0: &'k1 Book) -> Iter<'k1> { <Book>::iter(a0) }
fn check15_mark<'e0, 'e1>(a0: &'e0 mut Notes, a1: &'e1 str) { <Notes>::mark(a0, a1) }
```

rustc refuses the second one if `mark` wants `&'static str`: "borrowed data escapes outside of
function". The same check covers a function that keeps a callback, or sends one to another thread.

What the check doesn't cover is trusted: that the C functions convert values correctly, that Proverb's
functions have the types that the check was given, and Rust's own `unsafe`. Two mistakes of this kind were
found in the spike while these examples were written, and both are fixed: a type with an `Rc` inside had `Send`,
and a program could move a value out from behind a `&mut`. Each has an example here.

### What Rust may do

A signature in Rust doesn't say whether a function allocates, ends the program, uses a global, starts a
thread or takes a lock. So each call needs the bundle `Rust`:

```proverb-loose
pub type Rust = (Abort, Heap, Globals, Spawn, Deadlock, Host);
```

**What a bundle is.** [Nikhil decided](../decisions/a-bundle-of-permissions-is-a-type-alias.md) that it is an ordinary alias for a tuple of permissions. This already works: `needs(&Rust)` is met
by a caller that has the six separately, and a function that has `&Rust` can call one that needs only `&Heap`.
Other bundles can be written the same way, in std or in a program.

**I/O.** Without a permission for it, `needs(&Rust)` would not say that a crate may read a file or use the network. So
[one root is accepted](../decisions/host-is-the-permission-for-other-effects.md), `Host`, for every effect on the operating system
that no other root covers. `main` and the entries of tests can list it, as they list the others. It isn't built yet, so
the examples here have the five that exist. [RFC 0019](https://github.com/nikhilgarg28/proverb/pull/115) has seven more, such as
`Fs` and `Net`. They can come later: the bundle grows, and `needs(&Rust)` stays as it is.

**Other permissions for one function.** [Nikhil agreed to the direction](../decisions/a-rust-function-states-its-permissions-in-source.md) that Rust source says so,
not the manifest, and that the defaults may change later:

```rust
#[proverb::needs(Heap, why = "only counts words")]
pub fn count(text: &str) -> usize { text.split(' ').count() }
```

Proverb then has `fn count(text: &str) -> usize needs(&Heap)`. The reason is there because this is a trusted claim, like a `trusted`
declaration for C, and is reported as one. A program can't edit a crate from crates.io, so it writes
a wrapper in a Rust crate of its own, and calls that:

```rust
#[proverb::needs(Abort, Heap, Globals, Host, why = "it takes its lock with `try_lock` only, and starts no thread")]
pub fn is_match(re: &Regex, text: &str) -> bool { re.is_match(text) }
```

The attribute comes from a small crate, `proverb`, which that crate's `Cargo.toml` lists. For Rust alone it only adds a line of
documentation, so cargo and editors work as before. [It counts in every crate](../decisions/rust-crates-are-trusted-with-what-they-declare.md),
wherever it comes from: the program trusts the crate either way, and the trust report lists each claim with its reason. **Checking the claims can come later** without a change to what people
write. [An experiment](https://github.com/nikhilgarg28/proverb/pull/1194) that follows calls through rustc gave a full answer for 63 of 65 functions.

**Dropping.** A Rust destructor can do anything that a function can. So a function that drops a `Regex` needs
`&Rust`. This is why the bundle appears in more signatures than those that call Rust.

### Waiting

A Rust function may take a lock, sleep or read a socket, and its signature doesn't say so. Our rule for C is that such
a function lists `&mut Suspend`. If every call into Rust did, Rust couldn't be called inside a lock block, and in a fiber each
call, `is_match` too, would run on another thread, with only `Send` types.

So a call doesn't need `Suspend`, but it needs `Deadlock`, which is in `Rust`: the signature says that the call may never
return. A function that waits then stops the other fibers of its thread. It can't break a proof, since no
other fiber of the thread runs meanwhile. Where other fibers should go on, the function asks for `Suspend`:

```rust
#[proverb::needs(Rust, Suspend)]
pub fn nap() { std::thread::sleep(Duration::from_millis(1)); }
```

### Async functions

An async function crosses as an ordinary function that may wait. The program has no `.await` and starts no runtime:

```rust
pub async fn fetch(&self, line: &str) -> Result<String, FetchError>
```

```proverb-loose
pub fn fetch(&self, line: &str) -> Result<String, FetchError> needs(&Rust, &mut Suspend)
```

The bridge polls the future where the call was made. So the future may borrow from the caller and needs no `Send`, and rustc
checks the lifetimes as it does for other functions. On a thread, the thread sleeps between polls. In a fiber, only the fiber
does. The signature is the same for both. To have two calls run at once, a program starts two threads or fibers.

Tokio's sockets, timers and tasks work only inside its runtime. Most programs would start one with the usual settings, so the
bridge does that if a crate uses Tokio. Functions that aren't async are called inside it too, since they may start a task.

If the fiber is cancelled, the future still runs to its end. Dropping it is how Rust cancels, but the call would then have no
result to return. Rust code that calls a Proverb function that waits
[comes later](../decisions/rust-calls-waiting-proverb-later.md).

### Callbacks

A closure or a Proverb type can be lent to Rust for a call. Its code may use `Rust`, which the caller has lent
for the call, so it can abort, allocate and call Rust again. A Proverb type works today. For a closure the compiler
still lacks a way to pass one to foreign code, so that part of `rust.callbacks` is built later.

### Panics

A panic ends the program. [Unwinding in a scope](https://github.com/nikhilgarg28/proverb/pull/1194) is a direction that was agreed on, and will have
an RFC of its own. This one doesn't need it.

### Names

`use rust::regex::Regex;` names a module that the compiler makes, as any `use` does. [Nikhil decided](../decisions/use-names-modules-that-the-compiler-makes.md)
that this is the line between the two words: `use` where the compiler makes the module, `import` where a person writes the
declarations and vouches for them. It narrows a decision of 2026-12-23, by which `use` was for Proverb modules only. `rust` can then be
the name of no other dependency.

### Building

`proverb build` does all of it:

1. It gathers what the program's Proverb packages list and writes one cargo package in the build directory. **Cargo resolves the
   versions** for all of them at once. So two packages that ask for compatible versions of `regex` share one, and its types are the
   same type in both.
2. What Cargo's lock file says is [kept in `Proverb.lock`](../decisions/cargo-lock-is-kept-in-proverb-lock.md), as its table `cargo`. So a
   program has one lock file to check in. The compiler writes a `Cargo.lock` from it in the build directory.
3. It makes the **bridge** in the build directory, and has Cargo build it with the crates.

Nobody edits the bridge or checks it in. An edit would be lost, and could make a lifetime wrong that rustc has checked. To change how
something crosses, a program writes a wrapper in a Rust crate of its own. `proverb bridge show regex` prints what Proverb code sees, and
what was left out and why. `proverb bridge status` lists the Rust crates of the program, with how many functions of each cross.
`proverb bridge generate` makes the bridge without building the program, for editors and for reading it.

Cargo runs build scripts and macros, which are code of the crates. Proverb's
own packages run none. [Nikhil allows it](../decisions/cargo-may-run-the-code-of-crates-while-building.md), since much of crates.io needs it: `serde_json` has a build script.
A package that uses Rust says so in its manifest, so a user can see it.

### Which Rust

rustc is needed twice: it compiles the crates, and the bridge asks its library about their types. That library changes with each release. So
[each release of Proverb fixes one version of Rust](../decisions/proverb-fixes-the-rust-version.md), and nothing in a manifest names it. Crates that need a
newer one have to wait for the next release.

[Proverb downloads that version](../decisions/rust-crates-are-listed-in-the-manifest.md) at the first build that needs a Rust crate, into a folder of
its own. The compiler, cargo and Rust's std take about 440 MB on disk on a Mac. A Rust that the user has installed isn't
changed, and is used only if `PROVERB_RUST` names it, for a machine without network access.

[Cargo's own commands](../decisions/cargo-commands-run-as-proverb-cargo.md) `tree` and `update` run as `proverb cargo tree` and `proverb cargo update`, on the
crates of the program. The commands of the bridge are `proverb bridge`, since Cargo has none like them.

## Rules

| Rule | Examples |
|---|---|
| `rust.package` | `litmus-packages/rust-crates/development-crate-in-the-program.reject.json`, `litmus-packages/rust-crates/development-crate.accept.json`, `litmus-packages/rust-crates/local-crate.accept.json`, `litmus-packages/rust-crates/no-table.reject.json` |
| `rust.resolve` | `litmus-packages/rust-crates/one-version-for-the-program.accept.json`, `litmus-packages/rust-crates/versions-that-exclude-each-other.reject.json` |
| `rust.toolchain` | `litmus-packages/rust-crates/needs-a-newer-rust.reject.json`, `litmus-packages/rust-crates/needs-an-older-rust.accept.json` |
| `rust.bridge` | `litmus-packages/rust-crates/bridge-functions-are-hidden.reject.json`, `litmus-packages/rust-crates/needs-an-older-rust.accept.json` |
| `rust.names` | `litmus-packages/rust-crates/private-item.reject.json`, `litmus-packages/rust-crates/std-type.accept.json` |
| `rust.types` | `litmus-packages/rust-crates/handle-has-no-fields.reject.json`, `litmus-packages/rust-crates/local-crate.accept.json`, `litmus-packages/rust-crates/used-after-given-away.reject.json` |
| `rust.types.copied` | `litmus-packages/rust-crates/copied-types.accept.json` |
| `rust.types.slices` | `litmus-packages/rust-crates/slices.accept.json`, `litmus-packages/rust-crates/slice-of-handles.reject.json` |
| `rust.instances` | `litmus-packages/rust-crates/generic-undecided.reject.json`, `litmus-packages/rust-crates/std-type.accept.json` |
| `rust.references` | `litmus-packages/rust-crates/changed-while-borrowed.reject.json`, `litmus-packages/rust-crates/iterator-borrows.accept.json` |
| `rust.references.copied` | `litmus-packages/rust-crates/copied-value-kept.reject.json`, `litmus-packages/rust-crates/number-copied.accept.json` |
| `rust.references.mut` | `litmus-packages/rust-crates/changed-in-place.accept.json`, `litmus-packages/rust-crates/moved-out-of-a-borrow.reject.json` |
| `rust.references.checked` | `litmus-packages/rust-crates/lifetimes-that-types-imply.reject.json`, `litmus-packages/rust-crates/text-kept-as-borrowed.reject.json`, `litmus-packages/rust-crates/text-kept-as-owned.accept.json` |
| `rust.drop` | `litmus-packages/rust-crates/drop-with-rights.accept.json`, `litmus-packages/rust-crates/drop-without-rights.reject.json` |
| `rust.rights` | `litmus-packages/rust-crates/rights-by-name.accept.json`, `litmus-packages/rust-crates/rights-missing.reject.json` |
| `rust.rights.stated` | `litmus-packages/rust-crates/rights-fewer-in-another-crate.accept.json`, `litmus-packages/rust-crates/rights-fewer-without-a-reason.reject.json`, `litmus-packages/rust-crates/rights-fewer.accept.json` |
| `rust.waits` | `litmus-packages/rust-crates/wait-declared.accept.json`, `litmus-packages/rust-crates/wait-without-suspend.reject.json` |
| `rust.async` | `litmus-packages/rust-crates/async-called.accept.json`, `litmus-packages/rust-crates/async-without-suspend.reject.json` |
| `rust.callbacks` | `litmus-packages/rust-crates/callback-kept.reject.json`, `litmus-packages/rust-crates/trait-asks-for-a-proof.reject.json`, `litmus-packages/rust-crates/trait-from-proverb.accept.json`, `litmus-packages/rust-crates/unsafe-trait.reject.json` |
| `rust.panic` | `litmus-packages/rust-crates/may-panic.accept.json` |
| `rust.threads` | `litmus-packages/rust-crates/not-send.reject.json`, `litmus-packages/rust-crates/send.accept.json` |
| `rust.threads.stay` | `litmus-packages/rust-crates/stays-on-its-thread.reject.json` |
| `rust.claims` | `litmus-packages/rust-crates/claim-tested.accept.json`, `litmus-packages/rust-crates/claim.reject.json` |
| `rust.unsupported` | `litmus-packages/rust-crates/unsafe-function.reject.json`, `litmus-packages/rust-crates/unsupported-unused.accept.json` |

`rust.types.copied` has only an accepted example, since a type that it leaves out is a handle, and
`handle-has-no-fields` shows that. So has `rust.panic`, which says what a running program does. A test in the spike
shows that a panic ends the program.

## What has been run

48 of the 49 examples behave as written on the compiler with the bridge, tried on a Mac on 2026-12-31. The other one, `stays-on-its-thread`, waits for
`rust.threads.stay`, which matters once there are pools of fibers. Building it changed two of
them, and with them the rules: `&mut [T]` crosses as a parameter, and a method that returns `&str` or `&[T]` from `self`
borrows as a Proverb method does. A package that uses Rust crates also needs the approval `trusted` in the packages that depend on it, as any
package with trusted code does.

A small program for each of 15 popular crates, such as `url`, `chrono`, `clap` and `tokio`, builds and runs too. One Rust crate under one name can't have two versions
in a program yet.

Async functions also ran in a larger program on Tokio, with a client, a server, a timeout and two threads that wait for each other.
They ran on threads only, since the compiler has no fibers yet.

The spike's own programs use more: `find_iter`, `replace_all` and errors of `regex`, and reading and
printing JSON. On the types that a program reaches from `Regex`, `RegexBuilder`, `Value` and `Number`, 158 functions
have a form and build, and 8 don't. The spike differs from the rules in two more ways: it stops when rustc refuses
one of the checks, where `rust.references.checked` leaves out that function, and it has a lock file of its own for
the C functions.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Rust types appear as handles or as copied types. A package's interface may name them |
| Contracts, logic and proofs | Rust gives no facts about values |
| Ownership and permissions | A bundle of all roots for each call and each drop. Lifetimes are keys |
| Erasure and runtime behavior | Each call is a call of a C function. A Rust value is on Rust's heap, so a function that returns a handle allocates |
| Modules, compilation and caching | Asking rustc and printing the bridge took 0.2 to 0.3 s in the spike, and only when the crates or the names used change |
| C interoperability | Built on RFC 0115, with two additions for headers that the compiler makes itself: an imported function may return `&str` or `&[T]`, which Nikhil supports for Rust, where the types guarantee that they are valid, and would rather not have for C, and floats and `char` are compared |
| Diagnostics | A name that is left out gives its reason |
| Trust model and Lean model | Trusted: the crates, rustc, the bridge's conversions, and each `#[proverb::needs(..)]` that lists less than `Rust`. The Lean model doesn't change |

## Alternatives

- **C declarations by hand**, with `import c` and a C interface written in Rust. It works today. Each crate then
  needs a wrapper, and each declaration is trusted.
- **rustdoc's JSON or a parser in place of rustc.** They can't say whether a type implements a trait, which text
  arguments, iterators and `Send` need.
- **Rust values inside Proverb values**, without a pointer. It saves an allocation for each handle, but Proverb would have to follow Rust's
  layout. It can be added later.
- **Mixed crates first** ([RFC 0226](https://github.com/nikhilgarg28/proverb/pull/1189)). They need all of this, and also rules for what Rust code may do to Proverb's types.

## Prior art

[cxx](https://cxx.rs/) joins Rust and C++ through a list of declarations written by hand, and checks both sides
against it. [Zngur](https://hkalbasi.github.io/zngur/) lets C++ hold Rust values, also from a list.
[Crubit](https://github.com/google/crubit) needs no such list: it reads Rust crates directly, as this RFC does, and makes C++ bindings.

## Unresolved questions

None blocks the build.

Not a question for this RFC, but it makes the result better: `==` and `as_bytes` for `str`, static libraries in `[native.*]`
([PR 1199](https://github.com/nikhilgarg28/proverb/pull/1199), open), and
an error for `#[derive(!Send)]`, which is accepted today and does nothing.

The build goes in this order: the two additions to the C boundary; then the bridge, with its checks, as a part of `proverb build`; then the attribute; then closures. The
examples of this RFC and the spike's wrong programs become its tests.

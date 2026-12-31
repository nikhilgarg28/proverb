# RFC 0228: Rust crates in a Proverb program

- **Status:** draft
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

This draft proposes one answer to each question. **Nikhil has decided two of
them, what a bundle is and the permission `Host`.** Those that need a decision are marked **open** and listed in
[the issue](../../issues/rust-crates.md). It would change two accepted things:

- Rust code could stop its thread without `&mut Suspend`, where `suspend.foreign` asks
  every imported function that waits for it.
- Building a package could run code of its Rust crates.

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
# Proverb.toml                      # rust/Cargo.toml
[rust]                              # [dependencies]
path = "rust"                       # regex = "1"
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

`rust/src/lib.rs` is ordinary Rust. It holds what is easier to say there: a name for an instance, such as
`pub type Counts = HashMap<String, u32>`, or a call to a macro. Often it is empty.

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

**Fewer (open).** `Book::len` needs none of this, and a program can say so:

```toml
[rust.less]
"Book::len" = { needs = [], why = "reads one field of the map" }
```

This is a trusted claim, like a `trusted` declaration for C, and is reported as one. A function that takes a callback
can't be listed, since the callback may use all of `Rust`.

**Dropping.** A Rust destructor can do anything that a function can. So a function that drops a `Regex` needs
`&Rust`. This is why the bundle appears in more signatures than those that call Rust.

### Waiting (open)

A Rust function may take a lock, sleep or read a socket, and its signature doesn't say so. Our rule for C is that such
a function lists `&mut Suspend`. For Rust there are two choices:

- **Every call lists it.** Rust could then not be called inside a lock block, and in a fiber each
  call, `is_match` too, would run on another thread, with only `Send` types.
- **No call lists it, but those that the program names.** I propose this one. `waits = ["nap"]` in `[rust]`
  gives `nap` its `&mut Suspend`. A function that waits and isn't named stops the other fibers of its thread.
  With a lock it can stop the program for ever, which `Deadlock` in the bundle already allows. It can't break a proof, since no
  other fiber of the thread runs meanwhile.

### Callbacks

A closure or a Proverb type can be lent to Rust for a call. Its code may use `Rust`, which the caller has lent
for the call, so it can abort, allocate and call Rust again. The spike can't do either of these two things yet. Proverb has no way to
pass a closure to foreign code. `needs` in the type of a C function pointer works since
[PR 805](https://github.com/nikhilgarg28/proverb/pull/805), which is newer than the compiler that the spike uses.

### Panics

A panic ends the program. [Unwinding in a scope](https://github.com/nikhilgarg28/proverb/pull/1194) is a direction that was agreed on, and will have
an RFC of its own. This one doesn't need it.

### Names (open)

`use rust::regex::Regex;` names a module that the compiler makes, as any `use` does. A decision of 2026-12-23 says that `use` is
for Proverb modules and `import` for foreign code. One can read it either way for a module that is made. `rust` can then be the name of no
other dependency.

### Building (open)

Cargo builds the Rust folder, with its own lock file. It runs build scripts and macros, which are code of the crates. Proverb's
own packages run none. I propose to allow it, since much of crates.io needs it: `serde_json` has a build script.
A package that uses Rust says so in its manifest, so a user can see it.

## Rules

| Rule | Examples |
|---|---|
| `rust.package` | `litmus-packages/rust-crates/local-crate.accept.json`, `litmus-packages/rust-crates/no-table.reject.json` |
| `rust.names` | `litmus-packages/rust-crates/private-item.reject.json`, `litmus-packages/rust-crates/std-type.accept.json` |
| `rust.types` | `litmus-packages/rust-crates/handle-has-no-fields.reject.json`, `litmus-packages/rust-crates/local-crate.accept.json`, `litmus-packages/rust-crates/used-after-given-away.reject.json` |
| `rust.types.copied` | `litmus-packages/rust-crates/copied-types.accept.json` |
| `rust.types.slices` | `litmus-packages/rust-crates/slices.accept.json`, `litmus-packages/rust-crates/slice-of-handles.reject.json` |
| `rust.instances` | `litmus-packages/rust-crates/generic-undecided.reject.json`, `litmus-packages/rust-crates/std-type.accept.json` |
| `rust.references` | `litmus-packages/rust-crates/changed-while-borrowed.reject.json`, `litmus-packages/rust-crates/iterator-borrows.accept.json` |
| `rust.references.mut` | `litmus-packages/rust-crates/changed-in-place.accept.json`, `litmus-packages/rust-crates/moved-out-of-a-borrow.reject.json` |
| `rust.references.checked` | `litmus-packages/rust-crates/text-kept-as-borrowed.reject.json`, `litmus-packages/rust-crates/text-kept-as-owned.accept.json` |
| `rust.drop` | `litmus-packages/rust-crates/drop-with-rights.accept.json`, `litmus-packages/rust-crates/drop-without-rights.reject.json` |
| `rust.rights` | `litmus-packages/rust-crates/rights-by-name.accept.json`, `litmus-packages/rust-crates/rights-missing.reject.json` |
| `rust.rights.less` | `litmus-packages/rust-crates/rights-fewer-without-a-reason.reject.json`, `litmus-packages/rust-crates/rights-fewer.accept.json` |
| `rust.waits` | `litmus-packages/rust-crates/wait-declared.accept.json`, `litmus-packages/rust-crates/wait-without-suspend.reject.json` |
| `rust.callbacks` | `litmus-packages/rust-crates/callback-kept.reject.json`, `litmus-packages/rust-crates/trait-asks-for-a-proof.reject.json`, `litmus-packages/rust-crates/trait-from-proverb.accept.json` |
| `rust.panic` | `litmus-packages/rust-crates/may-panic.accept.json` |
| `rust.threads` | `litmus-packages/rust-crates/not-send.reject.json`, `litmus-packages/rust-crates/send.accept.json` |
| `rust.claims` | `litmus-packages/rust-crates/claim-tested.accept.json`, `litmus-packages/rust-crates/claim.reject.json` |
| `rust.unsupported` | `litmus-packages/rust-crates/unsafe-function.reject.json`, `litmus-packages/rust-crates/unsupported-unused.accept.json` |

`rust.types.copied` has only an accepted example, since a type that it leaves out is a handle, and
`handle-has-no-fields` shows that. So has `rust.panic`, which says what a running program does. A test in the spike
shows that a panic ends the program.

## What has been run

The 32 examples were tried on the spike on 2026-12-31. It has no table `[rust]`, so the
folder was given as a dependency for the trial.

- **26 behave as proposed.** Two of them are refused by rustc in the bridge, and so with an error in a file that the
  program's author didn't write: `private-item` and `callback-kept`.
- **6 don't, since the spike lacks what they show:** the table that names the folder, `[rust.less]` (2), `waits` (2), and
  callbacks that need `&Rust`.

The two examples for `rust.types.slices` were added later and not tried: of slices, the spike has only `&[u8]`.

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
| Modules, compilation and caching | Asking rustc and printing the bridge took 0.2 to 0.3 s in the spike, and only when the Rust folder or the names used change |
| C interoperability | Built on RFC 0115, with two additions for headers that the compiler makes itself: an imported function may return `&str` or `&[T]`, which Nikhil supports for Rust, where the types guarantee that they are valid, and would rather not have for C, and floats and `char` are compared |
| Diagnostics | A name that is left out gives its reason |
| Trust model and Lean model | Trusted: the crates, rustc, the bridge's conversions, and each entry of `[rust.less]`. The Lean model doesn't change |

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

All are for Nikhil, in [the issue](../../issues/rust-crates.md), and block the build: fewer permissions for one function, waiting, `use`, and running code while building.

Not a question for this RFC, but it makes the result better: `==` and `as_bytes` for `str`, static libraries in `[native.*]`
([PR 1199](https://github.com/nikhilgarg28/proverb/pull/1199), open), and
an error for `#[derive(!Send)]`, which is accepted today and does nothing.

If this is accepted, the build goes in this order: the two additions to the C boundary; then the bridge, with its checks, as a part of `proverb build`; then `[rust.less]` and `waits`; then closures. The
examples of this RFC and the spike's wrong programs become its tests.

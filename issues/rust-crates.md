# Rust crates in a Proverb program

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0228, accepted 2026-12-31
- **Blocks:** building the use of Rust crates in the compiler
- **Rules:** `rust.names`, `rust.rights`, `rust.rights.stated`, `rust.waits`, `rust.callbacks`, `rust.package`

## Question

Should a Proverb program be able to use Rust crates by the rules of
[RFC 0228](../design/rfcs/0228-rust-crates.md)? The choices inside it, each with the
option that the RFC's text follows:

## Options

1. **What a bundle of permissions is.** *Recommended:* an ordinary type alias for a tuple,
   as `type Rust = (Abort, Heap, ..)`. That works today and needs nothing new. The
   alternative is a permission of its own that is made from the others. It would have
   a name in errors, but would have to be taken apart to call anything else.
2. **A permission for I/O.** *Recommended:* accept one root, `Host`, for every effect on
   the operating system that no other root covers, and put it in `Rust`. The alternatives are all eight
   roots of [RFC 0019](https://github.com/nikhilgarg28/proverb/pull/115) (`Fs`, `Net`, `Clock` and so on), which `Rust`
   would then hold too, or none, so that no signature shows that Rust code writes a file.
3. **Fewer permissions for one function.** *Recommended:* the program may claim that a Rust
   function needs less, with a reason, as a trusted claim. The alternative is that every call needs all of them.
4. **Waiting.** *Recommended:* a Rust call may stop its thread without saying so, and the
   program lists the functions that are meant to wait. The alternative is `&mut Suspend` for every call. Rust could then not be
   called while a lock is held, and in a fiber each call would go to another thread.
5. **`use` for Rust items.** *Recommended:* `use rust::regex::Regex;`, since `rust` is a Proverb module that the
   compiler makes. The alternative is `import rust "regex" { .. }`, closer to the decision of 2026-12-23 that
   foreign code is named by `import`.
6. **Running code while building.** *Recommended:* cargo may run build scripts and macros of the crates
   in the Rust folder, since much of crates.io needs them. The alternative is to refuse crates that have them.

## Log

### 2026-12-31, project thread on Rust interop

Raised with the draft of the RFC, after the spike `spikes/rust-crates`
([PR 1194](https://github.com/nikhilgarg28/proverb/pull/1194)) used `regex` and `serde_json` from Proverb. Nikhil
has decided the order of the work with Rust and that a call needs a bundle of permissions. None of the choices above is decided.

### 2026-12-31 18:44Z, Nikhil decided options 1 and 2

A bundle is [a type alias for a tuple](../design/decisions/a-bundle-of-permissions-is-a-type-alias.md), and
[`Host` is accepted](../design/decisions/host-is-the-permission-for-other-effects.md) as one root and is part of `Rust`.
Option 4, waiting, is being discussed. Options 3, 5 and 6 are open.

### 2026-12-31 18:51Z to 18:54Z, Nikhil raised two ideas for options 3 and 4

- **Every call into Rust requires `Deadlock`.** It is in `Rust` already. A call then needs no `Suspend`, and `waits`
  is only for programs with fibers that want other fibers to go on.
- **Annotations on Rust functions decide the permissions, and are checked.** A function without one needs all of `Rust`. This
  would replace the trusted claim of option 3 with one that the compiler confirms, refuses, or reports as trusted if it can't tell.

A measurement for the second is in `spikes/rust-crates/effects` of PR 1194. Following the calls of the 65 functions that the
spike's programs use gave a full answer for 63. It rests on a list, trusted and not yet checked, of what functions of Rust's std do.
Neither idea is decided.

### 2026-12-31 19:11Z, Nikhil decided which imports may return text and slices

[Only those from Rust](../design/decisions/foreign-text-and-slices-are-returned-only-from-rust.md). `rust.types.slices` says so,
and proposes which element types may cross.

### 2026-12-31 19:21Z, Nikhil agreed to the direction for options 3 and 4

[A Rust function states its permissions in its source](../design/decisions/a-rust-function-states-its-permissions-in-source.md),
with `#[proverb::needs(..)]`. The claim is trusted. There is no list of waiting functions: a function asks for `Suspend`
in the same attribute. The defaults may change later. Options 5 and 6 are open.

### 2026-12-31 19:30Z, Nikhil decided option 6, and asked about option 5

[Cargo may run build scripts and macros](../design/decisions/cargo-may-run-the-code-of-crates-while-building.md). On option 5 Nikhil first
agreed to `use`, and in the same message asked what is gained and lost against `import`. The question had not said that `use` departs from
[the decision of 2026-12-23](../design/decisions/foreign-blocks-name-their-language.md). So it stays open until Nikhil answers with that in view. The proposal
is now: `import` where a person writes the declarations, `use` where the compiler makes the module.

### 2026-12-31 19:35Z, Nikhil decided option 5 and the version of Rust

[`use` names a module that the compiler makes](../design/decisions/use-names-modules-that-the-compiler-makes.md), and `import` stays for
declarations that a person writes. [Each release of Proverb fixes one version of Rust](../design/decisions/proverb-fixes-the-rust-version.md).
None of the six options is open now. The RFC as a whole still needs acceptance.

### 2026-12-31 20:35Z, Nikhil asked that async Rust functions work out of the box

The bridge should translate them. The RFC now proposes `rust.async`: an async function is called like any other and needs
`&mut Suspend`, and the bridge starts Tokio's runtime where a crate uses it. The spike does this on threads
([PR 1194](https://github.com/nikhilgarg28/proverb/pull/1194)). What a call gives when its fiber is cancelled is open until there are fibers.

### 2026-12-31 20:35Z, Nikhil put off the other direction

[Rust code that calls a Proverb function that waits comes later](../design/decisions/rust-calls-waiting-proverb-later.md). The RFC doesn't cover it.

### 2026-12-31 21:19Z, Nikhil decided how a program lists and builds Rust crates

[In `Proverb.toml`](../design/decisions/rust-crates-are-listed-in-the-manifest.md), in the scopes that other dependencies have. This takes the place of the
table `[rust]` with a folder. The RFC spells it `[dependencies.rust]` and `[dev-dependencies.rust]`. Nikhil also asked to start building.

### 2026-12-31 21:49Z, Nikhil decided where Cargo's lock is kept

[Inside `Proverb.lock`](../design/decisions/cargo-lock-is-kept-in-proverb-lock.md). An earlier draft of the RFC had a file `Proverb.rust.lock`.

### 2026-12-31, the bridge is in the compiler, and two rules changed

The build showed that `&mut [T]` can cross as a parameter for the call, which reading into a buffer needs, and that a method that
returns `&str` or `&[T]` from `self` can be an ordinary borrowing method. `rust.types.slices` and `rust.references` say so now. A package that uses
Rust crates needs `trusted` in the packages that depend on it, by the rule for all trusted code.

### 2026-12-31, commands, targets and types of other crates

Nikhil wants Cargo's own commands as `proverb cargo <cmd>`. The RFC now has `tree` and `update`, and `proverb bridge show` in place of
`proverb rust show`. A type of a crate that no package lists crosses if a function of a listed crate returns it. The Rust side is built for the
program's target, and `PROVERB_RUST` may name an installed Rust, for a machine without network access.

### 2026-12-31 22:57Z, Nikhil accepted the RFC

[RFC 0228 is accepted](../design/decisions/rfc-0228-accepted.md). In the same message Nikhil asked whether the command should be `bridge show` or `bridge status`, and
suggested commands such as `bridge generate`. The RFC now has all three.

### 2026-12-31 23:26Z, a second review, and 15 changes that Nikhil agreed to

A session without the author's context reviewed the RFC. It found a program that read freed memory through a Rust type with two lifetimes, and it was
reproduced and fixed in the compiler. [The 15 changes](https://github.com/nikhilgarg28/proverb/pull/1196#issuecomment-8267926565) are in the rules now. Two of them aren't
built: `rust.threads.stay`, which matters only once there are pools of fibers, and `Host`, which the compiler doesn't have yet.

### 2026-12-31 23:39Z, what any crate declares is trusted

Nikhil [didn't agree](../design/decisions/rust-crates-are-trusted-with-what-they-declare.md) that `#[proverb::needs(..)]` should count only in crates that are listed by their
path, since the program trusts the crate either way. It counts in every crate.

### 2027-01-01, two wrong results fixed

[The C spike](https://github.com/nikhilgarg28/proverb/blob/codex/rust-output/spikes/rust-output/C.md) found both. Two
Proverb libraries in one C program called the Rust functions of whichever came first, since the C functions of each
bridge had the same names. The names now have a part that depends on the packages, their Rust crates and what they use.
And `CARGO_PROFILE_RELEASE_PANIC=unwind` in the environment let a program go on after a panic in a thread of Rust's. The
bridge now sets the strategy where the environment can't change it, and the library refuses to build with another one.

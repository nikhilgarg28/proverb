# RFC 0016: Rust crates from Proverb

- **Status:** draft
- **Issue:** issues/rust-interop.md
- **Supersedes:** none

## Summary

A Proverb package can depend on a Rust crate. A generator reads the crate's
public API from rustdoc, and writes two things:

- a Rust crate, the *shim*, with one `extern "C"` function per bridged item;
- a Proverb module, `bridge.prvb`, with the Proverb types and declarations
  that call the shim.

Rust and Proverb types stay in separate universes. Every value crosses
through a small shared type system, the *wire*: the C ABI plus slices,
tagged unions, inline opaque bytes and tables of functions. The translation
of a Rust type to a Proverb type and a wire type is one function, defined
and proved in a Lean model, and it decides deterministically whether an item
crosses.

This draft proposes the direction, the mapping and the assumptions it
rests on. It proposes no specification rules yet: those come once the
decisions in [issues/rust-interop.md](../../issues/rust-interop.md) are
taken. What exists:

- a spike, `spikes/rust-interop/`, that bridges part of `regex` end to end,
  through the C and Cranelift backends, with closures both ways, and a
  benchmark;
- a Lean model, `spikes/rust-interop/lean/Bridge.lean`: the mapping, 29
  theorems (no `sorry`) and 100 checked examples;
- a survey that classifies the public API of the 100 most-downloaded crates
  with the model itself.

Nothing in the model has been checked against the compiler beyond the shapes
the spike uses.

## Motivation

Proverb has a C ABI but no libraries. The ecosystem it needs is in Rust:
regular expressions, JSON, HTTP, TLS, compression, time. A program should be
able to write:

```
// Proverb.toml
[rust-dependencies]
regex = "1"

// src/main.prvb
use rust::regex::Regex;

fn main() needs(Panic) {
    let re = Regex::new("[a-z]+[0-9]").unwrap();
    using h = "abc1 xyz2".lend();
    for m in re.find_iter(h) {               // Matches<r, h>: a handle that holds both lifetimes
        print(m.as_str());
    }
}
```

(The manifest section, the `rust::` path and the iteration are illustrative:
their syntax is not proposed yet.) The program gets Rust's code, at Rust's
speed, with Proverb's guarantees intact at the boundary: no Rust borrow
outlives what it borrows from, no Rust resource is leaked or freed twice, and
nothing unsafe crosses without a stated contract.

## Design

### Pipeline

```
Proverb.toml ──► generator ──► shim crate (Rust)  ──cargo──► libshim.a ─┐
                     │                                                    ├─► link
                     └──────► bridge.prvb (Proverb) ──proverb──► objects ─┘
```

- The generator reads rustdoc JSON, so a local crate works as well as one
  from crates.io.
- One shim per binary. Type identity across crates holds because every Rust
  type is handled inside that one shim.
- The shim calls each item with the types the generator expects. If the
  crate's real signature differs, rustc rejects the shim, and the generator
  maps the error back to the line it came from.
- A layout pass compiles small probes to record each inline type's size,
  alignment and drop glue, and the shim asserts them at compile time.
- The shim is built with `panic = "abort"`.

### Separate universes, one wire

A Rust type never becomes a Proverb type. It crosses in one of these forms:

| Form | When | Proverb sees |
|---|---|---|
| Scalar | integers, floats, `bool`, `char` | Proverb's own scalar |
| Handle | a Rust value Proverb does not look inside (`Regex`, `Vec<T>`, `String`) | a linear handle; freeing it runs Rust's drop |
| Inline | a `Copy` or `#[repr(C)]` value | Rust's bytes, held by Proverb |
| Mirror | a struct or enum with public fields, chosen in the notes | a Proverb struct or enum, converted at the boundary |
| View | a reference to a value with Rust's exact layout | a mode, or a `Ref<k, T>` |
| Trait value | a Proverb object Rust calls into | `Any<\|S: Tr\| Box<S>>` (RFC 0012) |

### The mapping

The model defines `mapSig E n d extra ps r`. A call into Rust and a callback
Rust makes use the same translation. Only who supplies `Alive(k)` differs:
the Proverb caller for a call, the trusted shim for a callback.

- **Lifetimes.** Rust's elision rules are applied first. A lifetime used
  once, as the outer reference of a parameter, is a call-scoped mode. Every
  other lifetime of the signature becomes a Proverb lifetime parameter `k`,
  and the reference becomes `Ref<k, T>`. A Rust value that borrows becomes
  a linear handle whose type names its keys, so the keys cannot end while it
  lives. `'static` and lifetimes only the result mentions are the caller's
  choice. Lifetimes related by an outlives bound share one key.
- **Generics.** Each instance the Proverb program uses gets its own shim
  function, at a `ToRust` or `FromRust` type. An instance may be a
  reference: its keys join the signature's.
- **Traits.** A Proverb object implementing a Rust trait reaches Rust as a
  trait value, through one Rust adapter type per trait that calls its
  dictionaries. Generic methods work because Proverb compiles them with
  dictionaries. Static methods and methods returning `Self` go through a
  proxy type per Proverb type. A Rust object reaching Proverb is a handle
  type implementing the Proverb version of the trait.
- **Exact layouts.** The model computes, for every Rust type, whether
  Proverb holds it with Rust's own bytes. Those cross by pointer: `&T`,
  `&[T]` and `&&T` are views. Everything else is converted.
- **Unsafe.** An `unsafe fn` crosses only with a contract. A raw pointer out
  of Rust is `Option<Ptr<T>>`, which grants nothing; a raw pointer into Rust
  needs a contract.

### What the model proves

| Theorem | Statement |
|---|---|
| `escapes` | In a result or field, nothing borrowed for the call escapes; every `Ref` or borrowing handle uses a key the parameters carry, or one the caller chose |
| `linear` | A Rust value owning a resource becomes a linear Proverb value |
| `wire` | The shim's wire shape is Proverb's layout of the type |
| `vtable_size` | A vtable has one entry per method it carries |
| `sig_sound`, `call_sound` | Any signature, either direction: wire shapes agree and the result borrows only what was lent |
| `instance_sound` | The same for every instance of a generic, references included |
| `mapProxy_sound` | A static proxy's methods are ordinary signatures |
| T5 family | What never crosses: call-scoped borrows in results, foreign lifetimes, unions as mirrors, closures without trait values |

### Coverage

Classified by the model, on the 93 crates of the top 100 that have a Rust
API (26,995 public functions, 492 public traits), with every assumption
below taken and `unsafe fn`s refused:

- 95.7% of functions cross, and 99.1% outside the four crates that bind the
  operating system (libc, linux-raw-sys, windows-sys, rustix). Of 1,159
  refusals, 1,146 are `unsafe fn`s.
- Proverb types can implement 425 of the 435 traits that outside crates may
  implement.
- 48 crates are portable in full: every function crosses and every trait is
  implementable. 33 of them export no macros. With a contract for every
  `unsafe fn`, 74 crates, 52 without macros. The model's baseline rules
  (every switch off) manage 2.

The spike's `README` and the model's `README` give the tables, the
ablations and every refusal.

### Assumptions

Each is one of three kinds:

- a baseline rule of the model (every switch off), whether or not bridgegen
  implements it yet;
- a switch in the model, for work not yet done;
- a trusted step in the shim.

The model's `README` lists all of them with what each rests on. The ones
that need an owner decision are in the issue. The trust each adds:

| Trusted | What |
|---|---|
| The shim | Generated Rust, checked by rustc against the crate. Its `unsafe` blocks are the ones the generator writes: handle tables, fat pointers boxed for Proverb, dictionary calls |
| The layout pass | Sizes and alignment of inline types, asserted at compile time |
| Contracts | One per `unsafe fn` and per pointer argument, written by hand or drafted from "# Safety" sections, and listed in the trust report |
| The wire ABI | That rustc's `extern "C"` and Proverb's backends agree on the shapes the wire uses (checked by the spike on x86-64 Linux for the shapes it uses) |

## Rules

None yet. The model is the precise statement of the mapping. Proposed rules,
for the package manifest (`[rust-dependencies]`), the generated module and
the trust entries, and their package cases, come with the next revision,
after the decisions in the issue.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | No new types in the language. Generated code uses handle types, `Ref`, `Any` (RFC 0012) and `ToRust`/`FromRust`, which must be derived traits with blanket implementations so trait values qualify (`gen.any.no-impl`) |
| Contracts, logic and proofs | Rust code makes no proofs. A bridged function's contract is what its signature implies, plus a contract for an `unsafe fn`. Proverb keeps no facts about opaque Rust values, so interior mutability cannot falsify a proof |
| Ownership and permissions | Handles are linear; borrows are `Ref`s with keys; capabilities a Rust function uses (allocation, I/O, panics) are not tracked yet and are an open question |
| Erasure and runtime behavior | Views are free. Mirrors, element-wise slices and `Cow` copy. A trait-value call is one indirect call |
| Modules, compilation and caching | The generator runs before Proverb compilation. The shim is cached by its inputs. The compiler reports each bridged generic's instance set |
| C interoperability | The wire is the C ABI plus four shapes. Trait values and `usize` need admission to `extern` signatures |
| Diagnostics | rustc's errors on the shim are mapped to the manifest line that caused them; a refused item names the reason from the model |
| Trust model and Lean model | The shim, the layout pass, contracts and the wire ABI are new trust entries. The bridge model is a separate Lean development; it does not touch the core model |

## Alternatives

- **A superset of Rust.** Proverb would compile Rust source itself. That
  means implementing Rust, and every proof would have to cope with Rust's
  `unsafe`.
- **Translating crates to Proverb.** Agents can translate small crates; it
  does not scale to the ecosystem or keep up with releases. It stays useful
  for crates the bridge covers badly (`unsafe`-heavy ones).
- **The C ABI by hand.** Works today and needs no design, but every user
  writes `extern "C"` shims and gets none of the guarantees.
- **A hand-written bridge in the style of `cxx`.** Users list each item on
  both sides. Precise, but the work scales with the API used.
- **One shared type universe.** Proverb types would be Rust types. Layouts,
  drop semantics and linearity differ, so every Proverb guarantee would need
  Rust's cooperation.

## Prior art

- [`cxx`](https://cxx.rs): a declared bridge between Rust and C++, with a
  shared set of types and generated shims on both sides. The wire here plays
  the role of `cxx`'s shared types.
- [PyO3](https://pyo3.rs) and [UniFFI](https://mozilla.github.io/uniffi-rs/):
  generated bindings from Rust to other languages, with handles for opaque
  objects and callback interfaces.
- [`erased-serde`](https://docs.rs/erased-serde): object-safe versions of
  serde's traits. The bridge generates the same erasure per trait.
- [`safer_ffi`](https://docs.rs/safer-ffi) and
  [`abi_stable`](https://docs.rs/abi_stable): layouts Rust promises across a
  C boundary, the basis of exact layouts here.
- Swift's C++ interop and Kotlin/Native's C interop: generated bindings
  from headers, with lifetimes approximated. Here lifetimes are tracked.

## Unresolved questions

All are in [issues/rust-interop.md](../../issues/rust-interop.md), with
recommendations.

**Implementation sequence.**

1. The manifest section and the generator, for the baseline mapping.
2. Lifetimes, once Proverb's handle types can name keys.
3. Generic instances, once the compiler reports instance sets.
4. Trait values and callbacks, after RFC 0012.
5. Contracts for `unsafe fn`, with their trust entries.

Each step is checked by package cases that build and run a crate through the
bridge, in both backends.

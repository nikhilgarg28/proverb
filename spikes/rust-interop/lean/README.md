# The bridge type system

`Bridge.lean` is the checkable definition; this page states it in prose and
lists every assumption it rests on. Most assumptions are work still to do:
the [TODO table](#todo-by-owner) sorts them by who does it.

With Lean 4.36 (the repo's toolchain):

```
lean Bridge.lean                     # definitions, 33 theorems, 132 example assertions (~40 s)

# coverage of six real crates, classified by the model itself
python3 survey.py SurveyData.lean <rustdoc json>...   # SurveyData.lean is checked in
lean -o Bridge.olean Bridge.lean && lean -o SurveyData.olean SurveyData.lean
LEAN_PATH=.:$(lean --print-libdir) lean Tally.lean
```

`survey.py` only reports what rustdoc says: lifetimes by name (`'a`,
`'static`, `_eN` for an elided input, `_out` for an elided result), whether
a signature's first parameter is `&self`, its outlives bounds, `Pin`, `Poll`,
`Arc`/`Rc`, `Cow`, `Path`/`OsStr`/`CStr` as themselves, `Copy` and
`#[repr(C)]` flags, sealed traits, a trait method's own type parameters and
`where Self: Sized`. Every rule is in `Bridge.lean`: elision and outlives
merging (`resolveSig`), std's traits (`Std`), erasure (`eraseMethod`), the
strategy of `Copy` and `repr(C)` types (`Env.strat`), sealed traits
(`implementable`), `unsafe fn`s (`mapFn`). The survey's remaining choices are
estimates, not rules: impl-level type parameters at `u32`, external types
opaque, `Pin<Box<T>>` written `Box<T>`, and a lifetime inside a trait's
arguments (`impl Iterator<Item = &'a T>`) left unresolved.

## Three type languages

| Language | What it is | Lean |
|---|---|---|
| Rust types | what rustdoc reports, elision resolved, paths resolved | `RTy`, `Lt`, `Env` |
| Proverb types | what the generated `bridge.prvb` declares | `PTy` |
| Wire types | the only shapes both compilers agree on | `Wire` |

The wire is the C ABI plus: slices `{data, len}`, tagged unions
`{u32 tag, union}`, inline opaque bytes, and vtables `{ctx, &table}`.

## One translation, both directions

`mapSig E n d extra ps r` maps any signature: a call into Rust (`toRust`), or
a callback or vtable method Rust calls (`toProverb`). `mapCall` is the first
case. The translation is the same both ways; only who supplies `Alive(k)`
differs:

| Direction | Supplies `Alive(k)` | Checks the result derives from the inputs |
|---|---|---|
| Proverb calls Rust | the Proverb caller, from its scopes | rustc, on the Rust signature |
| Rust calls Proverb | the trusted shim: a key fresh for the call (higher-ranked), or the key the object was lent under | Proverb's checker: the callback is generic in `k`, so it can only return what it was given |

### Lifetimes

The generator resolves every Rust lifetime of a signature (calls, closures,
fn pointers and trait methods alike) to an `Lt`:

| `Lt` | When | Proverb |
|---|---|---|
| `call` | used once, as the outer reference of a parameter | a mode `&T` / `&mut T`, borrowed for the call |
| `key k` | any other lifetime, after Rust's elision rules; lifetimes related by `'a: 'b` share one key | a lifetime parameter `k: Lifetime`; the reference is `Ref<k, T>` / `RefMut<k, T>` |
| `caller` | `'static`, or a lifetime only the result mentions | out of Rust: a lifetime parameter the caller instantiates with any lifetime it holds. Into Rust: `Ref<Static, T>` (S), else refused |

A method's receiver lifetime (`recvLt`) joins the keys its result may borrow.

| Position | Borrows | Where |
|---|---|---|
| `param d K` | a mode for the call, or (L) a `Ref` of a key | arguments |
| `result d K`, `field d K` | (L) only `Ref`s or borrowing handles of keys in `K`, or of the caller's choice | results; inside owned aggregates |

`K` is the keys the parameters (and receiver) carry, so a result can only
borrow what was lent.

### What signatures become (all assumptions)

```
// Rust                                                 // bridge.prvb
fn as_str(&self) -> &str                                fn as_str<k: Lifetime>(self: Ref<k, Regex>) -> Ref<k, str> needs(&Alive(k))
fn find_iter<'r, 'h>(&'r self, h: &'h str)              fn find_iter<r: Lifetime, h: Lifetime>(self: Ref<r, Regex>, h: Ref<h, str>)
    -> Matches<'r, 'h>                                      -> Matches<r, h> needs(&Alive(r), &Alive(h))    // linear, holds both keys
fn longest<'a>(a: &'a str, b: &'a str) -> &'a str      fn longest<a: Lifetime>(x: Ref<a, str>, y: Ref<a, str>) -> Ref<a, str> needs(&Alive(a))
fn names() -> Vec<&'static str>                         fn names<c: Lifetime>() -> RVec<c>              // c: the caller's choice
fn register(name: &'static str)                         fn register(name: Ref<Static, str>)            // a static, or Leaked<str>
fn wrap<T>(x: T) -> Vec<T>   at T = &'k str             fn wrap<k: Lifetime>(x: Ref<k, str>) -> RVec<k> needs(&Alive(k))
fn parse<T: FromStr>(&str) -> T                         one function per FromRust instance the program uses
fn retain<F: FnMut(&u32) -> bool>(&mut self, f: F)      f: a Proverb closure, behind a one-entry vtable
fn map_ref<F: for<'a> Fn(&'a S) -> &'a str>(.., f: F)   f: |k: Lifetime, s: Ref<k, S>, alive: &Alive(k)| -> Ref<k, str>
trait Lookup { fn name(&self, id: u32) -> &str; }       implemented by Proverb as fn name<k>(self: Ref<k, Self>, id: u32) -> Ref<k, str>
trait Replacer { fn replace_append(..); fn no_expansion(..) { None } }
                                                        a Proverb Replacer implements replace_append only
fn with_timezone<Tz: TimeZone>(&self, tz: &Tz)          TimeZone is not object safe: Tz is a Rust type (Utc, FixedOffset)
fn id(x: u128) -> u128                                  fn id(x: U128) -> U128                          // { lo: u64, hi: u64 }
```

## Assumptions

Every one is either a baseline rule or a switch in `Caps`. With all switches
off the model is the baseline, and every theorem holds under every
combination of switches. "Baseline" is the model's, not bridgegen's: the
spike's Python generator implements a subset of it (scalars, `&str`, handles,
`u128` halves).

### Baseline rules

| | Assumption | Holds because |
|---|---|---|
| A1 | rustc's `extern "C"` and Proverb's C and Cranelift backends pass scalars, pointers and C structs identically on the target | checked by the spike on x86-64 Linux for the shapes it uses |
| A2 | Proverb's `&str`/`&[T]` is a pointer to `{data, len}`. Today `len` is `u32` and Rust lengths are range-checked; with target-width lengths ([issue](../../../issues/target-width-slice-lengths.md), PR #101) the descriptor is Rust's and crossing is free | emitted C; run-time check |
| A3 | Proverb `str` is always UTF-8, as Rust's `&str` is, so neither side re-validates | Proverb's `str` invariant |
| A4 | Scalars agree: widths, two's complement, IEEE-754, `bool` is one byte holding 0 or 1. `usize`/`isize` are target width on both sides, so they cross as themselves (the spike's compiler still refuses them in `extern` signatures) | the target |
| A5 | `char` crosses as `u32`, validated toward Rust | shim check |
| A6 | A Proverb enum is `{u32 tag; union}` with tags in declaration order; a struct is the C struct of its fields in order | checked by the spike (C and Cranelift) |
| A7 | Every Rust value is trivially relocatable (moves are `memcpy`), the basis of inline storage | true of Rust except pinned values: those stay handles |
| A8 | The layout pass's sizes are rustc's for the pinned toolchain and target | asserted when the shim compiles |
| A9 | Proverb's `&` is not mutated during a call and `&mut` is exclusive, as Rust references require | Proverb's mode semantics |
| A10 | A linear handle is consumed exactly once, so Rust's drop runs exactly once | Proverb's linearity |
| A11 | Proverb keeps no logical facts about opaque Rust values, so interior mutability (`Cell`, atomics) cannot falsify a proof | by construction |
| A12 | Panics never unwind across: the shim is built with `panic = "abort"` | shim build profile |
| A13 | rustdoc reports every type's lifetime parameters and arguments; elided ones follow Rust's elision rules | rustdoc; `resolveSig` applies them |
| A14 | 128-bit values (`u128`, `i128`, `f128`) cross as two `u64` halves, split and joined arithmetically on each side: RFC 0009 makes no C ABI promise for Proverb's `u128`/`i128`, and Rust's `f128` has none. Proverb sees its own `u128`/`i128` | shim and generated Proverb code |
| A25 | `f16` crosses as its bits (`u16`) and `f128` as its bits (`u128`) unless Proverb gains those floats (switch F) | — |
| A26 | A raw pointer returned out of Rust is `Option<Ptr<T>>` in Proverb: an address that grants nothing, since every access through a `Ptr` needs a permission. A raw pointer passed into Rust is refused unless the function has a contract (C) | `Ptr`'s rules (chapter 9) |
| A27 | An `unsafe fn` is refused unless it has a contract: a precondition the Proverb caller proves, written per function as a trusted declaration (and listed in the trust report). A contract also states which permission each pointer argument carries | contracts written by hand or drafted from "# Safety" sections |
| A28 | Exact layouts (`RTy.same`): Proverb holds these Rust values with Rust's own bytes, so a pointer to one, or to a run of them, is a view: scalars except `char` and 128-bit values; references to sized values (and with W to `str`/slices); arrays of such; inline values; `#[repr(C)]` structs and enums whose fields all qualify. `&[T]`, `&&T` are views exactly for these | A6, A7 |
| A15 | `Cow<'_, T>` crosses by `into_owned()`: a copy when it borrows, so its lifetime never crosses | shim conversion |
| A16 | A method with a default body is not implemented by a Proverb object: the shim's impl keeps Rust's default | Rust's trait defaults |
| A18 | A Rust trait object lent to Proverb (`fn source(&self) -> Option<&dyn Error>`, a callback's `&dyn Debug`) crosses boxed: the shim puts the fat pointer in a box and Proverb holds a handle (a borrowing handle when the borrow outlives the call), so Rust's unstable fat-pointer layout never crosses | shim; one allocation per returned object |
| A19 | A Rust fn pointer returned to Proverb is a handle the shim calls, one trampoline per signature | shim |
| A20 | `Pin<&mut T>` is `&mut T` on a handle, and `Pin<Box<T>>` is `Box<T>`: the shim stores every `!Unpin` value as `Pin<Box<T>>` and never inline, so Proverb never moves it | layout pass: inline only for `Unpin` types |
| A21 | `Poll<T>` is shaped like `Option<T>` | shim conversion |
| A22 | `Arc<T>` and `Rc<T>` cross as `Box<T>` does: a handle; `Arc<dyn Tr>` built from a Proverb object wraps the proxy | shim |
| A23 | `&Path` and `&OsStr` cross as `&str` (Unix: assumed UTF-8, checked toward Proverb); `&CStr` as bytes with the NUL checked | shim check; Windows paths need a bytes form |
| A24 | `dyn Tr + 'a` from Rust is a borrowing handle holding `a`; `dyn Tr` without a bound is `'static` and owned | Rust's object lifetime defaults |

### Switches

| | Assumption | Rests on |
|---|---|---|
| **L** `lifetimes` | Rust lifetimes become Proverb `Lifetime` parameters. A keyed reference is `Ref<k, T>`; a Rust value that borrows is a linear handle whose type lists its keys, so they cannot end while it lives. A generated function needs `&Alive(k)` for every key its parameters or result mention (`callNeeds`), because Rust may read through any of them. rustc still checks the Rust signature in the shim | L1 the library's `Ref`, `RefMut`, `Alive`, `Lend held` and `life.lend.several` (exist); L2 handle types parameterised by keys; L3 shortening a caller-chosen lifetime to one the caller holds is sound (Rust allows the caller any lifetime) |
| **L·callbacks** (with L, N7) | Callbacks and vtable methods use the same translation. Their keys are fresh per call (higher-ranked) or the object's lending key, supplied by the trusted shim | L4 surface closures already quantify over `k: Lifetime` (`life.scope`, the `callback-signature` test). **Open:** core function pointers (`fn(M T, ..) -> T`) are not generic; whether a lifetime-generic closure reaches the core checker with its quantifier, or the core needs function-pointer types generic over a logical parameter, is not yet known |
| **G** `toRust` | A generic signature is mapped per instance, after substitution (`mapInstance`), at the instance set the compiler reports. Instances include references: their keys become the signature's keys. `T: Tr` for a crate trait is a Proverb object behind a vtable; if a Proverb object cannot implement `Tr` (not object safe, unknown), `T` is instantiated only at Rust types implementing it, never for `Fn` traits. `AsRef<str>`, `Into<String>` take `&str`; `AsRef<[u8]>` takes `&[u8]`. rustc checks each instance's bounds | G1 the compiler hands the generator its instance set; G2 a Rust type named as an instance has a handle in Proverb |
| **N7** `closures` | A Proverb closure crosses as `{fn, ctx}` behind a one-entry vtable; `FnOnce` is called once, by value. With L, `&'a dyn Tr` kept by Rust is a `Ref<k, T>` whose `ctx` stays valid while `k` is alive | function-pointer values and `ctx` parameters in the compiler |
| **S** `statics` (with L) | A `'static` borrow into Rust is a `Ref<Static, T>`: from a Proverb static (its memory never moves or frees, so the reference stays valid even if `Static` were ended), or from a value explicitly leaked into Rust (`Leaked<T>`, `Box::leak`) | S1 a library rule: a static place gives `Ref<Static, T>`; S2 `Leaked<T>` in the bridge runtime |
| **P** static proxies (with G) | A Proverb type implements a trait that is not object safe because of static methods or `-> Self` (`Default`, `FromStr`, `Clone`, a codec's `read`, operators) through `impl Tr for PvT`, each method calling an exported Proverb function. Used where Rust is generic over `T: Tr`, never behind a vtable (`implementable`, `mapProxy`) | exported Proverb functions per implemented trait |
| **E2** erasure | A generic method whose type parameters appear only as `&T`/`&mut T` in its inputs, never in its result, each with one non-`Fn` trait bound, is implemented by Proverb with `&dyn Bound` / `&mut dyn Bound`: `Hash::hash<H: Hasher>(&self, &mut H)` becomes `hash(&self, &mut dyn Hasher)`, a Rust object lent for the call. The shim's generic impl coerces | rustc's unsizing coercion; the bound must be object safe (the model checks it) |
| **W** `wideLen` | Proverb's `str`/slice length is `usize` (PR #101), so `Ref<k, str>` and `Ref<k, [T]>` are Rust's `&str` and `&[T]` bit for bit: a reference to one (`&&str`, `&mut &mut [u8]`) and a slice of them (`&[&str]`) are views | target-width lengths |
| **N2** `never` | Proverb's `!` may be a declared result | `!` as a result type |
| **F** `halfQuad` | Proverb has `f16` and `f128` (IEEE binary16 and binary128); `f16` is a view, `f128` still crosses in halves | the two float types |
| **D** `anyValues` | Proverb trait values (RFC 0012, trait values written `Any<\|S: B\| Body>`): a Proverb object reaches Rust as a trait value, through one Rust adapter type per trait that calls its dictionaries. Generic methods are compiled with dictionaries, so traits with generic methods (serde's `Serialize`, `Visitor`; `Hash`; `anyhow::Context`) are implementable, behind a vtable or through a static proxy. A callback given `impl Tr` receives a Rust value behind a handle. A Rust object reaching Proverb is a concrete handle type implementing the Proverb version of the trait; an `Any` of it has a constant dictionary, so `Durable` (RFC 0012) always holds for bridge-made values | RFC 0012; a dictionary layout the shim can read; the bridge's Proverb versions of Rust traits carry `type Needs` so a borrowing Rust object fits `Needs = Alive(k)` |
| **C** `contracts` | Set per function by `mapFn` when it has a contract: raw pointers into Rust become `Ptr`s whose permissions the contract states | contracts (A27) |
| **N8** `inlineSlices` | Subsumed by exact layouts (A28): an inline `T` has Rust's layout, so `&[T]` is a view. The switch no longer changes anything | — |
| **N9** `copySlices` | `&[T]` of any other mapped element crosses element by element: handles cloned into a temporary `Vec<T>`, mirrored values converted, `Ref` descriptors rebuilt; `&mut` copies back | clones; address identity is lost |
| **N10** `mutStr` | `&mut str` crosses like `&mut [u8]`; safe Rust keeps it UTF-8 | — |

## TODO by owner

What the switches, and the rest of this page, ask of each part of the project.

| Owner | Work | For |
|---|---|---|
| Language | Target-width `str`/slice lengths ([issue](../../../issues/target-width-slice-lengths.md)) | A2: zero-copy `&str`/`&[T]`, `Ref<k, str>` inside Rust containers |
| Language | `!` as a declared result | N2 |
| Language | `usize`/`isize` in the extern ABI (A4) | exact integers |
| Language | `f16` and `f128` | F |
| Language | RFC 0012 (trait values), with a specified dictionary layout and room for trait values in the bridge's `extern` signatures | D |
| Language | Function-pointer values and closures passed as values | N7 |
| Language (to confirm) | Lifetime-generic closures checked by the core with their quantifier, or core function-pointer types generic over a logical parameter | L·callbacks |
| Language | Threading rules: a perm or class for `Send`/`Sync` | thread-safe handles (gap A17 below) |
| Library | `Ref<Static, T>` from a static place | S1 |
| Library | Outlives evidence: lend `Alive(a)` itself to get a nested `b`, plus a trusted Shorten rule `Ref<a, T>` + `Ref<b, Alive(a)>` → `Ref<b, T>`. Lets code with two keys call a function whose lifetimes were merged, and lets `'a: 'b` become evidence instead of a merge | combining references from different lifetimes |
| Compiler | Report each bridged generic's instance set to the generator | G1 |
| Compiler | Handle types parameterised by lifetimes (`Matches<r, h>`) in generated declarations | L2 |
| Bridge runtime | `U128`/`I128`, `Leaked<T>`, `Cow` by `into_owned()`, `Box::pin` storage for `!Unpin` values | A14, S2, A15, pinned handles |
| bridgegen | Everything in the model: keys, `Ref`, borrowing handles, per-instance shims, defaults (A16), callbacks with keys, Rust-type instances, kept trait objects | the switches |
| bridgegen | Static proxies (`impl Tr for PvT`), erasure of reference-only generic methods, boxed Rust trait objects, fn-pointer trampolines, pinned storage | P, E2, A18–A22 |
| bridgegen | One Rust adapter type per trait over Proverb dictionaries; Proverb handle types that erase Rust generic arguments (a generated `erased-serde`) | D |
| Contracts | A contract format for `unsafe fn`s and pointer arguments, drafted from "# Safety" sections and reviewed | A27 |
| bridgegen | Rust twins for derives: a Rust copy of a Proverb type with `#[derive(Serialize, ..)]` run by rustc in the shim | serde and other derives on Proverb types |
| bridgegen | Shim-side impls of traits with generic methods over a non-generic Proverb method (`Hash` via bytes, `Serialize` via a value tree) | Proverb types in Rust's generic code |

## Coverage on six crates

Public free functions, inherent methods and trait-impl methods of regex,
serde_json, chrono, uuid, indexmap and url (2,627), classified by `mapFn`
itself. Survey choices: impl-level type parameters are instantiated at
`u32`, a local `Copy` or `#[repr(C)]` type is inline, external types are opaque.

| | Cross |
|---|---|
| Baseline rules | 1199 (45%) |
| + L + G + N7 | 2546 (96%) |
| All assumptions | 2623 (99.8%) |

The four left: two serde_json methods taking serde's `&dyn Expected` (a
trait in `serde_core`, which the survey does not read), indexmap's
`get_disjoint_mut` (bounded by `equivalent::Equivalent`, likewise), and
uuid's `unsafe fn new_unchecked`.

## Coverage on the top 100 crates

The 100 most-downloaded crates on crates.io (December 2026), less the 7
`windows_*` import-library crates, which have no Rust API: 93 crates,
26,995 functions (free, inherent, trait-impl), 492 public traits, 103
exported macros. `top100/` has the crate list, the build script and the
results; `TallyTop.lean` and `Dump.lean` produce them from the rustdoc JSON.
An `unsafe fn` counts as refused unless stated otherwise.

| | Free fns | Inherent | Trait impl | All |
|---|---|---|---|---|
| Baseline | 42% | 60% | 57% | 15,300 / 26,995 (57%) |
| All assumptions | 62% | 98% | 99.4% | 25,836 / 26,995 (95.7%) |
| All, without the OS-binding crates (libc, linux-raw-sys, windows-sys, rustix) | 98.6% | 98.4% | 99.4% | 23,342 / 23,555 (99.1%) |

Removing one assumption from "all": L −7,966, G −3,801, N7 −534, W −168,
N9 −194, W and N9 together −386, S −169, D −1 (D matters for traits, below).

Of the 1,159 refusals, 1,146 are `unsafe fn`s without a contract (946 in the
OS-binding crates). The other 13: iterators whose `Item` borrows (5, a survey
gap), `impl Trait` nested inside an argument (3), traits missing from the
survey's tables (3), `DynDigest::box_clone` and a rustls callback method that
are not object safe (2).

A Rust-made `impl Tr` result is a concrete value behind a linear handle, so a
method taking `self` by value is a call that consumes the handle (syn's
`meta::parser`, whose `Parser` methods all take `self`).

Traits a Proverb type could implement: 425 of the 435 that are not sealed (57
are sealed: no crate outside their own can implement them). 336 behind a
vtable by their methods alone, supertraits' methods included; the rest
through static proxies, erasure and trait values. The 10 left: 3 with a
method neither a vtable nor a proxy can carry (`DynDigest::box_clone`,
rustls's `SupportedKxGroup` and `Prf`), 3 with raw pointers in a method, 2
recursive rustls traits (the model has no cycle check), 2 missing from the
survey's tables.

### Crates portable in full

A crate is portable in full when every public function crosses and Proverb
can implement every public trait that outside crates may implement. Of 93
crates, 9 export only macros (proc-macro crates such as `serde_derive`).

| | Every function crosses | And every trait | Of those, exporting no macros |
|---|---|---|---|
| Baseline rules | 3 | 2 | 1 |
| All rules, without trait values (D) | 49 | 43 | 31 |
| All rules | 49 | 48 | 33 |
| All rules, a contract for every `unsafe fn` | 77 | 74 | 52 |

What stops the 10 crates in the last row: survey gaps (iterator item
lifetimes in `cc`, `clap_lex`; `serde_json`'s `Expected` trait), nested
`impl Trait` arguments (`time`, `tokio`, `rustls`), the 10 traits above
(`digest`, `block_buffer`, `rustix`, `futures_task`, `rustls`). Exported macros (31 crates) need their own path:
derives through Rust twins, expression macros rewritten as Proverb macros.

## Rust's type grammar, case by case

Every form of the Rust Reference's `Type` grammar, and the trait features a
bridged signature can use.

| Form | Status |
|---|---|
| `bool`, `char`, integers, `f32`, `f64` | baseline; exact layout except `char` (A28) |
| `u128`, `i128` | Proverb's own (RFC 0009), two halves on the wire (A14) |
| `f16`, `f128` | bits by default (A25); Proverb floats with F |
| `!` | N2 |
| `()`, tuples | baseline |
| `[T; N]`, literal `N` | baseline; const-generic `N` per instance (G; not modelled) |
| `str`, `[T]`, `dyn Tr` (unsized) | behind a reference or a `Box`/`Rc`/`Arc` only |
| `&T`, `&mut T` | baseline as a mode; L as `Ref<k, T>` |
| `&&T` | L: a pointer to a `Ref`; an inner `&str`/`&[T]` needs W |
| `&[T]` of non-scalars | a view when the element has Rust's layout (W for `&[&str]`); else N9 element by element; generic elements per instance |
| `&Path`, `&OsStr`, `&CStr` (std DSTs) | A23 |
| `*const T`, `*mut T` | out of Rust: `Option<Ptr<T>>` (A26); into Rust: with a contract (A27) |
| Paths to structs, enums, unions, with lifetime and type arguments | baseline (handle, inline or mirror); with L borrowing handles |
| Type aliases, `Self`, generic parameters | resolved; G per instance |
| `<T as Tr>::Assoc` | G per instance |
| `impl Tr` argument | vtable, or Rust-type instances (G) |
| `impl Tr` result | opaque handle capturing every input key |
| `impl Tr + use<..>` | treated as capturing every input key (stricter) |
| `dyn Tr`, `dyn Tr + Send + Sync` | Proverb object into Rust (vtable); Rust object as a handle. `Send`/`Sync` untracked (A17) |
| `dyn Tr + 'a` | A24: a borrowing handle holding `a` |
| `&dyn Tr` of a Rust object | A18: boxed; a callback's `&dyn Tr` parameter is a Rust object, a call's is a Proverb object |
| `Arc<T>`, `Rc<T>` | A22: as `Box<T>` |
| `fn(A) -> R` | argument: a Proverb function; result: a handle (A19) |
| `for<'a> fn(&'a T) -> &'a U`, `for<'a> Fn(..)` | L with callbacks |
| `unsafe fn`, `extern "ABI" fn`, `...` (variadic) pointers | out (unsafe); the survey does not read ABI qualifiers |
| `Pin<P>` | A20: `Pin<&mut T>` modelled; `Pin<Box<T>>` written `Box<T>` by the survey |
| `_`, macros in type position | never in a signature rustdoc reports |
| Generic arguments: lifetimes, types, consts, `Assoc = T`, `Assoc: Bound` | lifetimes and types modelled; consts and associated-type constraints per instance (`Iterator<Item = T>` only in the survey's table) |
| HRTB `for<'a>` in bounds | L with callbacks |
| `T: 'a`, `'a: 'b` | merged keys |
| `T: ?Sized` | per instance (`T = str` substitutes to `&str`) |
| Traits: supertraits, default methods | modelled (A16) |
| Traits: associated types | per instance; not modelled in vtables |
| Traits: GATs (`type Item<'a>`) | out of the model |
| Traits: associated consts, static methods, `-> Self` | P: static proxies |
| Traits: generic methods | with D, through dictionaries; E2 without D when reference-only |
| Traits: `async fn` / `-> impl Trait` in traits | Rust objects through Rust-type instances; a Proverb implementation is out |
| Auto traits, `unsafe trait`, negative impls | untracked (A17) |
| Closures, fn items (unnameable) | through `impl Fn` / generics |

## Theorems

| | Statement | Lean |
|---|---|---|
| T1 | In a result or field, nothing borrowed for the call escapes, and every `Ref` or borrowing handle uses a key the parameters carry, or one the caller chose | `escapes` |
| T2 | A Rust value owning a resource becomes a linear Proverb value | `linear` |
| T3 | The shim's wire shape is Proverb's layout of the type; inline storage is well formed; a `Ref` is a pointer | `wire` |
| T4 | A vtable has one entry per method it carries: all for a Rust object, those without a default for a Proverb one | `vtable_size` |
| T5 | A call-scoped borrow never reaches a result or field (except a copied scalar); a borrow of a key no parameter carries never crosses; without L nothing that borrows crosses; unions are never mirrored; closures need N7 | `call_borrow_refused`, `foreign_lifetime_refused`, `lifetimes_need_L`, `union_not_mirrored`, `closures_need_N7` |
| — | Any signature, either direction: arguments and result agree on wire shapes, and the result borrows only keys the parameters or receiver carry | `sig_sound`, `call_sound` |
| — | The same for every instance of a generic, references included | `instance_sound` |
| — | A static proxy's methods are ordinary signatures | `mapProxy_sound` |

## Outside the model

Not types, or not yet modelled. None appears in the six crates' functions;
each matters for some crates.

| | What | Workaround, or why not |
|---|---|---|
| A17 | **Gap:** thread safety. A handle to a `!Send` Rust type (`Rc`) could move between Proverb threads | needs Proverb's threading rules |
| — | Unsafe contracts: `unsafe fn`, raw pointers, unions | only as trusted declarations, never checked |
| — | Proverb implementing a Rust trait with generic methods (`Serialize`, `Hash`) | shim-side impl over a non-generic Proverb method, or a Rust twin with a derive |
| — | Macros: `macro_rules!` and proc macros | derives via Rust twins; expression macros (`vec!`, `format!`, `json!`) rewritten as Proverb macros; macros that rewrite Rust code (`#[tokio::main]`) are out |
| — | Pinned values (`!Unpin`, futures) stored inline | never: always handles (A20) |
| — | Async | first by `block_on` in the shim; Proverb-driven polling needs wakers (`Send + Sync`, A17) |
| — | Variance below the outer key, outlives as a relation | merged keys today; outlives evidence in the library (TODO) |
| — | Lending iterators and associated types generic over a lifetime (`type Item<'a>`) | Proverb associated types with a key parameter (`Scope::Inside<k>` suggests they exist; unchecked) |
| — | In the survey: an iterator's `Item` lifetime is not tied to the method's keys | survey approximation |
| — | Pin, Poll, `Arc<dyn>`, std DSTs and erasure (A20–A23, E2) are applied by the survey, not the model | the model sees their results |
| — | Recursive traits (a method returning a boxed object of its own trait) | no cycle check: the mapping runs out of fuel |
| — | Runtime conversions (narrowing, copy-in/copy-out, `U128` halves) | named, not modelled as behaviour |
| — | `WireOf` against the real compiler | confirmed by the spike for some shapes only; function pointers and vtables cannot be emitted yet |
| — | `bridgegen.py` | implements the baseline only, and is not derived from the model |

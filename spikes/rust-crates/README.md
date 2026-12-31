# Can a Proverb program use a Rust crate as it is?

**Question.** Can Proverb use a crate from crates.io or a local folder, with no
binding written by hand, and keep its own checks? Proverb is the program and
Rust is a leaf.

**Answer.** Yes, for `regex`, `serde_json`, `HashMap<String, u32>` and a local
crate with traits, callbacks, a borrowing iterator and an error enum. A program
adds the crate to `rust/Cargo.toml` and writes `use rust::regex::Regex;`. It
needs one small change to the compiler (`compiler.patch`). This is a prototype
on one Mac, with the Cranelift backend.

| What was tried | Result |
|---|---|
| `words`, with the local crate `wordbook` | runs; 0 leaks |
| `crates`, with `regex`, `serde_json` and `HashMap` | runs; 0 leaks |
| 11 wrong programs and 3 right ones (`mistakes.py`) | 9 refused by Proverb, 2 end the program as they should, the right ones run |
| Everything on the types that a program reaches from `Regex`, `RegexBuilder`, `Value` and `Number` | 158 functions cross and build on both sides; 8 don't |
| A small, typical program for each of 15 popular crates (`reach.py`) | all run; 8 needed no Rust of their own ([table](#fifteen-crates)) |
| `waits`, with an async crate on Tokio ([below](#async-functions)) | runs, 40 times out of 40 |
| Asking rustc and printing the bridge again | 0.2 to 0.3 s |
| Building the bridge again | 0.1 to 0.5 s |

The count leaves out functions that belong to no type, such as `from_str`, and
does not run the 158 functions.

## How it works

`bridge` runs cargo on `<package>/rust` with itself in the place of rustc, so it
asks rustc about types and never parses Rust. It prints only what the program
names. For each function it prints a C function in Rust, a C header, and a
Proverb function on top of the C boundary of RFC 0115.

- A Rust type is a handle that Proverb frees. A lifetime in it is a key, so
  `Iter<'a>` is `Iter<k>` and its methods need `&Alive<k>`.
- A type with only public numbers is the same type in Proverb, copied across.
- A type parameter gets one function for each type that fits: `get`,
  `get_usize`. The program names other instances in `rust/src/lib.rs`, which is
  ordinary Rust and also holds what needs a macro.
- Every call needs `Rust`, now `(Abort, Heap, Globals, Spawn, Deadlock)`.
- A handle has `Send` if rustc says that the type is `Send` and `Sync`.
- A panic ends the program.

**Lifetimes are checked by rustc.** Beside each C function the bridge prints
one in safe Rust with exactly the lifetimes that Proverb is told, whose body
makes the call. rustc refuses it if a claim is wrong. With the bridge's own
rules turned off, this alone refused to pass text for the call to a function
that takes `&'static str`.

```rust
fn check11_iter<'k1>(a0: &'k1 Book) -> Iter<'k1> { <Book>::iter(a0) }
```

What is trusted: the crate, rustc, and the 2,000 lines of `bridge` that turn a
value into C values and back.

## Sharp edges

In Proverb, today:

- `str` has no `as_bytes` and no `==`, and `saturating_add` has no body.
- An imported C function can't return `&str` or a slice (`compiler.patch`), and
  `f64` and `char` can't be compared with a header, so both cross as numbers.
- `[native.*]` has no static library and no search folder.
- A closure can't be passed. The program implements a one-method trait.
- A callback can't have `needs`, so it can't abort or call Rust.
- Two instances of one type can't have methods of the same name, so each
  instance is a type of its own: `HashMap_String_u32`.
- Variants have no named fields, so `BadCount { line }` is `BadCount(line)`.
- `#[derive(!Send)]` is accepted and does nothing. PR 1202 refuses it and has a marker `OneThread` instead. A first version of the bridge
  relied on it, so a type with an `Rc` inside could go to another thread.
- No permission stands for I/O, so a crate that writes files says nothing.

In the bridge:

- A `&mut` that Rust returns, such as `&mut Value`, has only the methods that
  borrow it for the call, and can't be passed on. Lending the handle itself with
  `&mut`, as a first version did, let a program move it out and use it later.
- An enum that owns something, such as `serde_json::Value`, is a handle: no
  `match`.
- Left out, with a reason: `i128` and `u128`, const parameters, callbacks that
  take or return an owned value or a reference to one, `unsafe`,
  `impl Trait` results, `'static` values, and functions with two type
  parameters.
- `'static` values: none of the 8 functions left out needed one.
- The C functions have a `Cargo.lock` of their own, so versions could differ
  from those of `rust/Cargo.lock`.

## Fifteen crates

The columns after the crate: lines of Rust that the program had to write in
`rust/src/lib.rs`, and how many functions cross, of all public functions on the types
that a program reaches from the ones it names. What crosses was compiled on the Rust
side; only what the programs call was run.

| Crate | Rust lines | Cross | Don't | What the program does |
|---|---|---|---|---|
| `semver` | 0 | 13 | 0 | parses versions and matches a range |
| `uuid` | 0 | 73 | 35 | makes and parses ids |
| `url` | 0 | 64 | 5 | takes an address apart and changes it |
| `chrono` | 0 | 350 | 21 | counts days, formats a date |
| `base64` | 1 | 33 | 5 | encodes and decodes |
| `sha2` | 0 | 25 | 0 | hashes text |
| `csv` | 1 | 250 | 3 | reads rows |
| `toml` | 0 | 106 | 2 | parses a table and looks a key up |
| `flate2` | 3 | 27 | 2 | packs and unpacks |
| `indexmap` | 2 | 122 | 49 | keeps a map in order |
| `num-bigint` | 0 | 80 | 4 | 2 to the power of 100 |
| `rand` | 0 | 31 | 8 | seeds two generators |
| `clap` | 2 | 449 | 119 | builds a command and parses a line |
| `rayon` | 2 | 20 | 17 | sums in parallel, all of it in Rust |
| `tokio` | 18 | 54 | 14 | a server and a client, all of it in Rust |

Together 1697 cross and 284 don't, 86%. Some of the 1697 are one Rust function for two
types, such as `&str` and `String`. Counted once, 1488 cross and 284 don't, 84%. Eight programs ran the first time. The rest needed:

- `use rust::rand::Rng;` gives a type the methods of that trait, as in Rust.
- Type parameters with a default take it, and `impl Into<Arg>` takes an `Arg`.
- A result like `DelayedFormat<StrftimeItems<'a>>` has the lifetime of the inner type.
- Text that has to live forever (`impl Into<Id>` in `clap`) is no longer offered;
  rustc refused it before. `clap` needs its feature `string`.
- Types from a crate that `rust/Cargo.toml` doesn't list, at the version in `Cargo.lock`.

What still needs a wrapper in Rust: generic calls where the caller picks the type (126
of the 284), `&mut [u8]` and slices of other elements, closures that Rust keeps, and
everything `async`.

In Proverb these programs ran into: no `b".."`, `&f(x)` can't be passed directly, a
returned borrow can't be bound with `let`, and `str` has no `==`.

## Async functions

An `async fn` crosses like any other function, and the program calls it like any
other: nothing to start, nothing to await.

```rust
pub async fn fetch(&self, line: &str) -> Result<String, FetchError>            // Rust
```
```
pub fn fetch(&self, line: &str) -> Result<String, FetchError>                  // Proverb
    needs(&Rust, &mut Suspend)
```

- **What counts:** `async fn`, a function that returns `impl Future`, and one that
  returns a boxed future. A future with a name, such as `JoinHandle<T>`, is a value
  with the method `wait`.
- **Waiting:** the bridge polls the future on the caller's thread and lets the thread
  sleep until the future says it can go on. The future never leaves the call, so it
  may borrow from the caller and needs no `Send`. rustc checks the lifetimes in the
  same way, with an `async fn` in the place of `fn check11_iter`.
- **Two at once:** start two threads.
- **Tokio:** its sockets, timers and tasks only work inside its runtime. If Cargo.lock
  has Tokio, the bridge starts one runtime at the first call of a function whose
  crate uses Tokio, also through other crates. Functions that aren't async need it
  too, since they may call `tokio::spawn`. Without it the program ends with "there is
  no reactor running", which was tried.

`waits` runs `pages`, a small crate written as usual: a server and a client over a
socket, a timeout, a borrowing result, a boxed future and a `JoinHandle`. It also
has one Proverb thread wait on a Tokio channel while another sends. `waits.py`
checks that a wrong sum and a call without `Suspend` are noticed.

**How much of Tokio crosses.** `tokio-survey` names its types for sockets, files, channels,
locks and timers (`RUST_BRIDGE_SURVEY=1`). Of all their functions 623 cross and 91 don't, 87%. Of
those that are async, 106 cross and 23 don't. With 18 methods of the traits
`AsyncReadExt`, `AsyncWriteExt`, `AsyncBufReadExt` and `AsyncSeekExt` that aren't for
numbers, 118 cross and 29 don't, 80%. The 29:

- 9 take `&mut [u8]`, such as `read` and `recv`
- 5 take two paths (`fs::write`, `fs::copy`), and `lookup_host` was refused for its lifetime
- 5 take a `BufMut` or `Buf`, and one a list of slices
- 8 take a closure or another future: `timeout`, `spawn_blocking`, `async_io`

The methods of these traits return futures whose types nobody can name. The bridge waits
for those too.

Not done:

- A wait blocks a whole thread, as Proverb has no fibers on `main`. With fibers the
  signature stays, and only the function `wait` in the bridge changes.
- No call can be cancelled. A crate's own timeouts work.
- Streams, async callbacks, async methods of traits that the program implements, and
  runtimes other than Tokio weren't tried. Nor was any published async crate but Tokio.
- The runtime has Tokio's usual settings, and tasks that still run when `main` ends
  are lost, as in Rust.

## Permissions in the Rust source

`#[proverb::needs(Heap, why = "only counts")]` on a function of the Rust folder says
what a call needs, in place of all of `Rust`. The attribute comes from the small
crate [needs/](needs/src/lib.rs), so plain `cargo build` accepts it. A function of another crate gets
a wrapper: `is_match` in `crates/rust/src/lib.rs`. `annotations.py` tries ten cases, and all do what they should.

- The claim is trusted: its reason is in the generated declaration.
- A function that returns a handle needs `Heap` and `Abort`, since the bridge puts the value in a box.
  One that takes a callback can't have less than `Rust`. Neither can a method of a trait.
- What waits for a future needs `&mut Suspend` too, whatever the attribute says ([below](#async-functions)).
- Dropping a handle still needs all of `Rust`.

## What a Rust function can do

[effects/](effects/README.md) follows the calls of each function that the programs use
and says which permissions it needs: 63 of 65 are fully answered.

## Run it

```sh
git apply spikes/rust-crates/compiler.patch   # from the root; then build proverb
rustup component add rustc-dev llvm-tools
PROVERB=<proverb> sh run.sh words
PROVERB=<proverb> sh run.sh crates
python3 mistakes.py <rust-bridge> <proverb> <folder to work in>
python3 annotations.py <rust-bridge> <proverb> <folder to work in>
python3 reach.py <rust-bridge> <proverb> <folder to work in>
RUST_BRIDGE_SURVEY=1 <rust-bridge> crates     # every method, not only those used
```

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
- `#[derive(!Send)]` is accepted and does nothing. A first version of the bridge
  relied on it, so a type with an `Rc` inside could go to another thread.
- No permission stands for I/O, so a crate that writes files says nothing.

In the bridge:

- A `&mut` that Rust returns, such as `&mut Value`, has only the methods that
  borrow it for the call, and can't be passed on. Lending the handle itself with
  `&mut`, as a first version did, let a program move it out and use it later.
- An enum that owns something, such as `serde_json::Value`, is a handle: no
  `match`.
- Left out, with a reason: `i128` and `u128`, const parameters, callbacks that
  take or return an owned value or a reference to one, `async`, `unsafe`,
  `impl Trait` results, `'static` values, and functions with two type
  parameters.
- `'static` values: none of the 8 functions left out needed one.
- The C functions have a `Cargo.lock` of their own, so versions could differ
  from those of `rust/Cargo.lock`.

## Permissions in the Rust source

`#[proverb::needs(Heap, why = "only counts")]` on a function of the Rust folder says
what a call needs, in place of all of `Rust`. The attribute comes from the small
crate [needs/](needs/src/lib.rs), so plain `cargo build` accepts it. A function of another crate gets
a wrapper: `is_match` in `crates/rust/src/lib.rs`. `annotations.py` tries ten cases, and all do what they should.

- The claim is trusted: its reason is in the generated declaration.
- A function that returns a handle needs `Heap` and `Abort`, since the bridge puts the value in a box.
  One that takes a callback can't have less than `Rust`. Neither can a method of a trait.
- `Suspend` is printed into the declaration, but couldn't be run: Proverb's compiler doesn't have it yet.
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
RUST_BRIDGE_SURVEY=1 <rust-bridge> crates     # every method, not only those used
```

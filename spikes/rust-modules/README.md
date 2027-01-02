# Spike: Proverb modules inside a Rust crate

## Question

Can some modules of a Rust crate be written in Proverb, with the rest of the
crate unchanged and plain `cargo` building it? The hard part is the order of
work. Rust can't resolve the crate while a module is missing, and Proverb can't
check the module without the signatures of the Rust code that it uses.

## Answer

Yes, for the seven modules tried. cargo stays in charge and is told one thing,
the program to run in place of `rustc`. References, lifetimes and Rust traits
as bounds cross the boundary in both directions.

| Module | What it tries | Result |
|---|---|---|
| [commas.prvb](commas.prvb), for `commas.rs` of the compiler's formatter | A type of another crate that borrows, and an iterator of it | The formatter's 20 tests pass |
| [document.prvb](document.prvb), for `document.rs` of the same crate | It stores `&'a str`. Two Proverb modules in one crate | The same 20 tests pass, one of which formats the whole repository |
| [flow.prvb](flow.prvb), for `flow.rs` of `proverb-unify` | An enum with data, `Vec`, `BTreeSet`, `clone`, a closure | Its tests pass, and it agrees with the old module on 40,000 pseudo-random inputs |
| [mutual](mutual) | A Rust and a Proverb module that use each other | 3 tests pass |
| [borrow](borrow) | `Parser<'a>`, `Option<&T>`, a Proverb type that borrows, a `#[test]` in Proverb | 4 tests pass |
| [bounds](bounds) | `T: Hash + Eq`, and a Rust trait that a Proverb type implements | 2 tests pass |
| [panics](panics) | Rust panics while Proverb holds a value that must be given back | 2 tests pass |

[mistakes.py](mistakes.py) makes seven mistakes with lifetimes and bounds. Each
is refused in the file that has it: five in the `.prvb` by Proverb, and two in
Rust callers by rustc.

## How it works

`RUSTC_WRAPPER` names [embed](embed), a program that has rustc as a library. For
a crate without Proverb modules it runs the real rustc. Otherwise:

1. **Outline.** `to-rust outline` parses each module and prints its types and
   signatures as Rust, with `loop {}` for bodies. It needs no Rust facts.
2. **Ask Rust.** The embedded rustc reads the crate with the outlines in place
   of the missing files, up to names and signatures. It checks no body.
3. **Declare.** [facade.rs](embed/src/facade.rs) turns the Rust items that the
   modules use into Proverb declarations, `std` included.
4. **Check.** The compiler checks all of the crate's Proverb modules as one
   program, and `to-rust modules` prints them as Rust.
5. **Build.** The real rustc runs with the arguments that cargo gave.

A `.prvb` file is a module if a `mod` line names it, as in Rust. `foo.rs` is
written beside `foo.prvb`, with its modification time, and includes its bytes.
So cargo sees an edit to either, and does nothing when there is none.

How Rust's forms are read, and printed again:

| Rust | Proverb |
|---|---|
| `x: &T`, and a result `&T` that borrows from it | the same: a mode |
| `Option<&'a T>`, `Vec<&'a T>`, a field `&'a T` | `Ref<a, T>`, with `a: Lifetime` |
| `Parser<'a>` | `Parser<a>` |
| a function with lifetimes | `needs(&Alive<a>)` for each |
| `fn get(&self, i: usize) -> Option<&T>` | called as `Names::get(names, i)`, with `names: Ref<k, Names>` |
| `T: Hash + Eq` | the same. rustc says which types implement the trait |
| `impl FnMut(&A) -> B` | `\|&A\| -> B` |
| `v[i]` | `v.at(i)`, which asks for no proof and panics as in Rust |
| `#[derive(Hash)]` on a Proverb type | `// rust: #[derive(Hash)]`, so that the spike adds no syntax |

The generated Rust calls the Rust functions directly. There is no wrapper, no
`extern "C"` and no `unsafe`, and rustc checks every borrow in it again.

## Measured

On the Mac, tools in a development build, one run each:

| Crate | Outline | Ask rustc | Check |
|---|---|---|---|
| `borrow` | 4 ms | 9 ms | 0.23 s |
| `proverb-unify` | 3 ms | 15 ms | 0.2 s |
| `proverb-fmt`, two modules | 10 ms | 40 ms | 1.5 s |
| `proverb-core` and `proverb-elab`, with a function of three lines added | 2 ms | 0.4 s | 0.1 s |

The last two crates have 169,000 lines of Rust together, tests included. rustdoc,
which this replaces, took about 2 s on each.

## Panics

Proverb has no unwinding: a failure ends the program (`overview.aborts`). A Rust
function that Proverb calls can panic, and a Rust caller can catch that. Then a
Proverb value that must be given back is dropped without a word. `panics` shows
it. The generator now puts a guard into each function that holds such a value,
which ends the program if a panic leaves the function. Without the guard, the
test fails.

Two things are not covered. Rust code that is given such a value can drop it.
And the guard would also end a program that wants to survive the panic, such as
the compiler's daemon.

Fields that a proof ties together can't be seen half changed after a panic,
because Proverb already refuses to change them one at a time.

## Cargo's commands

- `build`, `check`, `test`, `clippy`, `doc` and `--release` work.
- A `#[test]` in a `.prvb` file runs under `cargo test`. Before this was added,
  such tests were left out without a word.
- `+` is accepted only with a proof that it doesn't overflow, so cargo's
  profiles don't change what the generated code does.
- cargo has two such settings, `RUSTC_WRAPPER` and `RUSTC_WORKSPACE_WRAPPER`, and runs
  one inside the other. This uses the first, which `sccache` uses too. Combining the two
  was not tried.

## What got in the way

- **An enum can't have a lifetime.** The spec allows it (`types.param.logical`),
  but the compiler answers "does not support an index term outside a parameter's
  scope yet". So `document.prvb` keeps its texts in a list, where the Rust has
  `Event::Text(&'a str, usize)`. [enum_lifetime.prvb](enum_lifetime.prvb) shows it.
- **References are wordy.** `list_tail(n: Node)` is
  `list_tail<t: Lifetime>(n: Node<t>) needs(&Alive<t>)`. A `Ref` to an array is
  not accepted for a `Ref` to a slice.
- **`str`.** Methods that take a pattern, such as `split_once`, are generic over
  a trait of Rust's. Four functions in [layout.rs](layout.rs) stand in for them.
- **`Abort`.** Proverb asks a function that may call `abort` to say so. A Rust
  function can panic without the declaration saying so.
- **`==` on a large enum.** Checking the derived equality of an enum takes 0.4 s
  with 16 variants, 1.7 s with 64 and 15.4 s with 128. With 259, as the parser's
  `Kind` has, it did not finish in two minutes.
  [large_enum_eq.prvb](large_enum_eq.prvb) shows it. The declarations leave `==`
  out, and `commas.prvb` uses `matches!`.
- **A type with a lifetime and a `Drop`.** It may read what it borrowed when it
  is dropped, and Proverb doesn't ask for `Alive` there. Such a type of the crate
  or a dependency is refused if it is named. A `Drop` that is generic, on a
  `Holder<Ref<k, T>>`, is not noticed; rustc still checks it.
- **Closures.** Only one written in the call can be passed, to a parameter
  `impl FnMut(..)` or `impl FnOnce(..)`. `impl Fn(..)` is refused, since a
  Proverb closure may change what it captures.

Also refused, each with a message: a `trait` or a module inside a Proverb module,
a lifetime that has to outlive another, `'static`, `dyn`, traits with parameters
as bounds, and variants whose fields have names. Nothing with `dyn`, associated types or
macros was tried.

## rustc as a library

rustc's libraries are not stable. This uses 1.101.0, the pinned release, with
`RUSTC_BOOTSTRAP=1` and the `rustc-dev` component. Several names differed from the
public documentation, so an upgrade of Rust means repairs in `embed`, which has
about 1,100 lines. rustc and Proverb run as separate processes here.

## What is trusted

The generator, the program in `embed` and rustc. A declaration of a Rust item has the body
`loop {}`, which is accepted at any signature and claims nothing more than the
signature.

A `needs` proof on a public function becomes a comment. The generated code has
no `unsafe`, so a Rust caller that breaks it can get a panic or a wrong answer,
but not undefined behavior.

## Running it

```
rustup component add rustc-dev llvm-tools
spikes/rust-modules/run.sh small
spikes/rust-modules/run.sh mistakes
spikes/rust-modules/run.sh fmt
spikes/rust-modules/run.sh unify
```

`tool/` started as a copy of `spikes/verified-stages/rust`, brought up to date
with the typed tree and given the `outline` command.

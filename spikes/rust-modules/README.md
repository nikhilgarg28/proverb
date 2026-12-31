# Spike: one Proverb module inside a Rust crate

## Question

Can one module of a Rust crate be written in Proverb, with the rest of the
crate unchanged? The hard part is the order of work. Rust can't resolve the
crate while the module is missing, and Proverb can't check the module without
the signatures of the Rust code that it uses.

## Answer

Yes, for the three modules tried. References inside types, traits and bounds on
type parameters are not covered.

| Module | Calls | Result |
|---|---|---|
| [commas.prvb](commas.prvb), for `commas.rs` of the compiler's formatter | Two Rust files call it; it calls the parser's crate | The 20 tests of `proverb-fmt` pass before and after |
| [flow.prvb](flow.prvb), for `flow.rs` of `proverb-unify` | The type checker calls it; it uses an enum with data, `Vec`, `BTreeSet`, `clone` and a closure | Its tests pass, and it agrees with the old module on 40,000 pseudo-random inputs. The tests of `proverb-types`, which uses it, give the same results before and after: 178 pass, and `the_litmus_programs_check_as_recorded` fails in both, with the same output |
| [mutual/depth.prvb](mutual/depth.prvb) | It and `tokens.rs` use each other's types and functions; it uses a generic Rust type and a closure | Its three Rust tests pass |

`flow.prvb` has 104 lines, against 107 of `flow.rs` without its tests.

## How it works

[swap.py](swap.py) runs four steps:

1. **Outline.** `to-rust outline` parses the module and prints its types and
   signatures as Rust, with `loop {}` for bodies. It needs no Rust facts.
2. **Ask Rust.** rustdoc reads the crate with the outline in place and writes
   its signatures as JSON, private items included.
3. **Check.** [facade.py](facade.py) turns the signatures that the module uses
   into Proverb declarations. The compiler checks the module against them, and
   `to-rust module` prints the real Rust.
4. **Build.** cargo builds the crate as usual.

Four things make ordinary Rust code fit:

- **`std`.** [rust_std.prvb](rust_std.prvb) describes Rust's `Vec`, `String`
  and `BTreeSet`, by hand, because rustdoc's JSON for `std` comes with nightly
  Rust only. These are not the types of Proverb's `std`: there, `push` takes
  an allocator and can fail.
- **Indexing.** `v.at(i)` and `v.at_mut(i)` are printed as `v[i]`. They ask for
  no proof, and panic as in Rust.
- **Rust's derives.** `// rust: #[derive(Hash)]` above a type is copied to the
  generated Rust. It is a comment, so that the spike adds no syntax.
- **Closures.** A parameter `impl FnMut(&[usize])` of a Rust function is
  `|&[usize]|` in Proverb. The compiler turns each closure into a type that
  implements a trait of its own; the generator turns that back into a Rust
  closure. The code that expands closures is part of the `proverb` command,
  which is not a library, so [closures.rs](tool/src/closures.rs) includes it by
  its path.

The generated Rust calls the Rust functions directly. There is no wrapper and
no `extern "C"`.

rustdoc's JSON is unstable. `RUSTC_BOOTSTRAP=1` turns it on in the pinned
release, so no nightly is needed, but its format changes between releases.

## Measured

| Step | `mutual` | `proverb-fmt` |
|---|---|---|
| Outline | 0.6 s on the Mac | 0.04 s |
| Ask Rust | 0.2 s | 2.5 s |
| Check, with the generated Rust | 0.3 s | 4.5 s |

The outline and rustdoc times depend mostly on what is already built.
`proverb-fmt` was measured in the Linux machine, where the check took 1.5 s on
the Mac. Each number is one run with the tool in a development build.

For large crates, rustdoc took 2.1 s on `proverb-elab` (101,000 lines with its
tests) and on `proverb-core` (67,000) after an edit, with their dependencies
built. The first run took 17.5 s and 5.5 s. rustdoc runs again after any edit
to the crate's Rust; whether Proverb's check can then be skipped was not tried.

## Changes that are refused

- A false claim in `gives`, and a subtraction that may go below zero: Proverb
  refuses both.
- The Rust function now takes `&mut`: Proverb reports the call, and shows the
  new signature.
- A Rust variant was renamed: refused, but the message says that the compiler
  doesn't support the pattern.
- Three wrong versions of the generated `flow.rs`, each with one changed
  condition: the comparison with the old module fails.
- A `flow.prvb` whose closure stores the wrong element: three of its tests fail.
- A closure that uses a variable it doesn't list, takes the wrong number of
  inputs, or stores a value of the wrong type: Proverb refuses each.
- A `commas.prvb` with one wrong comparison passes Proverb, which was given no
  contract to check, and fails the formatter's tests.

## What got in the way

- **`==` on a large enum.** Checking the derived equality of an enum takes
  0.4 s with 16 variants, 0.5 s with 32, 1.7 s with 64 and 15.4 s with 128.
  With 259, as the parser's `Kind` has, it did not finish in two minutes.
  With a release compiler in the Linux machine, 128 variants take 8.6 s, and
  259 run out of memory at a limit of 4 GiB.
  [large_enum_eq.prvb](large_enum_eq.prvb) shows it: `proverb check` it. The
  facade leaves `==` out, and `commas.prvb` uses `matches!`.
- **Lifetimes.** `Node<'t>` is `Node` in Proverb, so Proverb doesn't see that
  it borrows. rustc still checks the generated code, but reports an error
  there and not in the `.prvb` file.
- **References in types and results.** The facade refuses `Option<&T>` and a
  result `&T`.
- **Closures.** Only one written in the call can be passed, to a parameter
  `impl FnMut(..)` or `impl FnOnce(..)`. The facade refuses `impl Fn(..)`, since
  a Proverb closure may change what it captures, and refuses `F: FnMut(..)` with
  the other bounds. The generator refuses `[mut n]`, a value that the closure
  changes for itself: the same text in Rust would change the outer `n`. A
  capture must be a plain variable.
- **Closures and other crates.** The compiler could not expand a closure that
  captures or takes a type of another crate, such as `Vec` here. The fix is the
  branch `claude/closure-types-from-other-crates`, which this one contains. It
  covers types whose module is public; one that is only re-exported from a
  private module is not covered.
- **Bounds.** The facade refuses `T: Bound`, `where` and `impl Trait`
  parameters. Leaving a bound out would let Proverb pass a type that Rust
  refuses. Proverb has no form for a variant whose fields have names, so that
  is refused too.
- **`==`.** Rust's derived `==` is the method `a.eq(b)` in Proverb. The
  operator needs a law about what it decides, which Rust's signature doesn't
  give.
- **Outlines.** `impl` of a trait, and `trait`, are refused. Private types are
  copied as they are.
- **Rewriting by hand.** The Proverb names each variant as `Kind::Args`, and
  writes out what Rust's `previous?` and `bool::then` do; whether Proverb's own
  `?` would do was not tried. `count += 1` needs a proof or a saturating add.
  The module has 46 lines, against 35. `flow.prvb` has `for` loops over indices
  where the Rust has chains of iterators.
- **Modules.** The checked example has a directory for each module, where Rust
  has a file.

## What is trusted

The generator (about 3,100 lines), the facade (about 280) and rustdoc. A
facade function has the body `loop {}`, which is accepted at any signature and
claims nothing more than the signature.

`rust_std.prvb` is trusted too, and claims only types.

A `needs` proof on a public function becomes a comment. The generated code has
no `unsafe`, so a Rust caller that breaks it can get a panic or a wrong answer,
but not undefined behavior.

## Running it

```
spikes/rust-modules/run.sh mutual
spikes/rust-modules/run.sh fmt
spikes/rust-modules/run.sh unify
```

`tool/` started as a copy of `spikes/verified-stages/rust`, brought up to date
with the typed tree and given the `outline` command.

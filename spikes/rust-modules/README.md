# Spike: one Proverb module inside a Rust crate

## Question

Can one module of a Rust crate be written in Proverb, with the rest of the
crate unchanged? The hard part is the order of work. Rust can't resolve the
crate while the module is missing, and Proverb can't check the module without
the signatures of the Rust code that it uses.

## Answer

Yes, for the two small modules tried, one of which is in a cycle with a Rust
module. References, generics and `impl` blocks are not covered.

| Module | Calls | Result |
|---|---|---|
| [commas.prvb](commas.prvb), for `commas.rs` of the compiler's formatter | Two Rust files call it; it calls the parser's crate | The 20 tests of `proverb-fmt` pass before and after |
| [mutual/depth.prvb](mutual/depth.prvb) | It and `tokens.rs` use each other's types and functions | Its Rust test passes |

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
- A `commas.prvb` with one wrong comparison passes Proverb, which was given no
  contract to check, and fails the formatter's tests.

## What got in the way

- **`==` on a large enum.** Deriving equality for the parser's `Kind`, which
  has 259 variants, did not finish in two minutes. 32 variants take 0.3 s and
  64 take 1.5 s. The facade leaves `==` out, and the module uses `matches!`.
- **Lifetimes.** `Node<'t>` is `Node` in Proverb, so Proverb doesn't see that
  it borrows. rustc still checks the generated code, but reports an error
  there and not in the `.prvb` file.
- **References in types and results.** The facade refuses `Option<&T>`, a
  result `&T`, type parameters, and enums whose variants have fields.
- **Outlines.** `impl` and `trait` are refused, and private types are copied
  as they are.
- **Rewriting by hand.** The Proverb names each variant as `Kind::Args`, and
  writes out what Rust's `previous?` and `bool::then` do; whether Proverb's own
  `?` would do was not tried. `count += 1` needs a proof or a saturating add.
  The module has 46 lines, against 35.
- **Modules.** The checked example has a directory for each module, where Rust
  has a file.

## What is trusted

The generator (about 2,600 lines), the facade (about 230) and rustdoc. A
facade function has the body `loop {}`, which is accepted at any signature and
claims nothing more than the signature.

A `needs` proof on a public function becomes a comment. The generated code has
no `unsafe`, so a Rust caller that breaks it can get a panic or a wrong answer,
but not undefined behavior.

## Running it

```
spikes/rust-modules/run.sh mutual
spikes/rust-modules/run.sh fmt
```

`tool/` started as a copy of `spikes/verified-stages/rust`, brought up to date
with the typed tree and given the `outline` command.

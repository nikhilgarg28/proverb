# What can a Rust function do?

Nikhil asked on 2026-12-31 whether annotations on Rust functions could decide the
permissions that a call from Proverb needs, and whether the annotations could be
verified. This measures the second part. Nikhil then chose annotations that are trusted, so nothing
uses this yet.

`rust-effects` builds a bridge's Rust side and its crates with the bodies of all
functions kept, then follows calls from each function of the bridge, through
generics, `dyn`, function pointers, drops, constants and formatting. A function of
Rust's std without a body is looked up in [std.txt](std.txt).

## Result

Rust 1.101 on an ARM Mac, for the functions that the two test programs used before the wrapper
`is_match` was added:

| | `words` (a local crate) | `crates` (`regex`, `serde_json`, `HashMap`) |
|---|---|---|
| Functions | 21 | 44 |
| Fully answered | 21 | 42 |
| Can't tell | 0 | 2 (`to_string` of a JSON value: inline assembly in `zmij`) |
| Need nothing | 6 | 21 |
| Need `Deadlock` or `Spawn` | 0 | 0 |
| Need `Host` | 0 | 6 |

- All six that need `Host` need it for one reason: `HashMap` asks the system for a
  random number to start from.
- `Regex::is_match` uses a mutex, but only by `try_lock`, which never waits.
- `known/` has 22 functions that are known to lock, spawn, sleep, print or read
  a file, also behind a `dyn`, a pointer, a drop, a static and formatting. All 22 answers
  are right. `known.py` checks that, and failed while entries of std.txt were missing.

## What it doesn't show

- **std.txt is trusted.** It was written from what the functions are known to do, not
  checked against std's source. It names functions by position (`{impl#0}`), so it
  fits one version of Rust and one system.
- `unsafe` code could call something in a way that this doesn't see, for example
  through a `dyn` that it makes from bytes.
- What happens on the way to an abort counts as `Abort`: writing the message, too.
- A loop that never ends isn't found.
- Only what these programs use was looked at, not the whole crates.

## Run it

```sh
cargo build                                    # here, with RUSTC_BOOTSTRAP=1
rust-effects known <target folder> | python3 known.py
rust-effects ../crates <target folder>         # after `sh ../run.sh crates`
```

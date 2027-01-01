# How far can generic Rust code go with values of a program?

Spikes of 2027-01-01 for RFC 0234. Each does by hand what the bridge would print. They need the bridge of PR 1225
(`PROVERB_RUST_BRIDGE`), and run with `proverb run` in the folder. They aren't meant to be merged into the compiler.

| Folder | Question | Result |
|---|---|---|
| `values` | Can a Proverb struct lie in Rust's collections with its own bytes? | Yes: `HashSet`, `HashMap`, `Box<dyn Any>`, a sorted slice, `mem::swap`, a returned `&mut`. Each value is dropped once |
| `rust-in-proverb` | Can a Rust `HashMap` lie in a field of a Proverb struct? | Yes. Proverb moves and swaps it |
| `rayon` | Can Rust run a program's code on many threads, and keep it after the call? | Yes, with the real `rayon`. 2,000 values were made on several threads, sorted in parallel and dropped once. A kept job ran on another thread later. 20 runs in a row gave no failure |
| `serde` | Can a program implement `Serialize`, where Rust picks `S`? | Yes, with the real `serde_json` and three serializers. Proverb compiles `serialize` once. Rust hands it a table of `S`'s methods, which rustc makes for each `S`. Only in release builds, see below |
| `sizes.py` | Can two compilers that know only their own layouts find all sizes? | Yes, in rounds: 4 for types that contain each other, 0.7 s with a new rustc for each. A type that holds itself never settles, and is an error in Rust as well. Proverb's half is this script, not its compiler |
| `dyn.rs` | What does one `dyn` type for all program types cost? | 1,000,000 values: sorting 166 to 175 ms instead of 25 to 28, a map 330 to 349 ms instead of 104 to 110. And `Any` can't tell two program types apart, so a program could get a `Name` as an `Account` |
| `lifetimes.rs` | Does rustc catch a program type with a lifetime that outlives its borrow? | It refused 3 of 3 wrong uses, and accepted the 3 right ones. It also accepts a function without a value, such as `T::default`, that is kept for later. Rust half only |
| `false-fact.prvb` | May a program hold a Rust value as plain bytes? | No. Proverb then proves `c.b === 1` after Rust has set it to 2 through `&`. The bytes have to lie in a cell (RFC 0217), whose content no proof knows |

The first four run with Cranelift, LLVM and C, and in a release build (`serde`: release builds only). Each fails if one expected value is changed.

## Compiler errors found

- `serde` in a development build: "invalid runtime IR: missing type FnPtr(..)". Two attempts at a small program didn't show it.
- `type Struct: SerializeStruct<Self::Ok>` as an associated type's bound: the compiler's own checker refuses what it produced (P0907).
- `type Struct: SerializeStruct<Ok = Self::Ok>`: accepted, but the equality isn't used where it is needed.

serde's traits have bounds of the last kind, so that one has to be fixed first. The spike goes around it with `end_struct`.

## Not tried

`Deserialize`, `async`, a program type with a lifetime in Proverb, and sizes found by Proverb's compiler.

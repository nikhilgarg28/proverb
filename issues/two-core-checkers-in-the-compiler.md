# The compiler has two core checkers

- **Kind:** decision
- **Status:** closed
- **Closed by:** the pull request that brought every form of the core into `proverb_core::check` and deleted the reference

## Question

The core checker written for M0 mirrors the Lean model function for function. The rewrite for speed did not replace it: it is kept as `proverb_core::reference`, and `cargo xtask diff-core` compares the model, the reference and the checker the compiler uses. Is the reference kept?

## For keeping it

- It can be read beside `lean/Proverb/Check.lean` line for line; the fast checker cannot. When the two Rust checkers disagree, the reference says which is wrong without running Lean.
- It is the baseline in the compile-time log, measured on the same machine in the same run as the checker that replaced it.
- `cargo xtask check-core` and the tests compare the two without Lean installed.

## Against

- Every change to the model's rules is now made three times.
- It is 1,500 lines that no build uses.

## Options

- **A.** Keep it until the core checker is verified against the model by some other means ([verify-core-checker-by-translation](verify-core-checker-by-translation.md)), then delete it.
- **B.** Delete it now. The comparison with Lean is the test either way, and the baseline's numbers stay in the log.

## Decision

B. The owner decided on 2026-12-01 to delete the reference once the checker the compiler uses covers the whole core, so that each rule of the model is written once in Rust. `cargo xtask diff-core` compares that checker with the Lean model; the baseline's numbers stay in the log.

## Log

### 2026-11-30, the core checker rewrite

Raised by the rewrite, which kept the reference.

### 2026-12-01, the whole core in one checker

The revised forms (holds, scopes, elements and ranges, function pointers, statics, permission state, linear structs) were checked by the reference alone. They are now in `proverb_core::check`, and the reference is deleted.

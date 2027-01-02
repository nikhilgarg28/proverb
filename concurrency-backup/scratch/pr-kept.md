<!-- claude-projects-attribution: {"github_login":"nikhilgarg28"} -->
_Requested by **Nikhil** · [project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAH8aNCHJaftovLzH1ktouyw2)_

## Kind

build

## What authorizes it

[RFC 0215](https://github.com/nikhilgarg28/proverb/blob/main/design/rfcs/0215-what-a-scope-keeps.md), accepted 2026-12-30 (`ops.using.kept`), and `ops.using.needs` of [RFC 0150](https://github.com/nikhilgarg28/proverb/blob/main/design/rfcs/0150-waiting-and-fibers.md) for the permissions that a scope lists.

## What it does

- std's four scope traits (`Scope`, `ScopeMut`, `During`, `DuringMut`) get `Needs`, `NeedsMut` and `Holds`, the permissions that the scope borrows for its entry and exit or holds for the whole block. `During` and `DuringMut` also get `Kept`, the type of a value that `enter` hands to `exit`, and the logic function `kept`, which says what the exit may rely on.
- A `using` block finds the listed permissions, as a call does, and passes them to `enter` and `exit`. What the scope holds can't be used inside the block. The error says which block holds it.
- The kept value is an ordinary variable of the block and may be linear. Its type can't name the block's lifetime.
- A tuple of scopes borrows for each scope its own part.

A `lock()` needs this: the block waits with the caller's `Suspend`, and its end gets the lock's permission from its start.

To review, start with `std/lifetime/api.prvb`, then `compiler/crates/elab/src/from_typed.rs` and `queries.rs` in the types crate. No new core construct: a block is written out as two calls before the core sees it.

## Expectation and trust changes

17 examples that implement `Scope` or `ScopeMut` themselves, or take one as a parameter, change, because the traits have more members now. Each still shows the same thing, and every refused one is refused for the same reason, on a line that moved by a few. `a-period-of-its-own.accept.json` is refused as on `main`, where the driver's test already lists it as pending. In `litmus/fn-result` three, in `litmus/ops-using` eleven, in `litmus-packages/using-period` three. The owner agreed to these changes on 2026-12-31.

No trust change.

## Verification

With `main` at 6331a59d01 joined in:

- All test programs of the core, erasure, elaborator, types, resolver, testkit, driver, code generation, sysroot, syntax and formatter crates pass, except one test each in `chapter13_rejections` and `litmus_marks`. These two fail on the examples of RFC 0225 from #1270, on main too, and #1283 repairs them.
- Eleven new examples in `litmus/ops-using`, the RFC's own in `litmus-packages/using-kept`, and the run-time program `using-permissions.prvb` on Cranelift and C.
- One new case in the corpus shared with the Lean model: a block with two scopes, each of which borrows a number of its own. The Lean kernel and the exporter agree on the 26 programs about scopes, and `lean-compare types` on the programs about `using`. The full kernel test and type comparison were not run; they run on main.
- Clippy, `cargo fmt --check`, `xtask check` and `pr-check` (0 errors, 24 expectation changes in the 17 files above) pass.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01YG3dWppMFkBmPzKu8mJWT1

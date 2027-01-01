# Borrowed entries of `gives`

- **Kind:** task
- **Status:** open
- **Blocks:** C5 of [contracts-differ-from-parameters](contracts-differ-from-parameters.md)
- **Rules:** `fn.contract.sugar`, `fn.contract.entries`, `fn.contract.modes`, `fn.contract.explicit`, `fn.contract.tail`, `fn.accessor`, `fn.accessor.mixed`, `fn.accessor.final`, `fn.accessor.yield`, `fn.accessor.origin`

## Goal

`gives(&T)` and `gives(&mut T)` work as a borrowed part of a result does.
Today the compiler refuses both with P0300, "a borrowed entry in `gives`".

```
use std::perm::Abort;
struct Held { n: u32, a: Abort }
fn look(h: &Held) -> u32 gives(&Abort) { h.n # (h.a) }
fn need(x: u32) -> u32 needs(&Abort) { x }

fn f(h: &Held) -> u32 {
    let x # a = &look(&h);      // `a` names `h.a`, and `h` stays borrowed
    need(x) # (&a)
}
```

The same function written as a result, `-> (x: u32, a: &Abort)` with
`(h.n, h.a)` and `let (x, a) = &look(&h);`, already checks on the base branch.
Both forms must behave alike.

## Base

Branch from `claude/mixed-results-in-source` (PR 753, `68365e8fcc`) and open
the pull request against that branch. It sits on PR 746, which holds the core
part. Do not join `main`: merging is on hold.

## Settled

- The owner, 2026-12-30, asked "Should naming a borrowed permission from
  gives(&Abort) need & before the call?", chose "Yes, as for results". The
  option read: "let x # a = &look(&h) names a. Without &, the borrowed
  permission is not kept, so need(x) can't find it."
- RFC 0135: entries are results written differently. A function with a mode on
  a part of its result or on an entry of `gives` is an accessor. A borrowed
  entry ends with the access. It does not leave a block, an `if` or a `match`.

## Required behavior

1. `let x # a = &look(&h)` names the place. `&mut` before the call takes a
   `&mut` entry exclusively, and `&` takes it shared. `&mut` on a `&` entry is
   refused, as for a part of a result.
2. `let x # {name: a} = &look(&h)` does the same by the entry's name.
3. `let x = look(&h)`, `look(&h);` and `g(look(&h))` are accepted when the
   result itself is owned. The borrow ends at once and the permission is not
   found afterwards. This is where the call differs from a mixed result, which
   is P0211 when kept whole: the written result here is one value.
4. An entry of `#` in the body is a place (`h.n # (h.a)`, as the tail `h.a` of
   an accessor is), checked for mode and for `fn.accessor.origin`.
5. A proof in `gives` that mentions `final!` of the entry comes at release
   (`fn.accessor.final`, `fn.accessor.yield`).
6. A borrowed entry of a form's last call stays inside the form, and a `let`
   that names it there is the error `borrowed-entry-through-if` expects.
7. A trait member and its impl, and a `spec mod` function and its `impl mod`
   copy, agree on `&` and `&mut` of each entry.

## Out of scope

`gives(&T)` on loops and labeled blocks, and a function pointer to such a
function (an accessor has none).

## A `let` without `#`

Nikhil confirmed on 2027-01-01 that `let x = &look(&h)` with no `#` works as
every `gives` does (`fn.contract.explicit`): `x` is a copy of the owned
result, and each entry enters scope unnamed. So `need(x)` finds the
permission, and `h` stays borrowed while it is in use. This holds for
permissions, for values with data and for proofs. An entry given by `&mut`
serves `needs(&mut T)` where the call is borrowed by `&mut`.

Two forms are refused with P0300 (not supported yet), for every accessor and
not only for one with borrowed entries:

- an owned value in `gives` beside a place: `gives(Ticket, &Abort)`;
- the name of a proof that an accessor gives: `let x # (a, p) = &look(&h)`,
  where `p` is used. The unnamed proof is found.

## How to build it

The core needs nothing new, as far as reading the code shows. To Core,
`look` is the mixed accessor of PR 746 with one place (`h.a`) and one owned
value (the `u32`). Proofs stay in the core function's `gives`. So the work is
in front of Core: elaboration builds the same parts list it builds for
`-> (x: u32, a: &Abort)`.

Type checker, `compiler/crates/types/src`:

- `items.rs`: `FnSig` already records each entry's mode (`contract_tys`), but
  `ret_mode` and `ret_places` see only the written result. Add one question,
  "is this an accessor", and use it where `ret_mode != Mode::Val` means that
  today.
- `check.rs`: `bind_given_outputs` (bind by place under `&`, refuse or drop
  otherwise), `return_entries` (a borrowed entry is checked as a yielded place,
  see `yielded_component`), the pass-on of entries near `Stays::Place`, and the
  `WithPerms` handling in `check`.
- `check/mixed.rs`: `takes_apart`, `mixed_call`, `mixed_parts`. Do not send
  the new case through `mixed_call`'s "not kept whole" error.

Typed output, `typed_out.rs` and `crates/typed`:

- `t::Give` has no mode. Add one, and remove the refusal in `gives()`.
- `gives()` sets `at_release` only when `ret_mode != Val`.
- `giving()` reads a `#` argument by value. A borrowed one must go into
  `yields` and stay a place.
- The blocks that call `yielded` and `returned` run only when
  `ret_mode != Val`.

Elaboration, `compiler/crates/elab/src`:

- `from_typed/mixed.rs`: build `Part::Place` for a borrowed entry and
  `Part::Owned` for the result.
- `from_typed.rs`: `yield_places`, `read_held`, and each test of
  `ret_mode` or `f.gives` that decides accessor-ness or counts immediate and
  release entries (`GiveCounts`).
- A call used as a plain value must hold the place and release it at once.

Lean model, `lean/Reference`, in step with the type checker:

- `Types.lean` (`retMode`, `retPlaces`, lowering of the signature).
- `Check.lean` (`mixedParts`, `rememberCall`, `yieldedParts`,
  `checkYieldedPlace`, the `#` entries, and naming by `let`).
- `Foreign.lean` reads `retMode` and `retPlaces` to say what crosses to C. Keep
  refusing such a function there.

## How it is verified

- `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`
  passes and `borrowed-entry-through-if.reject.json` fails for its stated
  reason.
- New cases: each line of "Required behavior", `h` written while `a` is in use
  (conflicting borrows), an entry that does not come from a parameter, and one
  `&mut` entry.
- A run on C and Cranelift (`testkit/tests/source-runs`) with an entry that is
  not erased, a `Fungible` type with a field: the function then returns an
  address and a value at run time.
- `cargo test --workspace`, clippy, `lake build reference`, `cargo xtask check`
  and `cargo xtask lean-compare types` (and `erase`) on the new cases.

## Traps

- `lake build reference` is not part of the Rust suites. A stale binary makes
  `lean-compare` show odd differences instead of an error.
- `lean-compare types` with no difference says nothing about `resolve`.
- A new program in `litmus-chapter13` changes `CORPUS_SIZE`
  (`core/src/chapter13/tests.rs`).
- `need(x) # (&a)` is how a named borrowed permission is passed. `# (a)` is
  P0202.

## Log

### 2027-01-01, PR #753
Built, and joined into #753. The search for a `&mut` entry left out the
unnamed ones of a borrowed call. It now finds them.

### 2026-12-30, PR #753
Found as C5 while comparing entries with parameters. The owner answered how a
borrowed entry is named. Written up to be built by another agent.

# Must an owned Alive be consumed or transferred?

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval in PR #242, 2026-12-15
- **Blocks:** retirement of the owned Alive exit test
- **Rules:** `perm.linear`, `life.types`, `life.rules`

## Question

Should these functions be rejected even though neither promises an output?

```proverb
use std::lifetime::{Alive, Lifetime};
fn lose<k: Lifetime>() needs(owned: Alive(k)) {}
logic fn lose_step<k: Lifetime>() needs(owned: Alive(k)) {}
```

Before 2dcacfd2 the [declaration](../std/lifetime/lifetime.prvb) and [chapter 10](../spec/10-lifetimes.md)
omitted `#[derive(!Discard)]` on `Alive`. [Chapter 8](../spec/08-permissions.md)
allows a move-only permission to be discarded by default. But
[P0311](../diagnostics/P0311.md), [RFC 0052](../design/rfcs/0052-static-data.md)
and the older test `erased_steps_move_and_return_owned_alive_permissions`
treat an owned Alive as linear. P0320 was retired in favor of P0311.
Retiring the code does not retire the obligation.

## Options

1. Require consumption or transfer on every returning path. Declare
   `Alive` with `#[derive(!Discard)]`, use the general linear permission
   check, and report P0311. Check runtime and erased bodies, branches,
   jumps and permission fields. Replace empty test helpers that swallow
   the permission with a genuine transfer or end operation.
2. Allow loss of an owned permission outside an explicit return or lending
   obligation. Clarify the documentation and the older test. Losing
   `Alive(k)` does not establish `Dead(k)`, so the lender cannot use
   the loss as evidence that the loan ended.

Both options forbid copying the permission, turning a borrow into ownership
or silently omitting a promised output. Neither needs a rule keyed to the
name `Alive` in Core.

## Log

### 2026-12-14, PR #242

Reopened after owner review. The migration left the library declaration
unchanged. The typed declaration takes its linearity from `adt.not_discard`.
The translator passes that bit to Core, where `is_linear` and `no_linear`
control leftover permissions. The old negative test remains in place.

### 2026-12-14, PR #242, lowering and tests

More precisely, opaque permissions go through `typed_out::emit_perm`,
which reads `declared_class` directly. Permission records use
`adt.not_discard` from that same query. No name-specific linearity
override exists. Three compiler tests for argument reservation and
control flow used empty functions that swallowed owned Alive inputs.
Replace those functions with required trait methods. The caller must
transfer the permission without assuming how an implementation ends it.

### 2026-12-15, PR #242, decision

Proceed with option 1. Commit 2dcacfd2 declares Alive linear. The existing
Core checks at jumps and returns now attach the same diagnostic cause as
other illegal discards. The portable check and error detail are unchanged.
The source test covers runtime and erased functions, with a borrowed input
and a returned permission as controls. Running the test and checking
existing consumers remain migration tasks. Align the chapter 10 listing
in a separate design change.

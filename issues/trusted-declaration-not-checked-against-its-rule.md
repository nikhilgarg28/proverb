# A core program's trusted declaration is not checked against its rule

- **Kind:** soundness
- **Status:** open
- **Rules:** `mod.std.trusted`, `core.sound.trusted`

## What is accepted

A core program may declare a function with no body and any contract. The
model and the compiler's reference checker accept it without comparing it
with a rule of the trust model (`check_fn` returns when there is no body).
For the lifetime library's functions, the eraser and the model's
interpreter then choose what the function does by its name.

## Why it should not be

`mod.std.trusted` says every trusted declaration is one of the trust
model's rules. Elaboration is not trusted, and neither is a core file
written by hand. A declaration named as a lifetime rule but with a weaker
contract is given that rule's runtime behaviour.

## Reproducer

In the model's lifetime declarations, remove `needs(&Alive(k))` from
`Ref.deref`. A program that reads through a reference after its scope's
`exit` should then be accepted, and would read a place that is no longer
held. This follows from reading the checker; it has not been run, and is
not yet a core litmus program.

A second case needs no lifetime name at all. A function with no body, no
tag and no runtime parameters, with `needs(&Alive(k)) gives(Alive(k))`,
duplicates a scope's token: the original goes to `exit`, the hold is
released, and the copy still satisfies a read through a reference. Also
from reading the checker and the eraser; not run.

## Impact

None from source today: elaboration emits no trusted declaration. It
becomes reachable when elaboration writes the lifetime library's
declarations ([using-end-to-end](using-end-to-end.md)). The same gap
exists for the memory primitives and the token rules.

## Log

### 2026-12-01, review of PR #35

Found in review of [design/using-end-to-end.md](../design/using-end-to-end.md),
which proposes `core.check.trusted` for the lifetime declarations. The
memory primitives and token rules are not covered by that proposal.

### 2026-12-01, second review of PR #35

The token-duplicating helper was added by the review. The record's
`core.check.trusted` now covers every function with no body, and the
model's memory primitives by table entry. The token rules and the wider
memory declarations get entries when they are declared in `std`.

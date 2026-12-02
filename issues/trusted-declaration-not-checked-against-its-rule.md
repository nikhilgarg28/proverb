# A core program's function with no body is accepted whether or not it is an assumption

- **Kind:** soundness
- **Status:** open
- **Rules:** `mod.std.trusted`, `core.sound.trusted`

## What is accepted

A core program may declare a function with no body and any contract. The
model and the compiler's reference checker accept it (`check_fn` returns
when there is no body). Nothing marks it as an assumption, and nothing
lists it.

## Why it should not be

An assumption is the one thing the checker cannot check. A wrong body is
rejected, or safe and not what was meant; a wrong assumption is unsound.
So each one should be deliberate and visible: marked in the core, and
listed in the build's report in the form the checker used. Today a body
left out by a mistake of elaboration is taken as an assumption silently.

## Reproducer

A function with no body and no runtime parameters, with
`needs(&Alive(k)) gives(Alive(k))`, duplicates a scope's token: the
original goes to `exit`, the hold is released, and the copy still
satisfies a read through a reference. From reading the checker and the
eraser; it has not been run, and is not yet a core litmus program.

## Impact

None from source today: elaboration emits no function without a body.
It becomes reachable when elaboration writes the lifetime library's
declarations ([using-end-to-end](using-end-to-end.md)).

## Log

### 2026-12-01, review of PR #35

Found in review of [design/using-end-to-end.md](../design/using-end-to-end.md).

### 2026-12-01, the owner's decision on E8

The fix is `core.check.trusted`: a function with no body is marked
`trusted` or is an import, and the trust report is printed from the core.
The reproducer marked `trusted` is then accepted, as a false assumption
its author answers for and the report shows. The core does not compare
assumptions with a list of approved ones. That elaboration carries a
trusted contract into the core faithfully becomes a stated part of the
trust model.

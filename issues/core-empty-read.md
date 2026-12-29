# Which cells count as read when copying a Core value?

- **Kind:** decision
- **Status:** open
- **Blocks:** the correspondence of the reference interpreter's reads and returns with the stuck-state judgment
- **Rules:** `core.dyn.stuck`, `core.dyn.steps`, `core.ctx.initialized`, `core.dyn.erasure`

## Question

When should the abstract machine get stuck if a storage transfer includes
an empty cell? In particular, how should a typed read distinguish an
active part of the value from unused storage, and does the distinction
apply to execution of unchecked Core too?

`core.dyn.stuck` says that reading an empty cell gets stuck. In
`core.dyn.steps`, both copy and move read the cells of a place.
`core.ctx.initialized` requires the initialized components of the active
variant and explicitly excludes padding and inactive storage. A small
variant may therefore leave unused cells in an enum's block. It must
remain possible to copy a valid value of that variant.

The converse matters for the semantics of unchecked Core. Given an
uninitialized scalar, the Lean evaluator can return an empty cell even
though that cell is the entire value. This is a discrepancy in the
unchecked interpreter. It gives no example of a type-checked program
reading an uninitialized scalar.

## Reproduction

Run the following with `lake env lean --run` from `lean/` after building
`Proverb.CoreSpec.Run`. It calls the actual statement evaluator directly
without asking the checker to admit the uninitialized read.

```lean
import Proverb.CoreSpec.Run
open Proverb.CoreSpec Proverb.CoreSpec.Run

def main : IO Unit := do
  let p : Kernel.Program := {env := ← Lean.mkEmptyEnvironment}
  let stmt : Stmt Kernel.KTm Kernel.KTy :=
    .var "x" .bool (.ret (.copy (.loc "x")) [])
  match exec p {} stmt {fuel := 42} with
  | .ok (.ret [.empty], _) => IO.println "returned an empty cell"
  | .error (.stuck why) => IO.println s!"stuck {why}"
  | _ => throw (IO.userError "unexpected outcome")
```

## Options

1. Count a typed copy or move as reading exactly the cells needed for
   that type and its active variant. The scalar example gets stuck at
   the read. A raw storage transfer can carry unused cells unchanged.
   This requires a layout judgment that selects active cells recursively.
2. Permit raw transfers to propagate empty cells and specify which
   observations demand initialized values. Decide explicitly whether
   returning a scalar is such an observation, even if the caller
   discards it. This requires clarifying the wording of `core.dyn.stuck`.

I recommend the first interpretation. It matches the existing
initialization invariant and gives the same rule for a scalar and an
active field of a nested aggregate. In either case, check a scalar,
a nested active field, an inactive enum payload and an array of such
enums. Keep the separate rules for raw memory operations.

## Log

### 2026-12-27, PR #933

Observed the scalar result while reviewing the read and projection
steps. The interpreter uses `readCells` for both values and raw transfers.
A global rejection of every block containing an empty cell would reject
valid uses of inactive payload storage. No rule or interpreter behavior
was changed to settle this question.

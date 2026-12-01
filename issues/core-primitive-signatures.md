# The core accepts primitives the interpreter cannot execute

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the M1 prerequisite fixing primitive signatures and literal bounds in Lean and both Rust checkers
- **Rules:** `core.check.prim`, `core.dyn.stuck`, `core.sound.statement`, `types.primitive`, `types.logical.snapshot`

## What is accepted

At `e4202e6`, the Lean checker and both Rust core checkers accept a runtime
`add` applied to two booleans and an unknown primitive applied to integers.
The Lean interpreter gets stuck on both. The checkers compare operand
types but do not establish that the operation exists and accepts that type.

The checkers also accept a natural literal outside the range of `u32` as a
runtime `u32`. The interpreter returns its unbounded value. C generation
with `uint32_t` cannot preserve that result.

There is a related result-type defect: runtime `ne` on integers returns a
boolean in the interpreter, but the checker gives it the operand type.

## Reproducers

Save this as a Lean file and run `lake env lean <file>` from `lean/` after
building the model. These are core programs, not surface syntax.

```lean
import Proverb.Litmus
open Proverb Proverb.Litmus

def badBoolAdd := prog .bool [
  letv "x" .bool (.prim "add" (.bool true) (.bool false)),
  .ret (cp "x") []]
def badOpcode := prog u32 [
  letv "x" u32 (.prim "mystery" (.nat 1) (.nat 2)),
  .ret (cp "x") []]
def oversizedLiteral := prog u32 [.ret (.nat 4294967296) []]
def neResult := prog .bool [
  letv "x" .bool (.prim "ne" (.nat 1) (.nat 2)),
  .ret (cp "x") []]

#eval checkProgram badBoolAdd
#eval runMain badBoolAdd
#eval checkProgram badOpcode
#eval runMain badOpcode
#eval checkProgram oversizedLiteral
#eval runMain oversizedLiteral
#eval checkProgram neResult
#eval runMain neResult
```

Observed results:

| Program | Lean checker | Lean interpreter |
|---|---|---|
| `badBoolAdd` | accept | stuck: primitive add applied to the wrong values |
| `badOpcode` | accept | stuck: primitive mystery applied to the wrong values |
| `oversizedLiteral` | accept | returns 4294967296 |
| `neResult` | reject: assignment has wrong type | returns true |

Equivalent serialized versions of the first three programs also print
`compiler: accept` and `reference: accept` with `cargo xtask check-core`.

## Impact and work needed

The first two cases violate the no-stuck-state claim without relying on
a false trusted contract. The third violates the bounded runtime integer
representation. Backend code should not silently reinterpret these
accepted inputs.

Define the supported primitive signatures for the current model, check
operand and result types, and check runtime literal bounds. Add model and
compiler regressions and extend random generation or mutation checks to
exercise those boundaries. Extend the runtime fragment only through the
model-first process; arbitrary `Int(width)` annotations in the serialized
format do not establish that every width is implemented.

## Log

### 2026-11-30, M1 repository inspection

Reproduced the four cases with Lean 4.36.0 and the first three with both
Rust checkers. Existing tests still pass: the Rust workspace, all 52 Lean
litmus programs, and the model's 20,000 random programs (15,522 accepted,
4,478 rejected; no accepted generated program gets stuck). The owner was
asked whether to repair these defects before lowering in the M1 build PR
or keep the fixes separate and reject unsupported input at the backend.

### 2026-11-30, M1 implementation

The owner approved fixing these defects before lowering. Lean and both
Rust checkers now restrict runtime primitives to their modelled operand
and result types and reject runtime literals above `u32::MAX`. `ne` returns
bool. Nine new primitive litmus programs cover the failures and valid
boundaries. Random generation now independently varies primitive names,
operand types and boundary literals.

Removing either primitive validation or the literal bound from Lean, and
then separately from the optimized Rust checker, makes the tests fail.
The restored checkers agree on 20,000 random programs: 14,542 accepted and
5,458 rejected. No accepted generated program gets stuck in Lean.

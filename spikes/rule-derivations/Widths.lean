import Numbers
import Proverb.CoreSpec.Kernel

namespace Ground
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- A candidate stronger check in this spike only. The target itself is
-- assumed to have passed Program.check's pointer width check.
def canonical (target width : Nat) (size : Bool) : Bool :=
  [8, 16, 32, 64, 128].contains width && (!size || width == target)

def admit (target w : Nat) (sg size : Bool) (v : Int) : Option (CTy Unit Unit) :=
  if canonical target w size then (constTy (.int v w sg size)).toOption else none

inductive Width (target : Nat) (size : Bool) : Nat → Prop where
  | fixed : size = false → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 ∨ w = 128) → Width target size w
  | pointer : size = true → Width target size target

-- Integer type admission needs the target as well as the literal's own annotation.
-- spec: core.syntax.types
theorem targetWidth (target w : Nat) (sg size : Bool) (v : Int) (T : CTy Unit Unit)
    (supported : target = 32 ∨ target = 64) :
    admit target w sg size v = some T ↔
      Width target size w ∧ ConstOk (.int v w sg size) T := by
  have canon : canonical target w size = true ↔ Width target size w := by
    simp [canonical]
    constructor
    · intro h
      cases size
      · exact .fixed rfl h.1
      · have : w = target := by simp_all
        subst w
        exact .pointer rfl
    · intro h
      cases h <;> grind
  rw [← constant, ← canon]
  unfold admit
  cases canonical target w size <;> cases (constTy (.int v w sg size) : Chk (CTy Unit Unit)) <;> simp [Except.toOption]

def sample (env : Lean.Environment) (w : Nat) (z : Bool) (n : Int) : Program :=
  { env, pointerWidth? := some 64,
    fns := [("main", {params := [], ret := .owned (.int w false z)})],
    bodies := [("main", .ret (.const (.int n w false z)) [])] }

end Ground

-- Report current behavior of the unmodified checker. A future fix should
-- change the report without breaking these tests of the stronger relation.
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  for (w, z, n, expected) in [(8,false,0,true), (8,false,256,false),
      (7,false,0,false), (32,true,0,false), (64,true,0,true)] do
    let actual := (Ground.sample env w z n).check.toOption.isSome
    let candidate := (Ground.admit 64 w false z n).isSome
    unless candidate == expected do throw (IO.userError "unexpected admission")
    IO.println s!"width={w} size={z} value={n} Lean={actual} target-aware={candidate}"

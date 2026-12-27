import Reference.Validity.Operands
import Proverb.CoreSpec.Kernel

/-! The existing Core operand for usize const parameters. Its type is supplied
by Core, and the snapshot must type-check in the current logical context.
RFC 0138 also admits parameter types outside this representation. -/
namespace Reference.Validity.Parameter
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT)

-- spec: types.param.const.value
def Typed (S : State Tm LT) (n : String) : Prop :=
  K.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true))

-- spec: types.param.const.value
def Agreement : Prop := ∀ (S : State Tm LT) n,
  O.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true)) = true ↔ Typed K D S n

open Kernel in
-- spec: types.param.const.value
theorem kernel (P : Program) : Agreement (logic P) (decls P) (oracle P) := fun _ _ => Iff.rfl

variable (S : State Tm LT) (g : Gen Tm LT) (n : String)

-- spec: types.param.const.value
theorem result : Operands.one K D O S g (.param n) =
    if O.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true)) then
      .ok ((.int D.usize false true, K.constParam n, S), g)
    else .error "core.check.const" := by
  unfold Operands.one
  rw [operand]
  simp only [need]
  cases O.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true)) <;> rfl

variable (agree : Agreement K D O)
include agree in
-- spec: types.param.const.value
theorem accepts (U t S' g') :
    Operands.one K D O S g (.param n) = .ok ((U,t,S'),g') ↔
      OperandOk K D S (.param n) U t S' ∧ g' = g := by
  rw [result]
  constructor
  · intro eq
    split at eq <;> try contradiction
    cases eq
    exact ⟨.param ((agree ..).mp (by assumption)), rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | param h => simp [(agree ..).mpr h]

include agree in
-- spec: types.param.const.value
theorem errors (code : String) :
    Operands.one K D O S g (.param n) = .error code ↔
      ¬ Typed K D S n ∧ code = "core.check.const" := by
  rw [result, ← agree S n]
  cases O.hasType S.logic (K.constParam n) (K.snap (.int D.usize false true)) <;> simp [eq_comm]

omit [DecidableEq LT] in
-- spec: types.param.const.value
theorem content {T t S₁ S₂} (ok : OperandOk K D S (.param n) T t S₁)
    {U u S₃} (later : OperandOk K D S₂ (.param n) U u S₃) :
    t = u ∧ T = U ∧ S₁ = S ∧ S₃ = S₂ := by
  cases ok
  cases later
  exact ⟨rfl, rfl, rfl, rfl⟩

open Kernel in
-- spec: types.param.const.value
theorem index_model (P : Program) (n : String) :
    indexNumeral ((logic P).indexModel P.usize ((logic P).constParam n)) = .var n := by
  rfl

end Reference.Validity.Parameter

import Reference.Validity.ConstInference
import Reference.Validity.ArrayLayout

/-! The inferred argument stays a const identity until instantiation.
Once the use supplies the remaining bindings, the very same length enters
the array layout check. A later size error cannot justify a missing type
argument, and the build never looks for a different type argument. -/
namespace Reference.Validity.InferredArray
open ConstInference ConstIdentity ArrayLayout

variable {A : Type}

/-- A concrete, well-typed instantiation supplies a length for every
remaining binder and open application in the signature. -/
-- spec: types.arg.const.infer types.arg.const.same
structure Instance (A : Type) where
  binder : Nat → Nat
  application : Nat → List A → Nat

-- spec: types.arg.const.infer types.arg.const.same
def value (instanceAt : Instance A) : Key Nat A → Nat
  | .value n => n
  | .parameter i => instanceAt.binder i
  | .opaqueApp d args => instanceAt.application d args

variable (table : Nat → List A → Option Nat) (sub : Instance A)

-- spec: types.arg.const.infer types.arg.const.same
theorem consistent (x y : Argument Nat A) (same : Same table x y) :
    value sub (key table x) = value sub (key table y) := by
  rw [(identity ..).mp same]

variable (limit : Nat) (element : Shape)

-- spec: types.arg.const.infer mach.value.size
def specialize : Stage (Key Nat A) Layout Unit :=
  Stage.ofDecision
    (fun k => build limit (.array (value sub k) element))
    (fun k out => let t := Shape.array (value sub k) element
                  Fits limit t ∧ out = ⟨extent t, alignment t⟩)
    (fun _ _ => admitted ..)

variable [DecidableEq A] (call : Call (Argument Nat A))

-- spec: types.arg.const.infer mach.value.size
def stage : Stage Nat Layout (Sum Fault Unit) :=
  (ConstInference.stage table call).thenDo (specialize sub limit element)

-- spec: types.arg.const.infer mach.value.size
theorem composed (i : Nat) (out : Layout) :
    (stage table sub limit element call).check i = .ok out ↔
      ∃ k, Valid table call i k ∧
        Fits limit (.array (value sub k) element) ∧
        out = ⟨value sub k * extent element,
          if value sub k * extent element = 0 then 1 else alignment element⟩ := by
  rw [Stage.accepts]
  rfl

-- spec: types.arg.const.infer mach.value.size
theorem failure (i : Nat) :
    (stage table sub limit element call).check i = .error (.inr ()) ↔
      ∃ k, Valid table call i k ∧ ¬ Fits limit (.array (value sub k) element) := by
  rw [Stage.errors]
  simp [stage, Stage.thenDo, ConstInference.stage, specialize, Stage.ofDecision]

-- spec: types.arg.const.infer mach.value.size
theorem undetermined (i : Nat) :
    (stage table sub limit element call).check i = .error (.inl .missing) ↔
      ¬ ∃ x, Source call i x := by
  rw [Stage.errors]
  rfl

/-- Substitution can make distinct open expressions equal. That later
coincidence cannot repair a conflict during argument inference. -/
-- spec: types.arg.const.infer types.arg.const.same
theorem conflict (i : Nat) :
    (stage table sub limit element call).check i = .error (.inl .conflict) ↔
      ∃ x y, Source call i x ∧ Source call i y ∧ ¬ Same table x y := by
  rw [Stage.errors]
  rfl

-- spec: types.arg.const.infer mach.value.size
theorem concat_limit (known : Nat → List Nat → Option Nat) (inst : Instance Nat)
    (n m k : Nat) (tooLarge : limit < k * extent element) :
    (stage known inst limit element (concat n m (some k))).check 2 = .error (.inr ()) ∧
    (stage known inst limit element (concat n m none)).check 2 = .error (.inl .missing) := by
  refine ⟨?_, rfl⟩
  apply (failure ..).mpr
  refine ⟨.value k, (ConstInference.accepts ..).mp rfl, ?_⟩
  intro good
  cases good with
  | array _ fits => exact Nat.not_le_of_lt tooLarge fits

end Reference.Validity.InferredArray

import Reference.Validity.ArrivalExamples

/-! The three open-record rejections have matching initialization
shapes. They fail later. Concrete models refute the corresponding
postconditions while keeping every sibling initialized. -/
namespace Reference.Validity.ArrivalModels
open ArrivalShape ArrivalMerge ArrivalPlan

-- spec: values.open.join
structure Input where
  condition : Bool
  flag : Bool
  left : Nat
  right : Nat
  second : Nat
  kept : Nat

-- spec: values.open.join
def held : Shape := .opened [.whole,.whole,.whole,.whole]

-- spec: values.open.join
def fields (i : Input) (thenValue elseValue : Nat) :=
  (if i.flag then thenValue else elseValue,i.second,i.kept)

-- spec: values.open.join
def Promised (i : Input) (thenValue elseValue : Nat) :=
  let out := fields i thenValue elseValue
  out.1 = (if i.condition then i.left else i.right) ∧
    out.2.1 = i.left ∧ out.2.2 = i.kept

-- spec: values.open.join
def agrees (i : Input) (x y : Nat) :=
  decide (fields i x y = ((if i.condition then i.left else i.right),i.left,i.kept))

-- spec: values.open.join
theorem faithful (i : Input) (x y : Nat) : agrees i x y = true ↔ Promised i x y := by
  simp only [agrees,decide_eq_true_eq,fields,Promised,Prod.mk.injEq]

-- spec: values.open.join
theorem initialized :
    check ⟨.borrowed,.plain⟩ [some held,some held] =
      .ok ⟨some held,[.skip,.skip]⟩ := rfl

-- spec: values.open.join
theorem correct (b : Bool) (u v k : Nat) : agrees ⟨b,b,u,v,u,k⟩ u v = true :=
  (faithful ..).mpr ⟨rfl,rfl,rfl⟩

-- spec: values.open.join
theorem wrong_flag : agrees ⟨false,true,4,7,4,13⟩ 4 7 = false := rfl

-- spec: values.open.join
theorem wrong_sibling : agrees ⟨false,false,4,7,7,13⟩ 4 7 = false := rfl

-- spec: values.open.join
theorem wrong_arm : agrees ⟨false,false,4,7,4,13⟩ 4 4 = false := rfl

end Reference.Validity.ArrivalModels

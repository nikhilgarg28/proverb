import Reference.Validity.EnumLayout

/-! Boundary examples for the confirmed runtime enum rule, including the empty declaration and the result of matching a single inhabited variant. -/
namespace Reference.Validity.EnumExamples
open EnumMarker ElideClass

-- spec: types.class.phantom types.enum mach.value.size
def runtime (repr : Bool) (arms : List (List Part)) : Input := ⟨1,true,.variants repr arms⟩

-- spec: types.class.phantom types.enum mach.value.size
theorem empty :
    EnumMarker.stage.check (runtime false []) = .ok (.marked 1) ∧
    EnumLayout.stage.check (runtime false []) = .ok (.erased EmptyLayout.empty 0) ∧
    ¬ Nonempty (Fin 0) := ⟨rfl,rfl,EnumLayout.void [] rfl⟩

-- spec: types.class.phantom types.enum mach.value.size
def singleEnum := runtime false [[.marked 0]]

-- spec: types.class.phantom types.enum mach.value.size
theorem single :
    EnumMarker.stage.check ⟨0,true,.record [.unit]⟩ = .ok (.marked 0) ∧
    EnumMarker.stage.check singleEnum = .ok (.marked 1) ∧
    EnumLayout.stage.check singleEnum = .ok (.erased EmptyLayout.empty 0) ∧
    ∀ i : Fin 1, (if i.val = 0 then 7 else 0) = 7 := by
  refine ⟨rfl,rfl,rfl,fun i => ?_⟩
  rw [EnumLayout.unique 1 false [[.marked 0]] (o := .erased EmptyLayout.empty 0) rfl i]
  rfl

-- spec: types.class.phantom types.enum mach.value.size
theorem two : EnumMarker.stage.check (runtime false [[],[]]) = .error () ∧
    EnumLayout.stage.check (runtime false [[],[]]) = .error () := ⟨rfl,rfl⟩

-- spec: types.class.phantom types.enum mach.value.size
theorem repr : EnumMarker.stage.check (runtime true [[]]) = .error () ∧
    EnumLayout.stage.check (runtime true [[]]) = .error () := ⟨rfl,rfl⟩

-- spec: types.class.phantom types.enum mach.value.size
theorem payload : EnumMarker.stage.check (runtime false [[.runtime 32]]) = .error () ∧
    EnumLayout.stage.check (runtime false [[.runtime 32]]) = .error () := ⟨rfl,rfl⟩

-- spec: types.class.phantom types.enum mach.value.size
theorem ordinary :
    EnumLayout.stage.check ⟨0,false,.variants false [[]]⟩ = .ok (.ordinary 0) := rfl

end Reference.Validity.EnumExamples

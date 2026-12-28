import Reference.Validity.DetermineAgreement

/-! The three possibilities for a parameter which has no readable
ordinary input. Defaults are consulted only in the third case.
Supplying one term, including a default, needs no comparison. -/
namespace Reference.Validity.DetermineChoice
open DetermineTree DetermineInputs DetermineAgreement PermissionInput
variable {c : Call} {p : Key} {v : Nat} (proof : Holes)

-- spec: fn.contract.determined
theorem written (h : c.written p = some v) (w : Nat) :
    Chosen proof c p w ↔ v = w ∧
      ∀ t ∈ ordinary c p ++ fromHash c p, Met proof p t v := by
  have row : collect (slot c p) = .ok (v :: (ordinary c p ++ fromHash c p)) := by
    simp [slot,h,collect]
  simp only [Chosen,← collected,row,Except.ok.injEq,List.cons.injEq]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,all⟩; exact ⟨rfl,all⟩
  · rintro ⟨rfl,all⟩; exact ⟨_,⟨rfl,rfl⟩,all⟩

-- spec: fn.contract.determined
theorem first (h : c.written p = none)
    (xs : ordinary c p ++ fromHash c p = v :: rest) (w : Nat) :
    Chosen proof c p w ↔ v = w ∧ ∀ t ∈ rest, Met proof p t v := by
  have row : collect (slot c p) = .ok (v :: rest) := by simp [slot,h,collect,xs]
  simp only [Chosen,← collected,row,Except.ok.injEq,List.cons.injEq]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,all⟩; exact ⟨rfl,all⟩
  · rintro ⟨rfl,all⟩; exact ⟨_,⟨rfl,rfl⟩,all⟩

-- spec: fn.contract.determined
theorem passed (e : Explicit c p) (h : c.written p = none)
    (xs : fromHash c p = v :: rest) (w : Nat) :
    Chosen proof c p w ↔ v = w ∧ ∀ t ∈ rest, Met proof p t v :=
  first proof h (by rw [(explicit_iff ..).mp e,List.nil_append,xs]) w

-- spec: fn.contract.determined fn.contract.determined.gives
theorem fallback (e : Explicit c p) (h : c.written p = none)
    (xs : fromHash c p = []) (w : Nat) :
    Chosen proof c p w ↔ c.fallback p = some w := by
  simp only [Chosen,explicit_slot _ _ e,h,xs]
  constructor
  · rintro ⟨ys,src,_⟩
    generalize c.fallback p = opt at *
    cases src
    rfl
  · intro available; rw [available]
    exact ⟨[],.defaulted,by simp⟩

-- spec: fn.contract.determined fn.contract.determined.gives
theorem absent (e : Explicit c p) (h : c.written p = none)
    (xs : fromHash c p = []) (d : c.fallback p = none) :
    (stage proof c).check p = .error () := by
  rw [Stage.errors]
  rintro ⟨w,ok⟩
  have bad := (fallback proof e h xs w).mp ok
  rw [d] at bad
  cases bad

-- spec: fn.contract.determined
theorem two_entries (e : Explicit c p) (h : c.written p = none)
    (xs : fromHash c p = [v,w]) :
    (stage proof c).check p = .ok v ↔ Met proof p w v := by
  rw [Stage.accepts]
  change Chosen _ _ _ _ ↔ _
  rw [passed proof e h xs]
  simp

-- spec: fn.contract.determined
theorem two_channels (e : Explicit c p) (h : c.written p = some v)
    (xs : fromHash c p = [w]) :
    (stage proof c).check p = .ok v ↔ Met proof p w v := by
  rw [Stage.accepts]
  change Chosen _ _ _ _ ↔ _
  rw [written proof h]
  simp [(explicit_iff ..).mp e,xs]

end Reference.Validity.DetermineChoice

import Reference.Validity.RestTree

/-! Lift a certificate for each invocation to the complete dependency forest, without enumerating pairs of interacting accessors. A continuation describes the parent content after the nested release and any later writes. -/
namespace Reference.Validity.RestNest
open RestFrame RestLaw RestTree
variable {V : Type}

-- spec: fn.accessor.restore core.check.release
def Certified : Plan V → Prop
  | .empty => True
  | .siblings a b => Certified a ∧ Certified b
  | .parent sub t c _ => Certified sub ∧ Safe t c

-- spec: fn.accessor.restore core.check.release
inductive Returned : Plan V → Values V → Prop where
  | empty : Returned .empty []
  | both : Returned a xs → Returned b ys → Returned (.siblings a b) (xs ++ ys)
  | parent : Returned sub xs → Allowed t c store →
      receipts c.parts store = resume xs →
      (∀ p ∈ c.parents, Restored p store) →
      Returned (.parent sub t c resume) [store]

-- spec: fn.accessor.restore core.check.release
theorem checked_all (c : Certified p) : (RestTree.stage V).check p = .ok xs ↔ Returned p xs := by
  rw [Stage.accepts]
  change Ends p xs ↔ _
  constructor
  · intro h
    induction h with
    | empty => exact .empty
    | left _ _ ih jh => exact .both (ih c.1) (jh c.2)
    | right _ _ jh ih => exact .both (ih c.1) (jh c.2)
    | close _ h eq ih => exact .parent (ih c.1) h eq (c.2 _ h)
  · intro h
    induction h with
    | empty => exact .empty
    | both _ _ ih jh => exact .left (ih c.1) (jh c.2)
    | parent _ h eq _ ih => exact .close (ih c.1) h eq

-- spec: fn.accessor.restore core.check.release
def Complete : Plan V → Prop
  | .empty => True
  | .siblings a b => Complete a ∧ Complete b
  | .parent sub t c f => Complete sub ∧
      ∀ xs, Ends sub xs → ∃ store, Allowed t c store ∧ receipts c.parts store = f xs

-- spec: fn.accessor.restore core.check.release
theorem possible (p : Plan V) : Complete p ↔ ∃ xs, Ends p xs := by
  induction p with
  | empty => exact ⟨fun _ => ⟨_,.empty⟩,fun _ => trivial⟩
  | siblings a b ih jh =>
    rw [Complete,ih,jh]
    constructor
    · rintro ⟨⟨_,x⟩,⟨_,y⟩⟩; exact ⟨_,.left x y⟩
    · rintro ⟨_,e⟩
      cases e with
      | left x y | right y x => exact ⟨⟨_,x⟩,⟨_,y⟩⟩
  | parent sub t c f ih =>
    rw [Complete,ih]
    constructor
    · rintro ⟨⟨xs,x⟩,h⟩
      obtain ⟨_,m,r⟩ := h _ x
      exact ⟨_,.close x m r⟩
    · rintro ⟨_,e⟩
      cases e with
      | close child h r =>
        refine ⟨⟨_,child⟩,fun ys y => ⟨_,h,?_⟩⟩
        rw [unique y child,r]

-- spec: fn.accessor.restore core.check.release
theorem progress (p : Plan V) (c : Certified p) (h : Complete p) :
    ∃ xs, Returned p xs ∧ ∀ ys, Ends p ys → xs = ys := by
  obtain ⟨_,e⟩ := (possible p).mp h
  exact ⟨_,(checked_all c).mp ((Stage.accepts ..).mpr e),fun _ => unique e⟩

-- spec: fn.accessor.restore core.check.release
theorem failed (p : Plan V) :
    (RestTree.stage V).check p = .error () ↔ ¬Complete p := by
  rw [Stage.errors,possible]; rfl

end Reference.Validity.RestNest

import Reference.Validity.RestRelease

/-! Static release of nested loans. A suspended parent resumes with the results of its children in binding order. Their caller may perform further writes before returning the outer parts. Siblings can be checked in either order. -/
namespace Reference.Validity.RestTree
open RestFrame RestLaw RestRelease

variable {V : Type}

-- spec: fn.accessor.restore core.check.release
abbrev Values (V : Type) := List (Store V)

-- spec: fn.accessor.restore core.check.release
inductive Plan (V : Type) where
  | empty
  | siblings (left right : Plan V)
  | parent (children : Plan V) (t : Types V) (c : Cut V)
      (resume : Values V → Endings V)

-- spec: fn.accessor.restore core.check.release
inductive Ends : Plan V → Values V → Prop where
  | empty : Ends .empty []
  | left : Ends a xs → Ends b ys → Ends (.siblings a b) (xs ++ ys)
  | right : Ends b ys → Ends a xs → Ends (.siblings a b) (xs ++ ys)
  | close : Ends children xs → Allowed t c store →
      receipts c.parts store = resume xs →
      Ends (.parent children t c resume) [store]

-- spec: fn.accessor.restore core.check.release
def verify : Plan V → Except Unit (Values V)
  | .empty => .ok []
  | .siblings a b => do
    let xs ← verify a
    let ys ← verify b
    return xs ++ ys
  | .parent sub t c f => do
    let xs ← verify sub
    let out ← ((RestRelease.stage t c).check ⟨.parent,[],f xs⟩).mapError (fun _ => ())
    return [out]

-- spec: fn.accessor.restore core.check.release
theorem checked (p : Plan V) (vs : Values V) :
    verify p = .ok vs ↔ Ends p vs := by
  constructor
  · induction p generalizing vs with
    | empty => intro e; cases e; exact .empty
    | siblings a b ih jh =>
      rw [verify,bind_ok]
      rintro ⟨xs,h,q⟩
      rw [bind_ok] at q
      obtain ⟨ys,g,r⟩ := q
      cases r
      exact .left (ih _ h) (jh _ g)
    | parent sub t c f ih =>
      rw [verify,bind_ok]
      rintro ⟨xs,h,q⟩
      rw [bind_ok] at q
      obtain ⟨store,g,r⟩ := q
      cases r
      cases eq : (RestRelease.stage t c).check ⟨.parent,[],f xs⟩ with
      | error => rw [eq] at g; cases g
      | ok s =>
        rw [eq] at g; cases g
        have ok := (released ..).mp eq
        exact .close (ih _ h) ok.2.2.1 ok.2.2.2
  · intro h
    induction h with
    | empty => rfl
    | left _ _ ih jh | right _ _ jh ih => rw [verify,ih,jh]; rfl
    | @close _ _ t c store resume _ a r ih =>
      have ok := arbitrary_write t c a
      rw [r] at ok
      rw [verify,bind_ok]; refine ⟨_,ih,?_⟩; rw [ok]; rfl

-- spec: fn.accessor.restore core.check.release
def stage (V : Type) := Stage.ofDecision (verify (V := V)) Ends checked

-- spec: fn.accessor.restore core.check.release
theorem unique (a : Ends p xs) (b : Ends p ys) : xs = ys :=
  (stage _).unique a b

-- spec: fn.accessor.restore core.check.release
theorem child_first {children : Plan V} (a : Ends (.parent children t c f) vs) :
    ∃ xs store, Ends children xs ∧ vs = [store] ∧
      (RestRelease.stage t c).check ⟨.parent,[],f xs⟩ = .ok store := by
  cases a with
  | close sub m r => exact ⟨_,_,sub,rfl,(released ..).mpr ⟨rfl,rfl,m,r⟩⟩

-- spec: fn.accessor.restore core.check.release
theorem no_bypass {children : Plan V} (bad : (stage V).check children = .error ())
    (t : Types V) (c : Cut V) (f : Values V → Endings V) :
    (stage V).check (.parent children t c f) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  obtain ⟨_,_,e,_⟩ := child_first h
  exact (stage _).exclusive e ((Stage.errors ..).mp bad)

end Reference.Validity.RestTree

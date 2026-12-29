import Reference.Validity.BodyContext

namespace Reference.Validity.BodyDirection
open OpeningAccess BodyContext

-- spec: logic.unfold.context logic.unfold.lookup
def target (m : Member) : Target :=
  ⟨m.location.home,.member (outer m.receiver)⟩

-- spec: logic.unfold.context logic.unfold.lookup
theorem member (m n : Member) :
    permits (caller m) (target n) = true ↔
      Descendant n.location.home m.location.home ∧ outer m.receiver = outer n.receiver := by
  simp [allowed,Allowed,caller,target]

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem antisymmetric (a b : Home) (down : Descendant a b) (up : Descendant b a) :
    a = b := by
  rcases a with ⟨u,p⟩
  rcases b with ⟨v,q⟩
  obtain ⟨rfl,xs,h⟩ := down
  obtain ⟨_,ys,k⟩ := up
  dsimp at h k
  subst q
  have len := congrArg List.length k
  simp only [List.length_append] at len
  have same : xs.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp same,List.append_nil]

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem separate (base : Home) (a b : Nat) (x y : List Nat) (ne : a ≠ b) :
    ¬ Descendant ⟨base.unitId,base.path ++ a :: x⟩ ⟨base.unitId,base.path ++ b :: y⟩ := by
  rintro ⟨_,rest,h⟩
  simp only [List.append_assoc,List.cons_append,List.append_cancel_left_eq,
    List.cons.injEq] at h
  exact ne h.1

-- spec: logic.unfold.context logic.unfold.lookup
theorem reciprocal (m n : Member) :
    (permits (caller m) (target n) = true ∧ permits (caller n) (target m) = true) ↔
      caller m = caller n := by
  rw [member,member,same]
  constructor
  · rintro ⟨⟨down,id⟩,up,_⟩
    exact ⟨antisymmetric _ _ up down,id⟩
  · rintro ⟨home,id⟩
    have self : Descendant n.location.home n.location.home := ⟨rfl,[],List.append_nil _⟩
    rw [home,id]
    exact ⟨⟨self,rfl⟩,self,rfl⟩

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem inherited (a b : Member) (t : Target)
    (child : permits (caller b) (target a) = true)
    (original : permits (caller a) t = true) :
    permits (caller b) t = true := by
  obtain ⟨down,id⟩ := (member ..).mp child
  obtain ⟨prior,owner⟩ := (allowed ..).mp original
  refine (allowed ..).mpr ⟨descend _ _ _ prior down,?_⟩
  change t.owner = .free ∨ ∃ r, t.owner = .member r ∧ some (outer b.receiver) = some r
  rw [id]
  exact owner

-- spec: logic.unfold.context logic.unfold.lookup logic.unfold.helpers
theorem foreign (m : Member) (t : Target)
    (ne : t.home.unitId ≠ m.location.home.unitId) :
    permits (caller m) t = false := cross_unit _ _ ne

end Reference.Validity.BodyDirection

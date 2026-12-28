import Reference.Validity.YieldColumns

/-! Projection from a mixed result. All other owned results must
be droppable. A selected place stays a place. The other places remain
covered by the one hold until its release. -/
namespace Reference.Validity.YieldPick
open YieldColumns

variable (drop : Nat → Prop) [DecidablePred drop]

-- spec: fn.accessor.mixed fn.accessor.one
def due (xs : List Piece) := xs.filterMap own

-- spec: fn.accessor.mixed fn.accessor.one
def Allowed (ps : List Piece) (i : Nat) (out : Piece × List Nat) :=
  ∃ left right, ps = left ++ out.1 :: right ∧ left.length = i ∧
    out.2 = due (left ++ right) ∧ (∀ n ∈ out.2, drop n)

-- spec: fn.accessor.mixed fn.accessor.one
def pick (i : Nat) (ps : List Piece) : Except Unit (Piece × List Nat) :=
  match ps[i]? with
  | none => .error ()
  | some p =>
    let ds := due (ps.take i ++ ps.drop (i + 1))
    if ds.all (fun n => decide (drop n)) then .ok (p,ds) else .error ()

-- spec: fn.accessor.mixed fn.accessor.one
theorem focus (l r : List Piece) (p : Piece) :
    pick drop l.length (l ++ p :: r) =
      if (due (l ++ r)).all (fun n => decide (drop n)) then .ok (p,due (l ++ r)) else .error () := by
  rw [pick,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.take_left,← List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero]

-- spec: fn.accessor.mixed fn.accessor.one
theorem picked (i : Nat) (ps : List Piece) (out : Piece × List Nat) :
    pick drop i ps = .ok out ↔ Allowed drop ps i out := by
  constructor
  · unfold pick
    split
    · intro h; cases h
    · rename_i p eq
      dsimp only
      split
      · rename_i all
        intro h
        cases h
        obtain ⟨hi,rfl⟩ := List.getElem_of_getElem? eq
        simp only [List.all_eq_true,decide_eq_true_eq] at all
        refine ⟨ps.take i,ps.drop (i+1),?_,?_,rfl,all⟩
        · exact ((List.take_append_drop i ps).symm.trans
            (congrArg (ps.take i ++ ·) (List.drop_eq_getElem_cons hi)))
        · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
      · intro h; cases h
  · rcases out with ⟨p,ds⟩
    rintro ⟨l,r,rfl,rfl,h,ok⟩
    change ds = due (l ++ r) at h
    subst ds
    rw [focus,ite_eq_left (List.all_eq_true.mpr (fun _ m => decide_eq_true (ok _ m)))]

-- spec: fn.accessor.mixed fn.accessor.one
def stage (i : Nat) := Stage.ofDecision (pick drop i)
  (fun ps out => Allowed drop ps i out) (picked drop i)

-- spec: fn.accessor.mixed fn.accessor.one
theorem linear (i : Nat) (ps : List Piece) (h : ps = l ++ p :: r)
    (len : l.length = i) (m : n ∈ due (l ++ r)) (no : ¬drop n) :
    (stage drop i).check ps = .error () := by
  subst i ps
  change (pick drop _ _).mapError _ = _
  have bad : ¬∀ k ∈ due (l ++ r), drop k := fun all => no (all _ m)
  rw [focus,ite_eq_right (by simpa only [List.all_eq_true,decide_eq_true_eq] using bad)]
  rfl

end Reference.Validity.YieldPick

import Reference.Validity.LoanCheck

/-! The list of terms is exactly the proof projection of the
current tuple. Inner lists stay with their nodes, even if a child
starts at the same position as the next outer component. -/
namespace Reference.Validity.LoanOrder
open LoanShape LoanRead LoanCheck TupleValues TupleOperand

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def proofOf : Value → Option Nat
  | .proof h => some h
  | _ => none

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem nonproof (v : Value) (h : kind v ≠ .proof) : proofOf v = none := by
  cases v <;> simp_all [kind,proofOf]

variable (e : Context)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem shape (ok : Checked e pre xs g r) :
    ghost xs = false ∧ count g.parts = places xs ∧ count r.core.parts = places xs ∧
    g.terms.length = (proofs xs).length ∧ r.core.terms.length = (proofs xs).length := by
  induction ok <;>
    simp_all [done,empty,readOne,includeTerm,includeGroup,one,nest,attach,ghost,places,count,proofs]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem ordered (ok : Checked e pre xs g r) :
    r.values.filterMap proofOf = r.core.terms := by
  induction ok with
  | nil => rfl
  | @place _ k _ i _ _ _ v _ ih =>
    have h := classified _ _ v
    have ne : kind (e.atCall i) ≠ .proof := by
      rw [h]; change LoanShape.data k ≠ .proof; cases k <;> simp [LoanShape.data]
    simp [readOne,nonproof _ ne,ih,one]
  | @whole _ _ i _ _ _ _ v _ ih =>
    have ne : kind (e.atCall i) ≠ .proof := by rw [classified _ _ v]; intro q; cases q
    simp only [readOne,List.filterMap_cons,nonproof _ ne,ih,one]
  | proof _ _ ih => simp [includeTerm,proofOf,attach,ih]
  | nested _ _ _ _ _ ih =>
    simp [includeGroup,List.filterMap_cons,proofOf,tuple,nest,ih]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem slot (ok : Checked e pre xs g r) {i : Nat}
    (m : r.values[i]? = some (.proof h)) :
    r.core.terms[((r.values.take i).filterMap proofOf).length]? = some h := by
  rw [← ordered e ok]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp m
  conv => lhs; arg 1; arg 2; rw [← List.take_append_drop i r.values]
  rw [List.drop_eq_getElem_cons lt,eq,List.filterMap_append,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

-- Every output under a concrete Core input retains the exact
-- input. The auxiliary predicate also admits suffixes.
-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def Concrete (g : Group (Option Nat)) := ∃ q, g = written q

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem same (ok : Checked e pre xs g r) (p : Concrete g) :
    g = written r.core := by
  induction ok with
  | nil => rfl
  | place _ _ ih | whole _ _ ih =>
    obtain ⟨⟨ps,ts⟩,h⟩ := p
    cases ps <;> simp [one,written,liftParts] at h
    obtain ⟨⟨rfl,f⟩,u⟩ := h
    exact congrArg (one _) (ih ⟨⟨_,ts⟩,Group.mk.injEq .. |>.mpr ⟨f,u⟩⟩)
  | proof w _ ih =>
    obtain ⟨⟨ps,ts⟩,h⟩ := p
    cases ts <;> simp [attach,written] at h
    obtain ⟨f,rfl,u⟩ := h
    obtain ⟨rfl,_⟩ := (supplied e).mp w
    exact congrArg (attach _) (ih ⟨⟨ps,_⟩,Group.mk.injEq .. |>.mpr ⟨f,u⟩⟩)
  | nested _ _ _ _ child ih =>
    obtain ⟨⟨ps,ts⟩,h⟩ := p
    cases ps <;> simp [nest,written,liftParts] at h
    obtain ⟨⟨f,u,p⟩,v⟩ := h
    exact congr (congrArg nest (child ⟨⟨_,_⟩,Group.mk.injEq .. |>.mpr ⟨f,u⟩⟩))
      (ih ⟨⟨_,ts⟩,Group.mk.injEq .. |>.mpr ⟨p,v⟩⟩)

end Reference.Validity.LoanOrder

import Reference.Validity.LoanCore

/-! Runtime projection keeps the ordered place tree that
ordinary tuple borrowing uses. There is no storage for a proof,
including proofs carried on a nested node. -/
namespace Reference.Validity.LoanErase
open LoanShape LoanCheck LoanRead

-- spec: core.check.place-tuple.proofs
inductive Tree where
  | nil
  | one (i : Nat) (rest : Tree)
  | node (child rest : Tree)

variable {A : Type}

-- spec: core.check.place-tuple.proofs
def erase : Parts A → Tree
  | .nil => .nil
  | .one i ps => .one i (erase ps)
  | .node qs _ ps => .node (erase qs) (erase ps)

-- spec: core.check.place-tuple.proofs
inductive Projects : Parts A → Tree → Prop where
  | nil : Projects .nil .nil
  | one : Projects ps t → Projects (.one i ps) (.one i t)
  | node : Projects qs u → Projects ps t → Projects (.node qs ts ps) (.node u t)

-- spec: core.check.place-tuple.proofs
theorem erased (xs : Parts A) (t : Tree) :
    erase xs = t ↔ Projects xs t := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | one _ _ h => exact .one h
    | node _ _ _ a b => exact .node a b
  · intro h; induction h <;> simp_all [erase]

-- spec: core.check.place-tuple.proofs
def stage : Stage (Group Nat) Tree Unit where
  valid g := Projects g.parts
  rejects _ _ := False
  check g := .ok (erase g.parts)
  accepts _ _ := by rw [Except.ok.injEq,erased]
  errors _ _ := by simp

-- spec: core.check.place-tuple.proofs
theorem invisible (ps : Parts Nat) (xs ys : List Nat) :
    stage.check ⟨ps,xs⟩ = stage.check ⟨ps,ys⟩ := rfl

-- spec: core.check.place-tuple.proofs
theorem inner (qs ps : Parts Nat) (xs ys : List Nat) :
    erase (.node qs xs ps) = erase (.node qs ys ps) := rfl

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def original : Source → Tree
  | .nil => .nil
  | .place _ i s => .one i (original s)
  | .term _ s => original s
  | .nested q s => .node (original q) (original s)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem supplied (ok : LoanSource.Lowers m xs s g) :
    erase g.parts = original s := by
  induction ok <;> simp_all [original,erase,empty,one,attach,nest]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem retained (ok : Checked e pre xs g r) :
    erase r.core.parts = erase g.parts := by
  induction ok <;>
    simp_all [readOne,includeTerm,includeGroup,done,empty,one,attach,nest,erase]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem compiled (ok : (LoanCore.pipeline e xs).check s = .ok r) :
    stage.check r.core = .ok (original s) := by
  obtain ⟨_,⟨_,_,h⟩,v⟩ := (LoanCore.source ..).mp ok
  exact congrArg Except.ok ((retained v).trans (supplied h))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
inductive Level : Tree → Tree → Prop where
  | here : Level (.node q ps) q
  | descend : Level q t → Level (.node q ps) t
  | next : Level ps t → Level (.node q ps) t
  | later : Level ps t → Level (.one i ps) t

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem nonempty {xs : Parts A} (a : 0 < count xs) : erase xs ≠ .nil := by
  cases xs <;> simp_all [erase,count]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem nested (ok : Checked e pre xs g r) :
    ∀ t, Level (erase r.core.parts) t → t ≠ .nil := by
  induction ok with
  | nil => intro t h; cases h
  | place _ _ ih | whole _ _ ih =>
    intro t h; cases h with | later m => exact ih t m
  | proof _ _ ih => exact ih
  | nested a c _ _ l right =>
    intro t h
    cases h with
    | here => exact nonempty (by rw [(LoanOrder.shape _ c).2.2.1]; exact a)
    | descend m => exact l t m
    | next m => exact right t m

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem every (ok : LoanCore.Valid e pre xs g vs) :
    erase g.parts ≠ .nil ∧ ∀ t, Level (erase g.parts) t → t ≠ .nil :=
  ⟨nonempty (LoanCore.ordered _ ok).2.2,nested ok.2⟩

end Reference.Validity.LoanErase

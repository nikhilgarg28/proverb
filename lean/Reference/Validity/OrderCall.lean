import Reference.Validity.OrderEntry

/-! Selection can fail. An unordered answer from a selected method
is a successful observation. Both comparisons use the shared-argument
judgment, and retain the state containing the two places. -/
namespace Reference.Validity.OrderCall
open Reference.Validity.Structural OrderRelation EqualityCall

variable {I R S M State : Type} {v : View R S M} {g : Grade} (a : Operands R State)

-- spec: gen.std.ordering values.modes.operators
def evaluate (m : Method v g) : Option Ordering × State :=
  (m.cmp (a.left a.state) (a.right a.state),a.state)

-- spec: gen.std.ordering gen.std values.modes.operators
def Valid (m : Method v g) (out : Option Ordering × State) : Prop :=
  DescribesResult m.le (v.model (v.snap (a.left a.state))) (v.model (v.snap (a.right a.state)))
    out.1 ∧ out.2 = a.state

-- spec: gen.std.ordering gen.std values.modes.operators
theorem evaluated (m : Method v g) (out : Option Ordering × State) :
    evaluate a m = out ↔ Valid a m out := by
  constructor
  · rintro rfl; exact ⟨m.agrees ..,rfl⟩
  · intro h; exact Prod.ext (OrderRelation.unique (m.agrees ..) h.1) h.2.symm

-- spec: gen.std.ordering values.modes.operators
def execution : Stage (Method v g) (Option Ordering × State) Empty where
  check m := .ok (evaluate a m)
  valid := Valid a
  rejects _ _ := False
  accepts m out := by rw [Except.ok.injEq]; exact evaluated a m out
  errors _ e := nomatch e

variable (entry : Stage I (Method v g) Unit)

-- spec: gen.std.ordering values.modes.operators
def pipeline : Stage ((Nat × Nat) × I) (Option Ordering × State) (Sum Unit (Sum Unit Empty)) :=
  (arguments I).thenDo (entry.thenDo (execution a))

-- spec: gen.std.ordering gen.std values.modes.operators
theorem run (types : Nat × Nat) (i : I) (out : Option Ordering × State) :
    (pipeline a entry).check (types,i) = .ok out ↔ types.1 = types.2 ∧
      ∃ m, entry.valid i m ∧ Valid a m out := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨j,⟨⟨_,same,_⟩,rfl⟩,ms⟩
    exact ⟨same,ms⟩
  · rintro ⟨same,ms⟩
    exact ⟨i,⟨⟨⟨types.1,.shared,.shared⟩,same,rfl,rfl,rfl⟩,rfl⟩,ms⟩

-- spec: gen.std.ordering
theorem rejected (types : Nat × Nat) (i : I) :
    (∃ e, (pipeline a entry).check (types,i) = .error e) ↔
      types.1 ≠ types.2 ∨ ¬ ∃ m, entry.valid i m := by
  constructor
  · rintro ⟨e,h⟩
    by_cases same : types.1 = types.2
    · right
      rintro ⟨m,ok⟩
      have yes := (run a entry types i (evaluate a m)).mpr
        ⟨same,m,ok,(evaluated a m _).mp rfl⟩
      simp [h] at yes
    · exact .inl same
  · intro no
    cases h : (pipeline a entry).check (types,i) with
    | error e => exact ⟨e,rfl⟩
    | ok out =>
      obtain ⟨same,m,ok,_⟩ := (run ..).mp h
      exact (no.elim (fun diff => diff same) (fun absent => absent ⟨m,ok⟩)).elim

-- spec: gen.std.ordering gen.std.logical
theorem unordered (ty : Nat) (i : I) :
    (pipeline a entry).check ((ty,ty),i) = .ok (none,a.state) ↔
    ∃ m, entry.valid i m ∧
      ¬ m.le (v.model (v.snap (a.left a.state))) (v.model (v.snap (a.right a.state))) ∧
      ¬ m.le (v.model (v.snap (a.right a.state))) (v.model (v.snap (a.left a.state))) := by
  simp only [run,Valid,DescribesResult,true_and,and_true]

-- spec: gen.std.ordering gen.std.equality
theorem equal (ty : Nat) (i : I) :
    (pipeline a entry).check ((ty,ty),i) = .ok (some .eq,a.state) ↔
    (∃ m, entry.valid i m) ∧ v.eq (a.left a.state) (a.right a.state) = true := by
  rw [run]
  constructor
  · rintro ⟨_,m,ok,h⟩
    exact ⟨⟨m,ok⟩,(agrees_eq m ..).mp (congrArg Prod.fst ((evaluated ..).mpr h))⟩
  · rintro ⟨⟨m,ok⟩,eq⟩
    exact ⟨rfl,m,ok,(evaluated ..).mp (Prod.ext ((agrees_eq m ..).mpr eq) rfl)⟩

end Reference.Validity.OrderCall

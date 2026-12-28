import Reference.Validity.YieldBase

/-! Borrowed edges in an already typed derivation, with the
actual mode of each alias and each callee input. A projection
keeps the derivation. An accessor checks every borrowed input
including permissions, even when it can return just one place.
Owned arguments are not edges. -/
namespace Reference.Validity.YieldOrigin
open YieldBase SepPath

-- spec: fn.accessor.origin core.check.accessor-def
inductive Expr where
  | direct (root : Root)
  | part (parent : Expr) (step : Step)
  | alias (held : Loan) (parent : Expr)
  | call (offered : Loan) (args : List (Loan × Expr))

-- A mutable call result needs a mutable source among the inputs.
-- A shared result can originate in permanent storage with no inputs.
-- spec: fn.accessor.origin core.check.accessor-def
def Backed (m : Loan) (xs : List (Loan × Expr)) :=
  m = .shared ∨ ∃ p ∈ xs, p.1 = .exclusive

-- spec: fn.accessor.origin core.check.accessor-def
inductive Rooted : Expr → Loan → Prop where
  | direct : Supports r m → Rooted (.direct r) m
  | part : Rooted e m → Rooted (.part e step) m
  | alias : Provides held m → Rooted e held → Rooted (.alias held e) m
  | call : Provides offered m → Backed offered xs →
      (∀ p ∈ xs, Rooted p.2 p.1) → Rooted (.call offered xs) m

-- spec: fn.accessor.origin core.check.accessor-def
theorem smaller (a : Loan) {xs : List (Loan × Expr)} {p : Loan × Expr}
    (h : p ∈ xs) : sizeOf p.2 < 1 + sizeOf a + sizeOf xs := by
  obtain ⟨m,e⟩ := p
  have lt := List.sizeOf_lt_of_mem h
  simp at lt ⊢
  omega

mutual
-- spec: fn.accessor.origin core.check.accessor-def
def valid (e : Expr) (m : Loan) : Bool :=
  match e with
  | .direct x => (base x).any (can · m)
  | .part p _ => valid p m
  | .alias a p => can a m && valid p a
  | .call a xs =>
    can a m && (decide (a = .shared) || xs.any (fun p => decide (p.1 = .exclusive))) &&
      allInputs xs
termination_by structural e

-- spec: fn.accessor.origin core.check.accessor-def
def allInputs (xs : List (Loan × Expr)) : Bool :=
  match xs with
  | [] => true
  | p :: ps => oneInput p && allInputs ps
termination_by structural xs

-- spec: fn.accessor.origin core.check.accessor-def
def oneInput (p : Loan × Expr) : Bool :=
  match p with
  | (m,e) => valid e m
termination_by structural p
end

-- spec: fn.accessor.origin core.check.accessor-def
theorem checked_inputs (xs : List (Loan × Expr)) :
    allInputs xs = true ↔ ∀ p ∈ xs, valid p.2 p.1 = true := by
  induction xs with
  | nil => simp [allInputs]
  | cons p ps ih => cases p; simp [allInputs,oneInput,ih]

-- spec: fn.accessor.origin core.check.accessor-def
theorem permitted (e : Expr) (m : Loan) :
    valid e m = true ↔ Rooted e m := by
  cases e with
  | direct x =>
    rw [valid]
    simp only [Option.any_eq_true,permission,supports]
    exact ⟨.direct,by intro h; cases h; assumption⟩
  | part p t =>
    rw [valid,permitted p]
    exact ⟨.part,by intro h; cases h; assumption⟩
  | alias a p =>
    rw [valid,Bool.and_eq_true,permission,permitted p]
    exact ⟨fun ⟨h,j⟩ => .alias h j,by intro h; cases h; exact ⟨by assumption,by assumption⟩⟩
  | call a xs =>
    rw [valid]
    simp only [Bool.and_eq_true,permission,Bool.or_eq_true,decide_eq_true_eq,
      List.any_eq_true,checked_inputs]
    constructor
    · rintro ⟨⟨mode,back⟩,args⟩
      exact .call mode back fun p h => (permitted p.2 p.1).mp (args p h)
    · intro h
      cases h with
      | call h b r => exact ⟨⟨h,b⟩,fun p m => (permitted p.2 p.1).mpr (r p m)⟩
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact smaller _ (by assumption)

-- spec: fn.accessor.origin core.check.accessor-def
def inspect (m : Loan) (e : Expr) : Except Unit Expr :=
  if valid e m then .ok e else .error ()

-- spec: fn.accessor.origin core.check.accessor-def
theorem inspected (m : Loan) (e t : Expr) :
    inspect m e = .ok t ↔ Rooted e m ∧ e = t := by
  simp only [inspect,← permitted]
  split <;> simp_all

-- spec: fn.accessor.origin core.check.accessor-def
def stage (m : Loan) :=
  Stage.ofDecision (inspect m) (fun e t => Rooted e m ∧ e = t) (inspected m)

-- spec: fn.accessor.origin core.check.accessor-def
theorem rejected (e : Expr) (m : Loan) :
    (stage m).check e = .error () ↔ ¬Rooted e m := by
  rw [Stage.errors]
  change (¬ ∃ t, Rooted e m ∧ e = t) ↔ _
  simp

end Reference.Validity.YieldOrigin

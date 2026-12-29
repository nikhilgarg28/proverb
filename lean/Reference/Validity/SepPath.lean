import Reference.Validity.Traversal

/-! Compare already resolved places. Identities in indices
and bounds are terms, so two different identities can denote the
same integer. Component names have already been resolved within
their struct. The result records the first difference alone. -/
namespace Reference.Validity.SepPath
-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
inductive Step where
  | field (key : Nat)
  | elem (index : Nat)
  | range (lo hi : Nat)
  deriving DecidableEq

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
abbrev Path := List Step

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
structure Place where
  root : Nat
  path : Path

-- spec: core.check.apart values.exclusive.elements
inductive Goal where
  | different (i j : Nat)
  | outside (i lo hi : Nat)
  | disjoint (lo₁ hi₁ lo₂ hi₂ : Nat)
  deriving DecidableEq

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
inductive Result where
  | apart
  | blocked
  | proof (g : Goal)
  deriving DecidableEq

-- If the first different steps cannot project from a common type,
-- there is no comparison. Identical steps continue down the path.
-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def fork : Step → Step → Option Result
  | .field _,.field _ => some .apart
  | .elem i,.elem j => some (.proof (.different i j))
  | .elem i,.range a b | .range a b,.elem i => some (.proof (.outside i a b))
  | .range a b,.range c d => some (.proof (.disjoint a b c d))
  | _,_ => none

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
inductive Diverges : Step → Step → Result → Prop where
  | fields : i ≠ j → Diverges (.field i) (.field j) .apart
  | elements : i ≠ j → Diverges (.elem i) (.elem j) (.proof (.different i j))
  | before : Diverges (.elem i) (.range a b) (.proof (.outside i a b))
  | after : Diverges (.range a b) (.elem i) (.proof (.outside i a b))
  | ranges : (a,b) ≠ (c,d) →
      Diverges (.range a b) (.range c d) (.proof (.disjoint a b c d))

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem branches (x y : Step) (r : Result) :
    x ≠ y ∧ fork x y = some r ↔ Diverges x y r := by
  constructor
  · cases x <;> cases y <;> simp only [fork] <;> rintro ⟨ne,h⟩ <;> cases h
    · exact .fields (by intro p; cases p; contradiction)
    · exact .elements (by intro p; cases p; contradiction)
    · exact .before
    · exact .after
    · exact .ranges (by rintro p; cases p; contradiction)
  · intro h
    cases h <;> simp_all [fork]

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def classify : Path → Path → Option Result
  | [],_ | _,[] => some .blocked
  | x :: xs,y :: ys => if x = y then classify xs ys else fork x y

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
inductive First : Path → Path → Result → Prop where
  | left : First [] ys .blocked
  | right : First xs [] .blocked
  | same : First xs ys r → First (x :: xs) (x :: ys) r
  | split : Diverges x y r → First (x :: xs) (y :: ys) r

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem classified (xs ys : Path) (r : Result) :
    classify xs ys = some r ↔ First xs ys r := by
  constructor
  · induction xs generalizing ys with
    | nil => intro h; cases h; exact .left
    | cons x xs ih =>
      cases ys with
      | nil => intro h; cases h; exact .right
      | cons y ys =>
        rw [classify]; split
        · rename_i eq; cases eq; exact fun h => .same (ih ys h)
        · exact fun h => .split ((branches ..).mp ⟨by assumption,h⟩)
  · intro h
    induction h with
    | left => rfl
    | right => cases ‹Path› <;> rfl
    | same _ ih => rw [classify,ite_eq_left rfl,ih]
    | split d =>
      obtain ⟨ne,h⟩ := (branches ..).mpr d
      rw [classify,ite_eq_right ne,h]

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def compare (x y : Place) :=
  if x.root = y.root then classify x.path y.path else some Result.apart

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def Verdict (x y : Place) (r : Result) :=
  (x.root ≠ y.root ∧ r = .apart) ∨ (x.root = y.root ∧ First x.path y.path r)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem compared (x y : Place) (r : Result) :
    compare x y = some r ↔ Verdict x y r := by
  by_cases eq : x.root = y.root
  · simp [compare,Verdict,eq,classified]
  · simp [compare,Verdict,eq,eq_comm]

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def stage (x : Place) := Stage.ofDecision
  (fun y => match compare x y with | some v => .ok v | none => Except.error ()) (Verdict x) (by
    intro y r
    rw [← compared]
    cases compare x y <;> simp)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem common (pre xs ys : Path) :
    classify (pre ++ xs) (pre ++ ys) = classify xs ys := by
  induction pre <;> simp_all [classify]

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem parent (xs rest : Path) :
    classify xs (xs ++ rest) = some .blocked ∧
    classify (xs ++ rest) xs = some .blocked := by
  simpa only [List.append_nil,classify] using
    And.intro (common xs [] rest)
      ((common xs rest []).trans (by cases rest <;> rfl : classify rest [] = some .blocked))

end Reference.Validity.SepPath

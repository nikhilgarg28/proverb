import Reference.Validity.ConstIdentity

/-! At each occurrence of a binder the surrounding type judgment supplies
an argument of the declared type. The receiver and the trait arguments
are a single sequence, with no restriction on length or multiplicity. -/
namespace Reference.Validity.ConstUses
open ConstDispatch ConstIdentity ConstApplication ConstPattern

variable {V : Nat → Type} {A : Type} {ids : List Nat}
    (known : (i : Nat) → Nat → List A → Option (V i))

-- spec: gen.impl.const types.arg.const.same
inductive Occurs (i : Nat) (x : Argument (V i) A) :
    {ns : List Nat} → Values (fun n => Argument (V n) A) ns → Prop where
  | here : Occurs i x (.cons x rest)
  | later : Occurs i x rest → Occurs i x (.cons y rest)

/-- Pairwise phrasing of the language rule, independent of which
occurrence supplies the first binding. -/
-- spec: gen.impl.const types.arg.const.same
def Compatible (xs : Values (fun n => Argument (V n) A) ids) : Prop :=
  ∀ i x y, Occurs i x xs → Occurs i y xs → Same (known i) x y

-- spec: gen.impl.const types.arg.const.same
def keys : {ns : List Nat} → Values (fun n => Argument (V n) A) ns →
    Values (fun n => Key (V n) A) ns
  | _, .nil => .nil
  | _, .cons (id := i) x rest => .cons (key (known i) x) (keys rest)

-- spec: gen.impl.const types.arg.const.same
theorem realizes (xs : Values (fun n => Argument (V n) A) ids)
    (env : (i : Nat) → Option (Key (V i) A)) :
    Matches env (keys known xs) ↔
      ∀ i x, Occurs i x xs → env i = some (key (known i) x) := by
  constructor
  · intro h i x occurs
    induction occurs with
    | here => exact h.1
    | later _ ih => exact ih h.2
  · intro h
    induction xs with
    | nil => trivial
    | cons _ _ ih => exact ⟨h _ _ .here, ih (fun _ _ hit => h _ _ (.later hit))⟩

-- spec: gen.impl.const types.arg.const.same
theorem substitution (xs : Values (fun n => Argument (V n) A) ids) :
    (∃ env, Matches env (keys known xs)) ↔ Compatible known xs := by
  constructor
  · rintro ⟨env, good⟩ i x y hx hy
    have h := (realizes ..).mp good
    exact (identity ..).mpr (Option.some.inj ((h i x hx).symm.trans (h i y hy)))
  · intro compatible
    have binding (i : Nat) : ∃ k : Option (Key (V i) A),
        ∀ x, Occurs i x xs → k = some (key (known i) x) := by
      by_cases hit : ∃ x, Occurs i x xs
      · obtain ⟨x, hx⟩ := hit
        exact ⟨some (key (known i) x), fun y hy =>
          congrArg some ((identity ..).mp (compatible i x y hx hy))⟩
      · exact ⟨none, fun x hx => False.elim (hit ⟨x,hx⟩)⟩
    exact ⟨fun i => Classical.choose (binding i),
      (realizes ..).mpr (fun i => Classical.choose_spec (binding i))⟩

variable [∀ i, DecidableEq (V i)] [DecidableEq A]

/-- Computing from the first occurrence is exact for the pairwise rule. -/
-- spec: gen.impl.const types.arg.const.same
theorem pairwise (xs : Values (fun n => Argument (V n) A) ids) :
    agrees (assignment (keys known xs)) (keys known xs) = true ↔ Compatible known xs :=
  (consistent _).trans (substitution ..)

variable {D : Type} {slots : D → List Nat}
    (head : D → Slots) (ds : List D)
    (actual : Slots → (d : D) → Values (fun n => Argument (V n) A) (slots d))

/-- Only a unique ordinary candidate reaches the argument comparison.
The family of actuals is indexed by each declaration's resolved slots. -/
-- spec: gen.impl.const types.arg.const.same
def dispatch (q : Slots) : Except Fault D :=
  applyRow (fun d => keys known (actual q d)) (candidates head ds q)

-- spec: gen.impl.const types.arg.const.same
theorem success (q : Slots) (d : D) :
    dispatch known head ds actual q = .ok d ↔
      candidates head ds q = [d] ∧ Compatible known (actual q d) := by
  rw [dispatch, applies, substitution]

-- spec: gen.impl.const types.arg.const.same
theorem mismatch (q : Slots) :
    dispatch known head ds actual q = .error .disagreement ↔
      ∃ d, candidates head ds q = [d] ∧ ¬ Compatible known (actual q d) := by
  simp only [dispatch, failures, Failure, substitution]

-- spec: gen.impl.const types.arg.const.same
def stage : Stage Slots D Fault where
  valid q d := candidates head ds q = [d] ∧ Compatible known (actual q d)
  rejects q
    | .missing => candidates head ds q = []
    | .ambiguous => 2 ≤ (candidates head ds q).length
    | .disagreement => ∃ d, candidates head ds q = [d] ∧ ¬ Compatible known (actual q d)
  check := dispatch known head ds actual
  accepts := success known head ds actual
  errors q e := by cases e <;> simp only [dispatch, failures, Failure, substitution]

end Reference.Validity.ConstUses

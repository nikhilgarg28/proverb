import Reference.Validity.LogicalIndex
import Reference.Validity.Traversal

/-! An index is a typed term. The available proof judgment on pairs of
terms is an input, so this rule needs no equality test on their values.
The resulting list retains the exact requested terms. -/
namespace Reference.Validity.IndexProof

variable {I V E : Type} (p : Stage (I × I) Unit E)

-- spec: gen.trait.logical gen.impl.coherence
inductive Matches : List I → List I → Prop where
  | nil : Matches [] []
  | cons : p.valid (a,b) () → Matches xs ys → Matches (a :: xs) (b :: ys)

-- spec: gen.trait.logical gen.impl.coherence
def check : List I → List I → Except Unit (List I)
  | [], [] => .ok []
  | x :: xs, y :: ys =>
    match p.check (x,y) with
    | .ok () => List.cons y <$> check xs ys
    | .error _ => .error ()
  | _, _ => .error ()

-- spec: gen.trait.logical gen.impl.coherence
theorem checked (xs ys out : List I) :
    check p xs ys = .ok out ↔ Matches p xs ys ∧ ys = out := by
  constructor
  · induction xs generalizing ys out with
    | nil =>
      cases ys with
      | nil => exact fun h => ⟨.nil,Except.ok.inj h⟩
      | cons => intro h; contradiction
    | cons x xs ih =>
      cases ys with
      | nil => intro h; contradiction
      | cons y ys =>
        rw [check]
        cases h : p.check (x,y) with
        | error => intro no; contradiction
        | ok u =>
          cases u
          intro eq
          obtain ⟨tail,ok,rfl⟩ := (map_ok ..).mp eq
          obtain ⟨more,rfl⟩ := ih _ _ ok
          exact ⟨.cons ((p.accepts ..).mp h) more,rfl⟩
  · rintro ⟨ok,rfl⟩
    induction ok with
    | nil => rfl
    | cons h _ ih => rw [check,(p.accepts ..).mpr h,ih]; rfl

-- spec: gen.trait.logical gen.impl.coherence
def stage (xs : List I) : Stage (List I) (List I) Unit :=
  Stage.ofDecision (check p xs) (fun ys out => Matches p xs ys ∧ ys = out) (checked p xs)

-- spec: gen.trait.logical gen.impl.coherence
theorem refused (xs ys : List I) :
    check p xs ys = .error () ↔ ¬ Matches p xs ys := by
  constructor
  · intro no ok
    have yes := (checked p xs ys _).mpr ⟨ok,rfl⟩
    rw [no] at yes; contradiction
  · intro no
    cases h : check p xs ys with
    | ok out => exact False.elim (no ((checked ..).mp h).1)
    | error u => cases u; rfl

-- spec: gen.trait.logical
theorem position (xs ys : List I) (h : Matches p xs ys) (i : Nat) :
    (xs[i]? = none ∧ ys[i]? = none) ∨
    ∃ a b, xs[i]? = some a ∧ ys[i]? = some b ∧ p.valid (a,b) () := by
  induction h generalizing i with
  | nil => exact .inl ⟨by simp,by simp⟩
  | cons one _ ih =>
    cases i with
    | zero => exact .inr ⟨_,_,rfl,rfl,one⟩
    | succ j => exact ih j

-- spec: gen.trait.logical gen.impl.coherence
theorem meaning (val : I → V) (sound : ∀ x y, p.valid (x,y) () → val x = val y)
    (xs ys : List I) (h : Matches p xs ys) : xs.map val = ys.map val := by
  induction h with
  | nil => rfl
  | cons one _ ih => simp only [List.map_cons,sound _ _ one,ih]

-- spec: gen.trait.logical
theorem same (refl : ∀ x, p.valid (x,x) ()) (xs : List I) :
    check p xs xs = .ok xs := by
  apply (checked ..).mpr
  refine ⟨?_,rfl⟩
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (refl x) ih

end Reference.Validity.IndexProof

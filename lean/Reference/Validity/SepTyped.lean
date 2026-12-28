import Reference.Validity.SepPath

/-! Projection kinds come from the declaration. Arrays and
slices share the same projection shape, with a range staying a
sequence. Ordinary lookup and bounds checking supply legality of
field names and operand terms. -/
namespace Reference.Validity.SepTyped
open SepPath

-- spec: core.check.apart
inductive Shape where
  | atom
  | record (children : Nat → Shape)
  | sequence (item : Shape)

-- spec: core.check.apart
inductive PathOf : Shape → Path → Prop where
  | root : PathOf t []
  | field : PathOf (fields i) xs → PathOf (.record fields) (.field i :: xs)
  | elem : PathOf t xs → PathOf (.sequence t) (.elem i :: xs)
  | range : PathOf (.sequence t) xs → PathOf (.sequence t) (.range lo hi :: xs)

-- spec: core.check.apart
theorem valid (l : PathOf t xs) (r : PathOf t ys) : ∃ q, First xs ys q := by
  induction l generalizing ys with
  | root => exact ⟨_,.left⟩
  | @field fields xs i _ ih =>
    cases r with
    | root => exact ⟨_,.right⟩
    | @field _ _ j h =>
      by_cases p : i = j
      · cases p; obtain ⟨_,g⟩ := ih h; exact ⟨_,.same g⟩
      · exact ⟨_,.split (.fields p)⟩
  | @elem _ _ i _ ih =>
    cases r with
    | root => exact ⟨_,.right⟩
    | range => exact ⟨_,.split .before⟩
    | @elem _ _ j h =>
      by_cases p : i = j
      · cases p; obtain ⟨_,g⟩ := ih h; exact ⟨_,.same g⟩
      · exact ⟨_,.split (.elements p)⟩
  | @range _ _ a b _ ih =>
    cases r with
    | root => exact ⟨_,.right⟩
    | elem => exact ⟨_,.split .after⟩
    | @range _ _ c d h =>
      by_cases p : (a,b) = (c,d)
      · cases p; obtain ⟨_,g⟩ := ih h; exact ⟨_,.same g⟩
      · exact ⟨_,.split (.ranges p)⟩

-- spec: core.check.apart
theorem total (ctx : Nat → Shape) (x y : Place)
    (l : PathOf (ctx x.root) x.path) (r : PathOf (ctx y.root) y.path) :
    ∃ q, (stage x).check y = .ok q := by
  by_cases eq : x.root = y.root
  · rw [eq] at l
    obtain ⟨_,g⟩ := valid l r
    exact ⟨_,(Stage.accepts ..).mpr (.inr ⟨eq,g⟩)⟩
  · exact ⟨.apart,(Stage.accepts ..).mpr (.inl ⟨eq,rfl⟩)⟩

-- spec: core.check.apart
def Contains (xs ys : Path) := ∃ rest, ys = xs ++ rest

-- spec: core.check.apart
theorem blocked (xs ys : Path) :
    classify xs ys = some .blocked ↔ Contains xs ys ∨ Contains ys xs := by
  constructor
  · intro h
    have f := (classified ..).mp h
    induction xs generalizing ys with
    | nil => exact .inl ⟨_,rfl⟩
    | cons x xs ih =>
      cases ys with
      | nil => exact .inr ⟨_,rfl⟩
      | cons y ys =>
        cases f with
        | split h => cases h
        | same g =>
          rcases ih _ ((classified ..).mpr g) g with ⟨r,rfl⟩|⟨r,rfl⟩
          · exact .inl ⟨r,rfl⟩
          · exact .inr ⟨r,rfl⟩
  · rintro (⟨r,rfl⟩|⟨r,rfl⟩)
    · exact (parent xs r).1
    · exact (parent ys r).2

-- spec: core.check.apart values.exclusive.fields
theorem siblings (pre xs ys : Path) (ne : i ≠ j) :
    classify (pre ++ .field i :: xs) (pre ++ .field j :: ys) = some .apart := by
  rw [common]; exact (classified ..).mpr (.split (.fields ne))

-- spec: core.check.apart values.exclusive.elements
theorem elements (pre xs ys : Path) (ne : i ≠ j) :
    classify (pre ++ .elem i :: xs) (pre ++ .elem j :: ys) =
      some (.proof (.different i j)) := by
  rw [common]; exact (classified ..).mpr (.split (.elements ne))

end Reference.Validity.SepTyped

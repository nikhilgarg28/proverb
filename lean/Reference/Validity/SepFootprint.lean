import Reference.Validity.SepTyped

/-! A concrete cell is addressed from its root by fields and
element positions. Descending into a range translates a relative
element position back to the parent sequence. Empty ranges touch no
cells. The rule can still forbid a pair of identical paths. -/
namespace Reference.Validity.SepFootprint
open SepPath

-- spec: core.check.apart
abbrev Valuation := Nat → Nat

-- spec: core.check.apart values.exclusive.elements
def Holds (v : Valuation) : Goal → Prop
  | .different i j => v i ≠ v j
  | .outside i a b => v i < v a ∨ v b ≤ v i
  | .disjoint a b c d => v b ≤ v c ∨ v d ≤ v a

-- spec: core.check.apart
def Allows (v : Valuation) : Result → Prop
  | .apart => True
  | .blocked => False
  | .proof g => Holds v g

-- spec: core.check.apart
inductive Cell where
  | field (key : Nat)
  | index (position : Nat)

variable (v : Valuation)

-- spec: core.check.apart
inductive Touch : Path → List Cell → Prop where
  | whole : Touch [] cs
  | field : Touch xs cs → Touch (.field i :: xs) (.field i :: cs)
  | elem : Touch xs cs → Touch (.elem i :: xs) (.index (v i) :: cs)
  | range : Touch xs (.index j :: cs) → v a + j < v b →
      Touch (.range a b :: xs) (.index (v a + j) :: cs)

-- spec: core.check.apart
theorem within :
    Touch v (.range a b :: xs) cs ↔
      ∃ j tail, cs = .index (v a + j) :: tail ∧ Touch v xs (.index j :: tail) ∧ v a + j < v b := by
  constructor
  · intro h; cases h with | range t p => exact ⟨_,_,rfl,t,p⟩
  · rintro ⟨_,_,rfl,h,k⟩; exact .range h k

-- spec: core.check.apart
theorem descend (l : Touch v (x :: xs) cs) (r : Touch v (x :: ys) cs) :
    ∃ tail, Touch v xs tail ∧ Touch v ys tail := by
  cases x with
  | field => cases l; cases r; exact ⟨_,by assumption,by assumption⟩
  | elem => cases l; cases r; exact ⟨_,by assumption,by assumption⟩
  | range =>
    obtain ⟨i,tail,rfl,left,_⟩ := (within v).mp l
    obtain ⟨j,_,eq,right,_⟩ := (within v).mp r
    simp only [List.cons.injEq,Cell.index.injEq,Nat.add_left_cancel_iff] at eq
    obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,left,right⟩

-- spec: core.check.apart
theorem diverging (d : Diverges a b q) (p : Allows v q)
    (l : Touch v (a :: xs) cs) (r : Touch v (b :: ys) cs) : False := by
  cases d with
  | fields ne => cases l; cases r; contradiction
  | elements ne =>
    cases l
    generalize h : v _ = k at r
    cases r
    simp only [Allows,Holds] at p
    contradiction
  | before =>
    cases l
    obtain ⟨_,_,eq,_,lt⟩ := (within v).mp r
    simp only [List.cons.injEq,Cell.index.injEq] at eq
    simp only [Allows,Holds] at p
    omega
  | after =>
    cases r
    obtain ⟨_,_,eq,_,lt⟩ := (within v).mp l
    simp only [List.cons.injEq,Cell.index.injEq] at eq
    simp only [Allows,Holds] at p
    omega
  | ranges =>
    obtain ⟨_,_,rfl,_,lt⟩ := (within v).mp l
    obtain ⟨_,_,eq,_,rt⟩ := (within v).mp r
    simp only [List.cons.injEq,Cell.index.injEq] at eq
    simp only [Allows,Holds] at p
    omega

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem disjoint (d : First xs ys q) (p : Allows v q)
    (l : Touch v xs cs) (r : Touch v ys cs) : False := by
  induction d generalizing cs with
  | left | right => exact p
  | same _ ih =>
    obtain ⟨_,a,b⟩ := descend v l r
    exact ih p a b
  | split h => exact diverging v h p l r

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def Share (x y : Place) :=
  x.root = y.root ∧ ∃ cs, Touch v x.path cs ∧ Touch v y.path cs

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem safe (d : Verdict x y q) (p : Allows v q) : ¬ Share v x y := by
  rintro ⟨same,_,l,r⟩
  rcases d with ⟨ne,_⟩|⟨_,h⟩
  · exact ne same
  · exact disjoint v h p l r

end Reference.Validity.SepFootprint

import Reference.Validity.TupleBoundary

/-! Paired derivations of capture-avoiding changes of spelling. A
free occurrence may change its name precisely when both lookups
still designate the same slot or external declaration. Matching a
syntax tree requires equality of all rigid constructors. -/
namespace Reference.Validity.TupleAlpha
open VersionRead (Tree)
open SignatureRefs SignatureRows

-- spec: types.tuple.dependent
inductive Same (s t : Scope) : Tree Nat → Tree Nat → Prop where
  | rigid : Same s t (.rigid n) (.rigid n)
  | use : s n = some r → t m = some r → Same s t (.ref n) (.ref m)
  | app : Same s t a b → Same s t x y → Same s t (.app a x) (.app b y)

-- spec: types.tuple.dependent
theorem reads (s t : Scope) (x y : Tree Nat) :
    Same s t x y ↔ ∃ z, Resolves s x z ∧ Resolves t y z := by
  constructor
  · intro h
    induction h with
    | rigid => exact ⟨_,.rigid,.rigid⟩
    | use a b => exact ⟨_,.ref a,.ref b⟩
    | app _ _ l r =>
      obtain ⟨_,a,b⟩ := l
      obtain ⟨_,c,d⟩ := r
      exact ⟨_,.app a c,.app b d⟩
  · rintro ⟨_,a,b⟩
    induction a generalizing y with
    | rigid => cases b; exact .rigid
    | ref a => cases b with | ref b => exact .use a b
    | app _ _ l r => cases b with | app f g => exact .app (l _ f) (r _ g)

-- spec: types.tuple.dependent
inductive Renames : Scope → Scope → Nat → List Row → List Row → Prop where
  | nil : Renames s t i [] []
  | cons {x y : Row} : x.part.mode = y.part.mode → x.part.kind = y.part.kind →
      Same s t x.part.type y.part.type →
      Renames (extend s x.name i) (extend t y.name i) (i+1) xs ys →
      Renames s t i (x :: xs) (y :: ys)

-- spec: types.tuple.dependent types.tuple
theorem canonical (s t : Scope) (i : Nat) (xs ys : List Row) :
    Renames s t i xs ys ↔ ∃ zs, Binds s i xs zs ∧ Binds t i ys zs := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨_,.done,.done⟩
    | @cons s t i xs ys x y m k h _ ih =>
      obtain ⟨z,a,b⟩ := (reads ..).mp h
      obtain ⟨zs,p,q⟩ := ih
      have eq : fill x z = fill y z := by simp only [fill,m,k]
      refine ⟨_,.next a p,?_⟩
      rw [eq]; exact .next b q
  · rintro ⟨_,a,b⟩
    induction a generalizing t ys with
    | done => cases b; exact .nil
    | @next s z i xs zs x p _ ih =>
      cases ys with
      | nil => cases b
      | cons y ys =>
        have h : ∃ w, fill y w = fill x z ∧ Resolves t y.part.type w ∧
            Binds (extend t y.name i) (i+1) ys zs := by
          generalize e : fill x z = slot at b ⊢
          cases b with | next g f => exact ⟨_,rfl,g,f⟩
        obtain ⟨w,e,f,g⟩ := h
        have id := congrArg Part.type e
        change w = z at id
        cases id
        exact .cons (congrArg (@Part.mode Root) e.symm) (congrArg (@Part.kind Root) e.symm)
          ((reads ..).mpr ⟨_,p,f⟩) (ih _ _ g)

-- spec: types.tuple.dependent types.tuple
theorem identical (h : Renames s t i xs ys) :
    bindRows s i xs = bindRows t i ys := by
  obtain ⟨zs,a,b⟩ := (canonical ..).mp h
  exact ((bound ..).mpr a).trans ((bound ..).mpr b).symm

-- spec: types.tuple.dependent
theorem capture (left : s a = some u) (right : t b = some v) (diff : u ≠ v) :
    ¬Same s t (.ref a) (.ref b) := by
  intro h
  cases h with
  | use p q => exact diff (Option.some.inj ((left.symm.trans p).trans (q.symm.trans right)))

end Reference.Validity.TupleAlpha

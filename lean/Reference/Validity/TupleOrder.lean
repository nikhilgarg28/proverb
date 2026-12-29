import Reference.Validity.OrderMember

/-! The order of a prefix and its last component uses only the two
TotalOrder entries. Case analysis uses the supplied members, including
when the first equivalence identifies distinct representatives. -/
namespace Reference.Validity.TupleOrder
open Reference.Validity.ModelOrder

variable {A B : Type} {r p : A → A → Prop} {s q : B → B → Prop}
    (left : Total r p) (right : Total s q)

-- spec: gen.std.logical gen.std.tuple-impl
def lex (p : A → A → Prop) (q : B → B → Prop) (a b : A × B) : Prop :=
  p a.1 b.1 ∧ (p b.1 a.1 → q a.2 b.2)

include left right

-- spec: gen.std.logical gen.std.tuple-impl
theorem compare_cases : Cases (lex p q) := by
  intro a b
  cases left.le_decidable a.1 b.1 with
  | inr no => exact .inr (fun h => no h.1)
  | inl ab =>
    cases left.le_decidable b.1 a.1 with
    | inr strict => exact .inl ⟨ab,fun h => (strict h).elim⟩
    | inl ba =>
      cases right.le_decidable a.2 b.2 with
      | inl yes => exact .inl ⟨ab,fun _ => yes⟩
      | inr no => exact .inr (fun h => no (h.2 ba))

-- spec: gen.std.logical gen.std.tuple-impl
theorem comparable (a b : A × B) : lex p q a b ∨ lex p q b a := by
  cases left.le_decidable a.1 b.1 with
  | inr no => exact .inr ⟨(left.total ..).resolve_left no,fun h => (no h).elim⟩
  | inl ab =>
    cases left.le_decidable b.1 a.1 with
    | inr no => exact .inl ⟨ab,fun h => (no h).elim⟩
    | inl ba =>
      cases right.total a.2 b.2 with
      | inl yes => exact .inl ⟨ab,fun _ => yes⟩
      | inr yes => exact .inr ⟨ba,fun _ => yes⟩

-- spec: gen.std.logical gen.std.tuple-impl
theorem pair : Total (fun a b : A × B => r a.1 b.1 ∧ s a.2 b.2) (lex p q) where
  symm _ _ h := ⟨left.symm _ _ h.1,right.symm _ _ h.2⟩
  trans _ _ _ h k := ⟨left.trans _ _ _ h.1 k.1,right.trans _ _ _ h.2 k.2⟩
  refl _ := ⟨left.refl _,right.refl _⟩
  reflexive _ := ⟨left.reflexive _,fun _ => right.reflexive _⟩
  transitive a b c ab bc := ⟨left.transitive _ _ _ ab.1 bc.1,fun ca =>
    right.transitive _ _ _ (ab.2 (left.transitive _ _ _ bc.1 ca))
      (bc.2 (left.transitive _ _ _ ca ab.1))⟩
  total := comparable left right
  tie a b := by
    constructor
    · rintro ⟨ab,ba⟩
      exact ⟨(left.tie ..).mp ⟨ab.1,ba.1⟩,(right.tie ..).mp ⟨ab.2 ba.1,ba.2 ab.1⟩⟩
    · rintro ⟨x,y⟩
      obtain ⟨ab,ba⟩ := (left.tie ..).mpr x
      obtain ⟨cd,dc⟩ := (right.tie ..).mpr y
      exact ⟨⟨ab,fun _ => cd⟩,⟨ba,fun _ => dc⟩⟩
  le_decidable := compare_cases left right

omit left right

-- spec: gen.std.logical gen.std.tuple-impl
theorem pull (f : A → B) (law : Total s q) (equiv : ∀ a b, r a b ↔ s (f a) (f b)) :
    Total r (fun a b => q (f a) (f b)) where
  symm _ _ h := (equiv ..).mpr (law.symm _ _ ((equiv ..).mp h))
  trans _ _ _ h k := (equiv ..).mpr (law.trans _ _ _ ((equiv ..).mp h) ((equiv ..).mp k))
  refl _ := (equiv ..).mpr (law.refl _)
  reflexive _ := law.reflexive _
  transitive _ _ _ := law.transitive _ _ _
  total _ _ := law.total _ _
  tie _ _ := (law.tie ..).trans (equiv ..).symm
  le_decidable _ _ := law.le_decidable _ _

-- spec: gen.std.tuple-impl
abbrev Tuple {n : Nat} (F : Fin n → Type) := (i : Fin n) → F i

-- spec: gen.std.tuple-impl
def splitLast {n : Nat} {F : Fin (n+1) → Type} (x : Tuple F) :
    Tuple (fun i : Fin n => F i.castSucc) × F (Fin.last n) :=
  ⟨fun i => x i.castSucc,x (Fin.last n)⟩

-- spec: gen.std.logical gen.std.tuple-impl
def order : {n : Nat} → {F : Fin n → Type} →
    (∀ i, F i → F i → Prop) → Tuple F → Tuple F → Prop
  | 0, _, _, _, _ => True
  | n+1, _, le, a, b =>
    lex (order (fun i : Fin n => le i.castSucc)) (le (Fin.last n)) (splitLast a) (splitLast b)

-- spec: gen.std.logical gen.std.tuple-impl
theorem all {n : Nat} {F : Fin n → Type} (rel le : ∀ i, F i → F i → Prop)
    (entries : ∀ i, Total (rel i) (le i)) :
    Total (fun a b : Tuple F => ∀ i, rel i (a i) (b i)) (order le) := by
  induction n with
  | zero =>
    exact ⟨⟨⟨⟨fun _ _ _ i => Fin.elim0 i,fun _ _ _ _ _ i => Fin.elim0 i⟩,
      fun _ i => Fin.elim0 i⟩,fun _ => True.intro,fun _ _ _ _ _ => True.intro,
      fun _ _ => .inl True.intro,fun _ _ => ⟨fun _ i => Fin.elim0 i,
        fun _ => ⟨True.intro,True.intro⟩⟩⟩,fun _ _ => .inl True.intro⟩
  | succ n ih =>
    have pre := ih (F := fun i => F i.castSucc) (fun i => rel i.castSucc)
      (fun i => le i.castSucc) (fun i => entries i.castSucc)
    have joint := pair pre (entries (Fin.last n))
    apply pull (splitLast (F := F)) joint
    intro x y
    constructor
    · exact fun h => ⟨fun i => h i.castSucc,h (Fin.last n)⟩
    · intro h i
      exact Fin.lastCases h.2 h.1 i

variable {n : Nat} {F : Fin n → Type} (rel le : ∀ i, F i → F i → Prop)

-- spec: gen.std.logical gen.std.tuple-impl
abbrev Inputs := (i : Fin n) → Option (PLift (Total (rel i) (le i)))

-- spec: gen.std.logical gen.std.tuple-impl
abbrev Installed := PLift (Total (fun a b : Tuple F => ∀ i, rel i (a i) (b i)) (order le))

/-- The proof generalizes beyond twelve components. Nominal library
lookup still needs an actual tuple implementation. -/
-- spec: gen.std.logical gen.std.tuple-impl
def select (entries : Inputs rel le) : Except Unit (Installed rel le) :=
  if h : n ≤ 12 ∧ ∀ i, (entries i).isSome = true then
    .ok ⟨all rel le (fun i => ((entries i).get (h.2 i)).down)⟩
  else .error ()

-- spec: gen.std.logical gen.std.tuple-impl
theorem selected (entries : Inputs rel le) (out : Installed rel le) :
    select rel le entries = .ok out ↔ n ≤ 12 ∧ ∀ i, entries i ≠ none := by
  simp only [select, Option.isSome_iff_ne_none]
  split
  · rename_i yes; exact iff_of_true (by cases out; rfl) yes
  · simp_all

-- spec: gen.std.logical gen.std.tuple-impl
theorem missing (entries : Inputs rel le) :
    select rel le entries = .error () ↔ 12 < n ∨ ∃ i, entries i = none := by
  simp only [select, Option.isSome_iff_ne_none]
  split
  · simp_all
  · rename_i no
    apply iff_of_true rfl
    by_cases within : n ≤ 12
    · exact .inr (by simpa [within] using no)
    · exact .inl (Nat.lt_of_not_le within)

-- spec: gen.std.logical gen.std.tuple-impl
def stage : Stage (Inputs rel le) (Installed rel le) Unit :=
  Stage.ofDecision (select rel le) (fun es _ => n ≤ 12 ∧ ∀ i, es i ≠ none) (selected rel le)

end Reference.Validity.TupleOrder

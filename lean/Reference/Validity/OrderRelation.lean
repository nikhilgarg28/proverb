import Reference.Validity.TupleOrder

/-! Chapter 60 revises the logical hierarchy. A partial order need
not relate every element to itself. Both its directions together are
exactly the given partial equivalence. A comparison may finish with
neither direction, represented by none. -/
namespace Reference.Validity.OrderRelation
open Reference.Validity.Equivalence ModelOrder Structural TupleOrder

variable {A B R S M : Type} {r p : A → A → Prop} {s q : B → B → Prop}

-- spec: gen.std.logical gen.std.ordering
structure Weak (r p : A → A → Prop) : Prop extends PartialLaws r where
  transitive : ∀ a b c, p a b → p b c → p a c
  tie : ∀ a b, p a b ∧ p b a ↔ r a b

-- spec: gen.std.logical
theorem inherited (t : Total r p) : Weak r p :=
  ⟨t.toPartialLaws,t.transitive,t.tie⟩

-- spec: gen.std.logical
theorem extend (h : Weak r p) (all : ∀ x y, p x y ∨ p y x) (cases : Cases p) : Total r p :=
  let refl := fun x => (all x x).elim id id
  ⟨⟨⟨h.toPartialLaws,fun x => (h.tie x x).mp ⟨refl x,refl x⟩⟩,refl,
    h.transitive,all,h.tie⟩,cases⟩

-- spec: gen.std.logical gen.std.ordering
theorem lex_weak (l : Weak r p) (k : Weak s q) :
    Weak (fun a b : A × B => r a.1 b.1 ∧ s a.2 b.2) (lex p q) where
  symm _ _ h := ⟨l.symm _ _ h.1,k.symm _ _ h.2⟩
  trans _ _ _ h g := ⟨l.trans _ _ _ h.1 g.1,k.trans _ _ _ h.2 g.2⟩
  transitive _ _ _ ab bc := ⟨l.transitive _ _ _ ab.1 bc.1,fun ca =>
    k.transitive _ _ _ (ab.2 (l.transitive _ _ _ bc.1 ca))
      (bc.2 (l.transitive _ _ _ ca ab.1))⟩
  tie a b := by
    constructor
    · rintro ⟨ab,ba⟩
      exact ⟨(l.tie ..).mp ⟨ab.1,ba.1⟩,(k.tie ..).mp ⟨ab.2 ba.1,ba.2 ab.1⟩⟩
    · rintro ⟨x,y⟩
      obtain ⟨ab,ba⟩ := (l.tie ..).mpr x
      obtain ⟨cd,dc⟩ := (k.tie ..).mpr y
      exact ⟨⟨ab,fun _ => cd⟩,⟨ba,fun _ => dc⟩⟩

-- spec: gen.std.logical gen.std.ordering
theorem pull_weak (f : A → B) (law : Weak s q) (equiv : ∀ a b, r a b ↔ s (f a) (f b)) :
    Weak r (fun a b => q (f a) (f b)) where
  symm _ _ h := (equiv ..).mpr (law.symm _ _ ((equiv ..).mp h))
  trans _ _ _ h k := (equiv ..).mpr (law.trans _ _ _ ((equiv ..).mp h) ((equiv ..).mp k))
  transitive _ _ _ := law.transitive _ _ _
  tie _ _ := (law.tie ..).trans (equiv ..).symm

-- spec: gen.std.logical gen.std.ordering gen.std.tuple-impl
theorem product_weak {n : Nat} {F : Fin n → Type} (rel le : ∀ i, F i → F i → Prop)
    (entries : ∀ i, Weak (rel i) (le i)) :
    Weak (fun a b : Tuple F => ∀ i, rel i (a i) (b i)) (order le) := by
  induction n with
  | zero =>
    exact ⟨⟨fun _ _ _ i => Fin.elim0 i,fun _ _ _ _ _ i => Fin.elim0 i⟩,
      fun _ _ _ _ _ => True.intro,fun _ _ => ⟨fun _ i => Fin.elim0 i,
        fun _ => ⟨True.intro,True.intro⟩⟩⟩
  | succ n ih =>
    have pre := ih (F := fun i => F i.castSucc) (fun i => rel i.castSucc)
      (fun i => le i.castSucc) (fun i => entries i.castSucc)
    apply pull_weak (splitLast (F := F)) (lex_weak pre (entries (Fin.last n)))
    intro x y
    exact ⟨fun h => ⟨fun i => h i.castSucc,h (Fin.last n)⟩,fun h i => Fin.lastCases h.2 h.1 i⟩

-- spec: gen.std.logical gen.std.ordering gen.std
def DescribesResult (p : A → A → Prop) (x y : A) : Option Ordering → Prop
  | none => ¬ p x y ∧ ¬ p y x
  | some d => Describes p x y d

-- spec: gen.std.ordering
theorem reindex {x y : A} {a b : B} {d : Option Ordering}
    (h : DescribesResult p x y d) (ab : p x y ↔ q a b) (ba : p y x ↔ q b a) :
    DescribesResult q a b d := by
  cases d with
  | none => exact ⟨fun k => h.1 (ab.mpr k),fun k => h.2 (ba.mpr k)⟩
  | some d =>
    cases d <;> simp only [DescribesResult,Describes,ab,ba] at h ⊢ <;> exact h

-- spec: gen.std.logical gen.std
theorem unique {x y : A} {d e : Option Ordering}
    (one : DescribesResult p x y d) (two : DescribesResult p x y e) : d = e := by
  cases d with
  | none =>
    cases e with
    | none => rfl
    | some e => cases e <;> simp [DescribesResult,Describes] at * <;> grind
  | some d =>
    cases e with
    | none => cases d <;> simp [DescribesResult,Describes] at * <;> grind
    | some e => exact congrArg some (ModelOrder.unique one two)

-- spec: gen.std.logical gen.std logic.eq.equiv
theorem directions (law : Weak r p) {a b : A} {d : Option Ordering}
    (h : DescribesResult p a b d) :
    (d = some .lt ↔ p a b ∧ ¬ r a b) ∧
    (d = some .eq ↔ r a b) ∧
    (d = some .gt ↔ p b a ∧ ¬ r a b) ∧
    (d = none ↔ ¬ p a b ∧ ¬ p b a) := by
  rw [← law.tie]
  cases d with
  | none => simp [DescribesResult] at *; grind
  | some d => cases d <;> simp [DescribesResult,Describes] at * <;> grind

-- spec: gen.std.ordering gen.std
inductive Grade where
  | partialOrd | ord

-- spec: gen.std.ordering gen.std
def Grade.parent : Grade → Equality.Grade
  | .partialOrd => .partialEq
  | .ord => .eq

-- spec: gen.std.ordering gen.std.logical gen.std
def Laws (r p : A → A → Prop) : Grade → Prop
  | .partialOrd => Weak r p
  | .ord => Total r p

-- spec: gen.std.ordering gen.std
structure Method (v : View R S M) (g : Grade) where
  le : M → M → Prop
  cmp : R → R → Option Ordering
  parent : Equality.Needs v g.parent
  laws : Laws v.rel le g
  agrees : ∀ a b, DescribesResult le (v.model (v.snap a)) (v.model (v.snap b)) (cmp a b)

variable {v : View R S M} {g : Grade}

-- spec: gen.std.logical gen.std.ordering
theorem weak (m : Method v g) : Weak v.rel m.le := by
  cases g with
  | partialOrd => exact m.laws
  | ord => exact inherited m.laws

-- spec: gen.std.ordering gen.std gen.std.equality
theorem agrees_eq (m : Method v g) (a b : R) :
    m.cmp a b = some .eq ↔ v.eq a b = true :=
  (directions (weak m) (m.agrees a b)).2.1.trans (Equality.method _ _ m.parent a b).symm

-- spec: gen.std.ordering gen.std
def ofOrd {le : M → M → Prop} {cmp : R → R → Ordering} (h : Ordered v le cmp) :
    Method v .ord :=
  ⟨le,fun a b => some (cmp a b),h.parent,h.model,h.agrees⟩

-- spec: gen.std.ordering gen.std
theorem ordered (m : Method v .ord) :
    Ordered v m.le (fun a b => (m.cmp a b).getD .eq) := by
  have law : Total v.rel m.le := m.laws
  refine ⟨m.parent,law,?_⟩
  intro a b
  have h := m.agrees a b
  cases e : m.cmp a b <;> rw [e] at h
  · exact ((law.total ..).elim (fun p => h.1 p) (fun p => h.2 p)).elim
  · exact h

-- spec: gen.std.ordering gen.std
theorem never_unordered (m : Method v .ord) (a b : R) : m.cmp a b ≠ none := by
  intro bad
  have h := m.agrees a b
  rw [bad] at h
  have law : Total v.rel m.le := m.laws
  exact (law.total ..).elim (fun p => h.1 p) (fun p => h.2 p)

-- spec: gen.std.ordering gen.std gen.std.logical
theorem consistent {i j : Grade} (a : Method v i) (b : Method v j)
    (same : ∀ x y, a.le x y ↔ b.le x y) : a.cmp = b.cmp := by
  funext x y
  exact unique (reindex (a.agrees x y) (same ..) (same ..)) (b.agrees x y)

end Reference.Validity.OrderRelation

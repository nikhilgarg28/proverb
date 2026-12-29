import Reference.Validity.ConstPattern
import Reference.Validity.NoSpecialization

/-! No priority between implementation occurrences. At declaration time
the rule quantifies over every possible ordinary instance, including those
that no call in this program reaches. At use time the old answer cannot be
displaced by inserting or reordering implementations. -/
namespace Reference.Validity.Override
open Proverb.GenericHead HeadInstance ConstPattern

-- spec: gen.impl.no-specialization gen.impl.coherence
def Covers (d : Declaration) (query : List Tree) : Prop :=
  ∃ env, instances env (ordinary d.head) = query

/-- Index by declaration position. Two occurrences of an identical declaration
cannot count as one winner. The list is the family for one trait. -/
-- spec: gen.impl.no-specialization gen.impl.coherence
def Exclusive (ds : List Declaration) : Prop :=
  ∀ query (i j : Nat) (hi : i < ds.length) (hj : j < ds.length),
    Covers ds[i] query → Covers ds[j] query → i = j

-- spec: gen.impl.no-specialization gen.impl.coherence
theorem exclusive_iff (ds : List Declaration) :
    Exclusive ds ↔ ds.Pairwise Separate := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro unique i j hi hj lt
    rintro ⟨a,b,common⟩
    exact Nat.ne_of_lt lt (unique _ i j hi hj ⟨a,rfl⟩ ⟨b,common.symm⟩)
  · rintro apart q i j hi hj ⟨a,left⟩ ⟨b,right⟩
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact (apart i j hi hj lt ⟨a,b,left.trans right.symm⟩).elim
    · exact eq
    · exact (apart j i hj hi gt ⟨b,a,right.trans left.symm⟩).elim

/-- Check each head in isolation. No order or precedence information
is passed to this relation. -/
-- spec: gen.impl.no-specialization gen.impl.coherence gen.impl.const
inductive Heads : List Declaration → List (List Pattern × List Nat) → Prop where
  | nil : Heads [] []
  | cons : Admissible d out → Heads ds rows → Heads (d :: ds) (out :: rows)

/-- The declaration-stage decision is exact for absence of overrides
at all possible queries, together with individual head admission. -/
-- spec: gen.impl.no-specialization gen.impl.coherence gen.impl.const
theorem registration (ds : List Declaration) (rows : List (List Pattern × List Nat)) :
    register ds = .ok rows ↔ Heads ds rows ∧ Exclusive ds := by
  rw [register_iff, exclusive_iff]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil, .nil⟩
    | cons valid apart _ ih => exact ⟨.cons valid ih.1, .cons apart ih.2⟩
  · rintro ⟨valid, apart⟩
    induction valid with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp apart
      exact .cons h first (ih rest)

-- spec: gen.impl.no-specialization gen.impl.coherence gen.impl.const
def stage : Stage (List Declaration) (List (List Pattern × List Nat)) Unit :=
  Stage.ofDecision register (fun ds rows => Heads ds rows ∧ Exclusive ds) registration

/-- A concrete head and a more general one cannot coexist by placing the
concrete one first or last. The witness needs no call to the method. -/
-- spec: gen.impl.no-specialization gen.impl.coherence
theorem wrap (f : SFile) (owner : Nat) (before between after : List Declaration)
    (first second : Slots) (order :
      (first = .node "Wrap" (.param 0 .nil) .nil ∧ second = .node "Wrap" (.node "u32" .nil .nil) .nil) ∨
      (second = .node "Wrap" (.param 0 .nil) .nil ∧ first = .node "Wrap" (.node "u32" .nil .nil) .nil)) :
    let x : Declaration := ⟨f,owner,first,first⟩
    let y : Declaration := ⟨f,owner,second,second⟩
    register (before ++ x :: (between ++ y :: after)) = .error () := by
  intro x y
  have overlap : Common (ordinary x.head) (ordinary y.head) := by
    refine ⟨fun _ => .node "u32" [], fun _ => .node "u32" [], ?_⟩
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  cases check : register (before ++ x :: (between ++ y :: after)) with
  | error => rfl
  | ok rows =>
    have apart := (exclusive_iff _).mp ((registration ..).mp check).2
    have tail := (List.pairwise_append.mp apart).2.1
    exact ((List.pairwise_cons.mp tail).1 y (by simp) overlap).elim

/-- Distinct nominal constructors admit separate implementations. The
two-types example takes the constructors Sq and Rect. -/
-- spec: gen.impl.no-specialization gen.impl.coherence
theorem two_types (f : SFile) (owner : Nat) (x y : String) (different : x ≠ y) :
    let d (name : String) : Declaration := ⟨f, owner, .node name .nil .nil, .node name .nil .nil⟩
    register [d x, d y] = .ok [([.node x []], []), ([.node y []], [])] := by
  intro d
  have apart : Separate (d x) (d y) := by
    rintro ⟨_,_,eq⟩
    simp [d,ordinary,instances,instanceOf,different] at eq
  have good (z : String) : Admissible (d z) ([.node z []], []) := by
    rw [← prepare_iff]
    rfl
  exact (register_iff ..).mpr (.cons (good x) (by simpa using apart)
    (.cons (good y) (by simp) .nil))

open Proverb Proverb.Generics

/-- The original answer, including all substitutions, survives exactly
when every inserted declaration misses. This covers arbitrary insertions,
reordering and duplicate occurrences, including an identical new match. -/
-- spec: gen.impl.no-specialization
theorem extend (p q : Program) (a : TraitApplication) (s t : Selection)
    (added : List ImplDecl) (extension : q.impls.Perm (p.impls ++ added))
    (original : select p a = .ok s) :
    select q a = .ok t ↔ s = t ∧ ∀ d ∈ added, matchApplication d a = none := by
  have perm := extension.filterMap (NoSpecialization.candidate a)
  rw [List.filterMap_append, (NoSpecialization.singleton p a s).mp original] at perm
  rw [NoSpecialization.singleton]
  have miss : added.filterMap (NoSpecialization.candidate a) = [] ↔ ∀ d ∈ added, matchApplication d a = none := by
    simp [List.filterMap_eq_nil_iff, NoSpecialization.candidate]
  rw [← miss]
  constructor
  · intro h
    rw [h] at perm
    simpa using perm.symm.eq_singleton
  · rintro ⟨rfl, none⟩
    rw [none] at perm
    exact perm.eq_singleton

end Reference.Validity.Override

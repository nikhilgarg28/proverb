import Reference.Validity.MergedPlace

/-! Store queries are observations at terminal slots of a well-formed
layout. An update receives the new observations at absolute paths under
its target. A fresh symbol is indexed by the observation, never by a
visit number. Each transition adds a new layer to the symbol type, so
facts about earlier snapshots survive without describing a fresh one. -/
namespace Reference.Validity.MergedEffect
open MergedPlace

-- spec: core.check.merged
inductive Snapshot (V : Type) where
  | known (value : V)
  | fresh (atPath : Path)

-- spec: core.check.merged
inductive Write (V : Type) where
  | assign (values : Store V)
  | replace (values : Store V)
  | endAccess

-- spec: core.check.merged core.check.assign core.check.call.part
def install (q : Path) : Write V → Snapshot V
  | .assign t | .replace t => .known (t q)
  | .endAccess => .fresh q

-- spec: core.check.merged core.check.assign core.check.call.part
def change (σ : Store V) (p : Path) (w : Write V) : Store (Snapshot V) :=
  fun q => if p <+: q then install q w else
    if separate p q then .known (σ q) else .fresh q

-- spec: core.check.merged
def Effect (σ : Store V) (p : Path) (w : Write V) (out : Store (Snapshot V)) : Prop :=
  ∀ q, ((p <+: q) → out q = install q w) ∧
    (DisjointPaths p q → out q = .known (σ q)) ∧
    (¬ (p <+: q) → ¬ DisjointPaths p q → out q = .fresh q)

-- spec: core.check.merged core.check.apart
theorem within {p q : Path} (h : p <+: q) : ¬ DisjointPaths p q := by
  obtain ⟨xs,rfl⟩ := h
  exact overlaps _ _

-- spec: core.check.merged
theorem exact_effect (σ : Store V) (p : Path) (w : Write V) (out : Store (Snapshot V)) :
    change σ p w = out ↔ Effect σ p w out := by
  constructor
  · rintro rfl q
    refine ⟨fun h => ite_eq_left h,fun h => ?_,fun n d => ?_⟩
    · simp only [change,ite_eq_right (fun e => within e h), (separated ..).mpr h, ↓reduceIte]
    · rw [change,ite_eq_right n,ite_eq_right (mt (separated ..).mp d)]
  · intro h
    funext q
    rw [change]
    split
    · exact ((h q).1 (by assumption)).symm
    · rename_i n
      split
      · exact ((h q).2.1 ((separated ..).mp (by assumption))).symm
      · exact ((h q).2.2 n (mt (separated ..).mpr (by assumption))).symm

-- spec: core.check.merged
def stage (σ : Store V) (p : Path) : Stage (Write V) (Store (Snapshot V)) Unit :=
  Stage.ofDecision (fun w => Except.ok (ε := Unit) (change σ p w))
    (Effect σ p) (by intro w o; rw [Except.ok.injEq,exact_effect])

-- spec: core.check.merged perm.merged
def other : Side → Side
  | .left => .right
  | .right => .left

-- spec: core.check.merged
theorem different (p xs ys : Path) (s : Side) :
    ¬ (child p s ++ xs <+: child p (other s) ++ ys) := by
  rintro ⟨zs,h⟩
  simp only [child,List.append_assoc,List.cons_append,List.nil_append,
    List.append_cancel_left_eq,List.cons.injEq] at h
  cases s <;> cases h.1

-- spec: core.check.merged perm.merged core.check.assign core.check.call.part
theorem forgotten (σ : Store V) (p xs : Path) (s : Side) (w : Write V) :
    view (change σ (child p s ++ xs) w) (child p (other s)) =
      fun ys => Snapshot.fresh (child p (other s) ++ ys) := by
  funext ys
  apply ((exact_effect _ _ _ _).mp rfl _).2.2 (different p xs ys s)
  rw [← separated,child,child,List.append_assoc,List.append_assoc,common]
  cases s <;> exact fun h => Bool.noConfusion h

-- spec: core.check.merged
def realize (f : Store V) : Snapshot V → V
  | .known v => v
  | .fresh q => f q

-- spec: core.check.merged perm.merged
theorem unconstrained (σ : Store V) (p xs : Path) (s : Side) (w : Write V)
    (arbitrary : Store V) :
    realize arbitrary ∘ view (change σ (child p s ++ xs) w) (child p (other s)) =
      view arbitrary (child p (other s)) := by
  rw [forgotten]; rfl

-- spec: core.check.merged core.check.call.part
theorem ended (σ : Store V) (p q : Path) :
    change σ p .endAccess q =
      if separate p q then Snapshot.known (σ q) else .fresh q := by
  rw [change]
  split
  · rename_i h
    rw [ite_eq_right (mt (separated ..).mp (within h))]
    rfl
  · rfl

-- spec: core.check.merged elab.join elab.loop.writes
def listed (writes : List Path) := writes.map count

-- spec: core.check.merged elab.join elab.loop.writes
theorem listed_iff (writes : List Path) (p : Path) :
    p ∈ listed writes ↔ ∃ q ∈ writes, count q = p := List.mem_map

-- spec: core.check.merged core.check.join core.check.loop
def refresh (σ : Store V) (ps : List Path) : Store (Snapshot V) :=
  fun q => if ps.all (fun p => separate p q) then .known (σ q) else .fresh q

-- spec: core.check.merged core.check.join core.check.loop
def Refreshed (σ : Store V) (ps : List Path) (out : Store (Snapshot V)) :=
  ∀ q, ((∀ p ∈ ps, DisjointPaths p q) → out q = .known (σ q)) ∧
    (¬ (∀ p ∈ ps, DisjointPaths p q) → out q = .fresh q)

-- spec: core.check.merged core.check.join core.check.loop
theorem refreshed (σ : Store V) (ps : List Path) (out : Store (Snapshot V)) :
    refresh σ ps = out ↔ Refreshed σ ps out := by
  simp only [Refreshed,← separated,← List.all_eq_true]
  constructor
  · rintro rfl q
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · intro h
    funext q
    rw [refresh]; split
    · exact ((h q).1 (by assumption)).symm
    · exact ((h q).2 (by assumption)).symm

-- spec: core.check.merged core.check.join core.check.loop elab.join elab.loop.writes
def boundary (σ : Store V) : Stage (List Path) (Store (Snapshot V)) Unit :=
  Stage.ofDecision (fun ps => Except.ok (ε := Unit) (refresh σ (listed ps)))
    (fun ps => Refreshed σ (listed ps)) (by intro ps o; rw [Except.ok.injEq,refreshed])

-- spec: core.check.merged
theorem independent (σ : Store V) {ps ts : List Path} (h : ∀ p, p ∈ ps ↔ p ∈ ts) :
    refresh σ ps = refresh σ ts := by
  rw [refreshed]
  simp only [Refreshed,h]
  exact (refreshed ..).mp rfl

-- spec: core.check.merged
theorem covers (p xs : Path) : count (p ++ xs) <+: p ++ xs := by
  generalize p ++ xs = t
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons e t ih =>
    cases e with
    | side => exact ⟨_,rfl⟩
    | slot =>
      obtain ⟨zs,h⟩ := ih
      exact ⟨zs,by simp [count,h]⟩

-- spec: core.check.merged perm.merged core.check.join core.check.loop elab.join elab.loop.writes
theorem at_boundary (σ : Store V) (ps : List Path) (p xs : Path) (s t : Side)
    (h : child p s ++ xs ∈ ps) :
    view (refresh σ (listed ps)) (child p t) =
      fun ys => Snapshot.fresh (child p t ++ ys) := by
  funext ys
  apply ((refreshed ..).mp rfl _).2
  intro ok
  have mem : count p ∈ listed ps := (listed_iff ..).mpr ⟨_,h,counts ..⟩
  have sub := covers (child p t) ys
  rw [counts] at sub
  exact within sub (ok _ mem)

end Reference.Validity.MergedEffect

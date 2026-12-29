import Reference.Validity.JoinRegion

/-! Compare the unchanged frontier, not an enclosing record term.
The context supplies its resolved fields in declaration order. The
observation at a whole subrecord determines those below it. Frontier
points include complete unlisted locals subject to agreement. Locals
inferred unavailable or opened are handled by the shape judgment. -/
namespace Reference.Validity.JoinFrame
open VersionPath JoinRegion

-- spec: core.check.join core.check.loop
abbrev Term := VersionRead.Tree Nat

-- spec: core.check.join core.check.loop
structure Store where
  contents : Place → Option Term
  typeOf : Nat → Nat
  access : Nat → Nat

-- spec: core.check.join core.check.loop
def Changed (written : List Place) (p : Place) := ∃ w ∈ written, Overlap w p

-- spec: core.check.join core.check.loop
def touched (written : List Place) (p : Place) :=
  written.any fun w => touches w p

-- spec: core.check.join core.check.loop
theorem changed (written : List Place) (p : Place) :
    touched written p = true ↔ Changed written p := by
  simp only [touched,Changed,List.any_eq_true,overlap]

/-- A point on the frontier is either a local or a child of an
affected record. A change at a deeper field visits its ancestors. -/
-- spec: core.check.join core.check.loop
def Frontier (written : List Place) (p : Place) :=
  ¬ Changed written p ∧
    (p.path = [] ∨ ∃ parent i, p.path = parent ++ [i] ∧ Changed written ⟨p.home,parent⟩)

-- spec: core.check.join core.check.loop
def border (written : List Place) (p : Place) : Bool :=
  !touched written p && (p.path.isEmpty || touched written ⟨p.home,p.path.dropLast⟩)

-- spec: core.check.join core.check.loop
theorem frontier (written : List Place) (p : Place) :
    border written p = true ↔ Frontier written p := by
  simp only [border,Frontier,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,changed,List.isEmpty_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro (h|h)
    · exact .inl h
    · cases eq : p.path with
      | nil => exact .inl rfl
      | cons i ps =>
        rw [eq] at h
        exact .inr ⟨_,_,(List.dropLast_concat_getLast (List.cons_ne_nil i ps)).symm,h⟩
  · rintro (h|⟨xs,j,eq,h⟩)
    · exact .inl h
    · right; rw [eq,List.dropLast_concat]; exact h

-- spec: core.check.join core.check.loop
def Kept (ws : List Place) (old now : Store) (p : Place) :=
  Frontier ws p → now.contents p = old.contents p

-- spec: core.check.join core.check.loop
def keeps (ws : List Place) (old now : Store) (p : Place) :=
  if border ws p then decide (now.contents p = old.contents p) else true

-- spec: core.check.join core.check.loop
theorem kept (ws : List Place) (old now : Store) (p : Place) :
    keeps ws old now p = true ↔ Kept ws old now p := by
  rw [keeps,Kept,← frontier]
  cases border ws p <;> simp

-- spec: core.check.join core.check.loop
def Compatible (old now : Store) (w : Place) :=
  w.path ≠ [] →
    now.typeOf w.home = old.typeOf w.home ∧ now.access w.home = old.access w.home

-- spec: core.check.join core.check.loop
def compatible (old now : Store) (w : Place) :=
  w.path.isEmpty || (decide (now.typeOf w.home = old.typeOf w.home) &&
    decide (now.access w.home = old.access w.home))

-- spec: core.check.join core.check.loop
theorem compatibility (old now : Store) (w : Place) :
    compatible old now w = true ↔ Compatible old now w := by
  unfold compatible Compatible
  cases w.path <;> simp

-- spec: core.check.join core.check.loop
def Agrees (all ws : List Place) (old now : Store) :=
  (∀ w ∈ ws, Compatible old now w) ∧ ∀ p ∈ all, Kept ws old now p

-- spec: core.check.join core.check.loop
def agrees (all ws : List Place) (old now : Store) :=
  ws.all (compatible old now) && all.all (keeps ws old now)

-- spec: core.check.join core.check.loop
theorem agreed (all ws : List Place) (old now : Store) :
    agrees all ws old now = true ↔ Agrees all ws old now := by
  simp only [agrees,Agrees,Bool.and_eq_true,List.all_eq_true,kept,compatibility]

-- spec: core.check.join core.check.loop
theorem omitted {old now : Store} (h : p ∈ all) (unlisted : Frontier ws p)
    (different : now.contents p ≠ old.contents p) :
    agrees all ws old now = false := by
  exact Bool.eq_false_iff.mpr fun ok => different (((agreed ..).mp ok).2 p h unlisted)

-- spec: core.check.join core.check.loop
theorem replacement (h : p ∈ ws) (a : Covers p q ∨ Covers q p) (old now : Store) :
    keeps ws old now q = true :=
  (kept ..).mpr fun b => (b.1 ⟨_,h,(JoinRegion.split ..).mpr a⟩).elim

end Reference.Validity.JoinFrame

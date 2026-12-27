import Proverb.CoreSpec.Exec

/-! Chapter 13 separation and access on already resolved places. A proof
requirement for a pair is distinct from structural disjointness. The
executable hold checks use only the latter. -/
namespace Reference.Validity.Access
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT)
    {xs ys : List (RProj Tm)} {s : Sep LT} {a b : RPlace Tm}

-- spec: core.check.apart
theorem path_complete (h : PathSep K xs ys s) : pathSep K xs ys = some s := by
  induction h with
  | left => rfl
  | right => rename_i x; cases x <;> rfl
  | same _ ih => simp [pathSep, ih]
  | fields ne | elems ne => simp [pathSep, ne]
  | elemRange | rangeElem => rfl
  | ranges ne =>
    simp only [ne_eq, Prod.mk.injEq] at ne
    simp [pathSep, ne]

-- spec: core.check.apart
theorem path_sound (h : pathSep K xs ys = some s) : PathSep K xs ys s := by
  induction xs generalizing ys with
  | nil => simp [pathSep] at h; subst s; exact .left
  | cons x xs ih =>
    cases ys with
    | nil => simp [pathSep] at h; subst s; exact .right
    | cons y ys =>
      rw [pathSep.eq_def] at h
      simp only at h
      split at h
      · subst y; exact .same (ih h)
      · rename_i ne
        cases x <;> cases y <;> simp at h ne
        all_goals subst s
        all_goals first
        | exact .fields ne
        | exact .elems ne
        | exact .elemRange
        | exact .rangeElem
        | exact .ranges (by simp; exact ne)

-- spec: core.check.apart
theorem separation : placeSep K a b = some s ↔ PlaceSep K a b s := by
  constructor
  · intro h
    unfold placeSep at h
    split at h
    · exact .paths (by assumption) (path_sound K h)
    · cases h; exact .roots (by assumption)
  · intro h
    cases h with
    | roots ne => simp [placeSep, ne]
    | paths eq sep => simp [placeSep, eq, path_complete K sep]

-- spec: core.check.apart core.check.hold
theorem overlap : overlaps K a b = true ↔ Overlaps K a b := by
  unfold overlaps Overlaps
  rw [← separation K]
  cases placeSep K a b with
  | none => simp
  | some s => cases s <;> simp

omit [DecidableEq Tm] in
-- spec: core.check.accessor core.check.hold
theorem yielded (modes : List Bool) (field : String) :
    (modes.zipIdx.any fun e => e.1 && toString e.2 == field) = true ↔
      ∃ i : Nat, field = toString i ∧ modes[i]? = some true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨m, i⟩, h, ok⟩
    simp at ok
    exact ⟨i, ok.2.symm, ok.1 ▸ List.mem_zipIdx_iff_getElem?.mp h⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨(true, i), List.mem_zipIdx_iff_getElem?.mpr hi, by simp⟩

omit [DecidableEq Tm] in
-- spec: core.check.hold core.check.static core.check.accessor
theorem root (S : State Tm LT) (p : RPlace Tm) :
    exclusive S p = true ↔ S.exclusive p := by
  unfold exclusive State.exclusive
  cases p.root with
  | stat => simp
  | loc x =>
    cases hx : S.lookup x with
    | none => simp [hx]
    | some l =>
      cases mode : l.access with
      | owned | lent => simp [hx, mode]
      | yielded es =>
        cases p.path.head? with
        | none => simp [hx, mode]
        | some j =>
          cases j <;> simp only [hx, mode, Bool.and_eq_true, Bool.not_eq_true', yielded] <;> simp

-- spec: core.check.hold
theorem read (S : State Tm LT) (p : RPlace Tm) :
    canRead K S p = true ↔ S.canRead K p := by
  simp only [canRead, State.canRead, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, ← overlap K]
  simp [← Bool.not_eq_true]
  grind

-- spec: core.check.hold
theorem write (S : State Tm LT) (p : RPlace Tm) :
    canWrite K S p = true ↔ S.canWrite K p := by
  simp [canWrite, State.canWrite, root, ← overlap K]

-- spec: core.any.open core.check.hold
inductive Shared : Content Tm LT → List (RProj Tm) → Prop where
  | root : Shared (.anyOpen .shr t U c) (.any :: rest)
  | field : fs.lookup f = some (U, c) → Shared c rest →
      Shared (.opened fs ob) (.field f :: rest)
  | nested : Shared c rest → Shared (.anyOpen m t U c) (.any :: rest)

omit [DecidableEq Tm] in
-- spec: core.any.open core.check.hold
theorem shared {c : Content Tm LT} : c.sharedOpenOn xs = true ↔ Shared c xs := by
  constructor
  · induction xs generalizing c with
    | nil => intro h; cases c <;> contradiction
    | cons j xs ih =>
      intro h
      cases c <;> cases j <;> try contradiction
      · rw [Content.sharedOpenOn] at h
        split at h <;> try contradiction
        exact .field (by assumption) (ih h)
      · simp only [Content.sharedOpenOn, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | inner
        · exact .root
        · exact .nested (ih inner)
  · intro deriv
    induction deriv with
    | root => rfl
    | field find _ ih => simp [Content.sharedOpenOn, find, ih]
    | nested _ ih => simp [Content.sharedOpenOn, ih]

-- spec: core.any.open core.check.hold
theorem read_only {S : State Tm LT} {x : String} {l : Local Tm LT}
    (h : S.lookup x = some l) (seen : Shared l.content xs) :
    canWrite K S ⟨.loc x, xs⟩ = false := by
  have blocked := shared.mpr seen
  simp [canWrite, exclusive, h, blocked]

end Reference.Validity.Access

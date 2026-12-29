import Reference.Validity.UnitOperand

/-! Resolved observation paths. Ordinary storage is partitioned into
disjoint slots by the underlying place rule (including any required
element/range evidence). A path starts at the empty prefix of the
frame. Fields and tuple components extend a path by a slot, whereas
a Merged projection extends it by a side. Both sides stay in the
logical store even if their borrowed addresses coincide. -/
namespace Reference.Validity.MergedPlace
open PermissionType

-- spec: core.check.merged perm.merged
inductive Side where
  | left | right
  deriving DecidableEq

-- spec: core.check.merged
inductive Edge where
  | slot (n : Nat)
  | side (s : Side)
  deriving DecidableEq

-- spec: core.check.merged
abbrev Path := List Edge

-- spec: core.check.merged perm.merged
def child (p : Path) (s : Side) := p ++ [.side s]

-- spec: core.check.merged
abbrev Store (V : Type) := Path → V

-- spec: core.check.merged
def view (σ : Store V) (p : Path) : Store V := fun q => σ (p ++ q)

-- spec: core.check.merged
def content (σ : Store V) (p : Path) :=
  (view σ (child p .left), view σ (child p .right))

-- spec: core.check.merged perm.merged
inductive Action where
  | lend (k : UnitOperand.Borrow)
  | project (s : Side)
  | move | openPlace | replace | destruct

-- spec: core.check.merged perm.merged
inductive Permit (a b : Ty) (p : Path) : Action → Ty × Path → Prop where
  | lend : Permit a b p (.lend k) (.merged a b,p)
  | left : Permit a b p (.project .left) (a,child p .left)
  | right : Permit a b p (.project .right) (b,child p .right)

-- spec: core.check.merged perm.merged
def use (a b : Ty) (p : Path) : Action → Except Unit (Ty × Path)
  | .lend _ => .ok (.merged a b,p)
  | .project .left => .ok (a,child p .left)
  | .project .right => .ok (b,child p .right)
  | .move | .openPlace | .replace | .destruct => .error ()

-- spec: core.check.merged perm.merged
theorem permitted (a b : Ty) (p : Path) (x : Action) (out : Ty × Path) :
    use a b p x = .ok out ↔ Permit a b p x out := by
  cases x <;> try cases ‹Side›
  all_goals constructor <;> intro h <;> cases h <;> constructor

-- spec: core.check.merged
def stage (a b : Ty) (p : Path) :=
  Stage.ofDecision (use a b p) (Permit a b p) (permitted a b p)

-- spec: core.check.merged perm.merged core.check.apart
inductive DisjointPaths : Path → Path → Prop where
  | fields : i ≠ j → DisjointPaths (.slot i :: xs) (.slot j :: ys)
  | descend : DisjointPaths xs ys → DisjointPaths (e :: xs) (e :: ys)

-- spec: core.check.merged core.check.apart
def slots : Edge → Edge → Bool
  | .slot _, .slot _ => true
  | _,_ => false

-- spec: core.check.merged core.check.apart
def separate : Path → Path → Bool
  | e :: xs, f :: ys =>
    if e = f then separate xs ys else slots e f
  | _,_ => false

-- spec: core.check.merged core.check.apart
theorem separated (p q : Path) : separate p q = true ↔ DisjointPaths p q := by
  constructor
  · induction p generalizing q with
    | nil => cases q <;> simp [separate]
    | cons e xs ih =>
      cases q with
      | nil => simp [separate]
      | cons f ys =>
        rw [separate]
        by_cases he : e = f
        · subst f; simp only [↓reduceIte]; exact fun h => .descend (ih _ h)
        · rw [ite_eq_right he]
          cases e <;> cases f <;> simp [slots]
          exact .fields fun h => he (congrArg _ h)
  · intro h
    induction h with
    | fields ne => simp [separate,ne,slots]
    | descend _ ih => simp [separate,ih]

-- spec: core.check.merged core.check.apart
theorem common (p xs ys : Path) : separate (p ++ xs) (p ++ ys) = separate xs ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [separate,ih]

-- spec: core.check.merged core.check.apart
theorem overlaps (p xs : Path) : ¬ DisjointPaths p (p ++ xs) := by
  rw [← separated]
  have h := common p [] xs
  rw [List.append_nil] at h
  rw [h]; cases xs <;> simp [separate]

-- spec: core.check.merged perm.merged core.check.apart
theorem opposite (p xs ys : Path) :
    ¬ DisjointPaths (child p .left ++ xs) (child p .right ++ ys) := by
  rw [← separated,child,child,List.append_assoc,List.append_assoc,common]
  exact fun h => Bool.noConfusion h

-- spec: core.check.merged perm.merged elab.join elab.loop.writes
def count : Path → Path
  | .slot i :: xs => .slot i :: count xs
  | _ => []

-- spec: core.check.merged perm.merged elab.join elab.loop.writes core.check.call.part
theorem counts (p xs : Path) (s : Side) :
    count (child p s ++ xs) = count p := by
  induction p with
  | nil => rfl
  | cons e p ih => cases e <;> simp [child, count] at *; exact ih

-- spec: core.check.merged elab.join elab.loop.writes
theorem counted (p : Path) : count (count p) = count p := by
  induction p with
  | nil => rfl
  | cons e p ih => cases e <;> simp [count,ih]

end Reference.Validity.MergedPlace

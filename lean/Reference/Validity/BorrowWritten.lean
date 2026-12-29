import Reference.Validity.BorrowFields
import Reference.Validity.ContractList

/-! A written operand comes with its ordinary place judgment, including
its actual mode and resolved type. A component may itself have a
checked Merged argument, so its footprint is an ordered list of places.
Reservations across components and entries follow this stage. -/
namespace Reference.Validity.BorrowWritten
open BorrowFields BorrowPaths MergedPlace PermissionNotation
open UnitOperand (Borrow)

-- spec: perm.tuple.parts
structure Operand where
  header : Header
  places : List Path

-- spec: perm.tuple.parts
inductive Written where
  | whole (actual : Header) (place : Path)
  | group (args : List Operand)

-- spec: perm.tuple.parts
def expected (h : Header) := (components h.2).map (fun t => (h.1,t))

-- spec: perm.tuple.parts
inductive Lends (h : Header) : Written → List Operand → Prop where
  | whole : Lends h (.whole h p) [⟨h,[p]⟩]
  | group : xs.map Operand.header = expected h → Lends h (.group xs) xs

-- spec: perm.tuple.parts
def signature (h : Header) := (h.1,code h.2)

-- spec: perm.tuple.parts
theorem exact_signature (x y : Header) : signature x = signature y ↔ x = y := by
  constructor
  · intro eq
    obtain ⟨k,t⟩ := Prod.mk.inj eq
    exact Prod.ext k (faithful _ _ t)
  · rintro rfl; rfl

-- spec: perm.tuple.parts
theorem exact_list (xs ys : List Header) :
    xs.map signature = ys.map signature ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons _ _ ih => cases ys <;> simp [exact_signature,ih]

-- spec: perm.tuple.parts
def lend (h : Header) : Written → Except Unit (List Operand)
  | .whole g p => if signature g = signature h then .ok [⟨g,[p]⟩] else .error ()
  | .group xs =>
    if (xs.map Operand.header).map signature = (expected h).map signature
    then .ok xs else .error ()

-- spec: perm.tuple.parts
theorem lent (h : Header) (a : Written) (xs : List Operand) :
    lend h a = .ok xs ↔ Lends h a xs := by
  constructor
  · cases a with
    | whole g p =>
      rw [lend]
      split
      · have e : g = h := (exact_signature ..).mp (by assumption)
        cases e; intro x; cases x; exact .whole
      · intro x; cases x
    | group bs =>
      rw [lend]; split
      · intro x; cases x; exact .group ((exact_list ..).mp (by assumption))
      · intro x; cases x
  · intro ok
    cases ok with
    | whole => simp [lend]
    | group eq => simp [lend,eq]

-- spec: perm.tuple.parts
def stage (h : Header) := Stage.ofDecision (lend h) (Lends h) (lent h)

-- spec: perm.tuple.parts
theorem zero (k : Borrow) (t : PermissionType.Ty) :
    lend (k,t) (.group []) = .ok [] ↔ PermissionParts.Empty t := by
  rw [lent,← nothing]
  constructor
  · intro h
    cases h with
    | group eq =>
      have e : [] = (components t).map (fun u => (k,u)) := eq
      exact List.map_eq_nil_iff.mp e.symm
  · intro h; apply Lends.group; simp [expected,h]

-- spec: perm.tuple.parts
theorem whole_type (k : Borrow) (t u : PermissionType.Ty) (p : Path) :
    (∃ xs, lend (k,t) (.whole (k,u) p) = .ok xs) ↔ t = u := by
  simp only [lent]
  constructor
  · rintro ⟨_,ok⟩; cases ok; rfl
  · rintro rfl; exact ⟨_,.whole⟩

-- spec: perm.tuple.parts
theorem position (name : Option Nat) (a : Written) (ls : List ContractList.Label)
    (as : List Written) (ys : List (Option Written)) :
    ContractList.positional (.exposed name :: ls) (a :: as) = .ok (some a :: ys) ↔
      ContractList.positional ls as = .ok ys := by
  rw [ContractList.positional]
  cases ContractList.positional ls as <;> simp [Except.map]

end Reference.Validity.BorrowWritten

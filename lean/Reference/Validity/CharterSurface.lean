import Reference.Validity.CharterLaws

/-! Headers are already resolved, specialized and normalized. Each
slot refers to the named member of the trait. Numbers are positions in
the formal parameter list. Other types, modes or extra binders make the
signature ineligible. The caller supplies the Logical bound separately. -/
namespace Reference.Validity.CharterSurface
open CharterLaws

-- spec: perm.charter
inductive Slot where
  | join | valid | empty | law (l : Law)
  deriving DecidableEq

-- spec: perm.charter
inductive Expr where
  | arg (i : Nat)
  | empty
  | join (x y : Expr)
  deriving DecidableEq

-- spec: perm.charter
inductive SortOf where
  | self | prop
  | valid (value : Expr)
  | equal (left right : Expr)
  | other
  deriving DecidableEq

-- spec: perm.charter
structure Header where
  logic : Bool
  inputs : List SortOf
  result : SortOf
  deriving DecidableEq

open Expr in
-- spec: perm.charter
def expected : Slot → Header
  | .join => ⟨true,[.self,.self],.self⟩
  | .valid => ⟨true,[.self],.prop⟩
  | .empty => ⟨true,[],.self⟩
  | .law .comm =>
    ⟨true,[.self,.self],.equal (join (arg 0) (arg 1)) (join (arg 1) (arg 0))⟩
  | .law .assoc =>
    ⟨true,[.self,.self,.self],
      .equal (join (join (arg 0) (arg 1)) (arg 2)) (join (arg 0) (join (arg 1) (arg 2)))⟩
  | .law .unit => ⟨true,[.self],.equal (join (arg 0) empty) (arg 0)⟩
  | .law .validPart =>
    ⟨true,[.self,.self,.valid (join (arg 0) (arg 1))],.valid (arg 0)⟩
  | .law .validEmpty => ⟨true,[],.valid empty⟩

-- spec: perm.charter
structure Surface where
  logical : Bool
  member : Slot → Option Header

-- spec: perm.charter
def slots : List Slot :=
  [.join,.valid,.empty,.law .comm,.law .assoc,.law .unit,.law .validPart,.law .validEmpty]

-- spec: perm.charter
theorem listed (s : Slot) : s ∈ slots := by
  cases s with
  | law l => cases l <;> decide
  | _ => decide

-- spec: perm.charter
def Matches (s : Surface) :=
  s.logical = true ∧ ∀ k, s.member k = some (expected k)

-- spec: perm.charter
def check (s : Surface) : Except Unit Unit :=
  if s.logical && slots.all (fun k => decide (s.member k = some (expected k))) then
    .ok ()
  else .error ()

-- spec: perm.charter
theorem checked (s : Surface) (u : Unit) : check s = .ok u ↔ Matches s := by
  cases u
  simp only [check,guard_success,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    and_true,Matches]
  exact and_congr_right fun _ =>
    ⟨fun all k => all k (listed k),fun all k _ => all k⟩

-- spec: perm.charter
def stage := Stage.ofDecision check (fun s _ => Matches s) checked

-- spec: perm.charter
theorem reject (s : Surface) (k : Slot) (bad : s.member k ≠ some (expected k)) :
    stage.check s = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,all⟩
  exact bad (all k)

-- spec: perm.charter
theorem carrier (s : Surface) (bad : s.logical = false) : stage.check s = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  exact Bool.false_ne_true (bad.symm.trans ok)

-- spec: perm.charter
theorem present :
    stage.check ⟨true,fun k => some (expected k)⟩ = .ok () :=
  (Stage.accepts ..).mpr ⟨rfl,fun _ => rfl⟩

end Reference.Validity.CharterSurface

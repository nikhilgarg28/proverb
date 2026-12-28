import Reference.Validity.CaptureSolve
import Reference.Validity.CaptureData

/-! Retain the specialized entry at its own position, even with no
parts. Taking a tuple looks up its parts in order. Copyability is a
property of the selected part's type, independent of its place. -/
namespace Reference.Validity.CaptureParts
open UnitOperand (Need Borrow)
open BorrowSearch (Binding)
open CaptureSearch (World)
open PermissionPlan (Mode)

-- spec: fn.capture.by-type perm.tuple.parts
def parts (w : World) (i : Nat) (q : Need) : List BorrowParts.Need :=
  match q.mode with
  | .read => BorrowParts.requests i .shared q.type
  | .write => BorrowParts.requests i .exclusive q.type
  | .take => (BorrowParts.requests i .shared q.type).map fun n =>
    { n with kind := if w.copy n.key then .shared else .exclusive }

-- spec: fn.capture.by-type perm.tuple.parts
theorem keys (w : World) (i : Nat) (q : Need) :
    (parts w i q).map BorrowParts.Need.key = PermissionParts.parts q.type := by
  rw [parts]
  cases q.mode with
  | take => rw [List.map_map]; exact (BorrowParts.one_entry i .shared _).1
  | read => exact (BorrowParts.one_entry i .shared _).1
  | write => exact (BorrowParts.one_entry i .exclusive _).1

-- spec: fn.capture.by-type perm.tuple.parts
theorem position (w : World) (i : Nat) (q : Need) (h : n ∈ parts w i q) :
    n.entry = i := by
  rw [parts] at h
  cases m : q.mode <;> rw [m] at h
  · exact ((BorrowParts.one_entry i .shared q.type).2 n h).1
  · exact ((BorrowParts.one_entry i .exclusive q.type).2 n h).1
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact ((BorrowParts.one_entry i .shared q.type).2 a mem).1

-- spec: fn.capture.by-type fn.contract.unit
def temporary (i : Nat) (q : Need) : Option UnitOperand.Operand :=
  if (PermissionParts.parts q.type).isEmpty then some (UnitOperand.provide i q.type q.mode)
  else none

-- spec: fn.capture.by-type fn.contract.unit perm.tuple.parts
theorem empty (w : World) (i : Nat) (q : Need) (o : UnitOperand.Operand) :
    temporary i q = some o ↔ parts w i q = [] ∧ UnitOperand.Checks i q none o := by
  have emp : (PermissionParts.parts q.type).isEmpty = true ↔ parts w i q = [] := by
    rw [← keys w i q,List.isEmpty_iff,List.map_eq_nil_iff]
  rw [temporary,← UnitOperand.prepared,UnitOperand.prepare,Except.ok.injEq]
  split
  · rename_i h; rw [Option.some.injEq,and_iff_right (emp.mp h)]
  · rename_i h; simp only [reduceCtorEq,mt emp.mpr h,false_and]

-- spec: fn.capture.by-type perm.tuple.parts
def block (w : World) (i : Nat) : List Need → List BorrowParts.Need
  | [] => []
  | q :: qs => parts w i q ++ block w (i+1) qs

-- spec: fn.capture.by-type fn.contract.find.choice
def owning (qs : List Need) (n : BorrowParts.Need) :=
  (qs[n.entry]?.map Need.mode) == some Mode.take

-- spec: fn.capture.by-type fn.contract.find.choice
def moves (qs : List Need) (n : BorrowParts.Need) :=
  owning qs n && decide (n.kind = .exclusive)

-- spec: fn.capture.by-type fn.contract.find.choice
def borrow (x : BorrowPaths.Header) : Need := ⟨x.2,UnitOperand.mode x.1⟩

-- spec: fn.capture.by-type perm.tuple.parts
theorem borrowed (w : World) (xs : List BorrowPaths.Header) (i : Nat) :
    block w i (xs.map borrow) = BorrowPaths.block i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨_|_,t⟩ <;> rw [List.map_cons,block,ih,BorrowPaths.block] <;> rfl

-- spec: fn.capture.by-type fn.contract.find.choice
theorem no_move (xs : List BorrowPaths.Header) : moves (xs.map borrow) = fun _ => false := by
  funext n
  rw [moves,owning,List.getElem?_map]
  rcases xs[n.entry]? with _|⟨_|_,t⟩ <;> rfl

-- spec: fn.capture.by-type fn.contract.find.choice
def select (w : World) (qs : List Need) :=
  CaptureSolve.solve w (moves qs) (block w 0 qs)

-- spec: fn.capture.by-type fn.contract.find.choice perm.merged
theorem as_call (w : World) (xs : List BorrowPaths.Header) :
    select w (xs.map borrow) = ModeInvocation.call w.frame xs := by
  rw [select,no_move,borrowed,CaptureSolve.same_result]; rfl

end Reference.Validity.CaptureParts

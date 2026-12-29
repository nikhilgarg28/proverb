import Reference.Validity.AllocatorNeeds

/-! Check the fixed portion of the Allocator declaration and the two
implementation-selected projections together. Ordinary signature
checking owns the omitted proof entries, the contents of the optional
allocation result and the meaning of a raw block and its receipt. -/
namespace Reference.Validity.AllocatorSurface
open AllocatorNeeds ModePair
open BorrowPaths (Header)
open PermissionType (Ty)

-- spec: mem.alloc.needs mem.alloc.trait
inductive TypeName where
  | self | usize | issuer | allocationOption | unit | loc | nat
  | raw (location size : Nat)
  | other (identity : Nat)
  deriving DecidableEq

-- spec: mem.alloc.needs
inductive Passing where
  | value | shared | mutable
  deriving DecidableEq

-- spec: mem.alloc.needs mem.alloc.trait
structure Signature where
  logical : Bool
  generics : List TypeName
  params : List (Passing × TypeName)
  result : TypeName
  deriving DecidableEq

-- spec: mem.alloc.needs mem.alloc.trait
structure Declaration where
  fungible : Bool
  id : Signature
  alloc : Signature
  free : Signature
  requirements : ModeLibrary.Input

-- spec: mem.alloc.needs mem.alloc.trait
inductive Shape : Declaration → Prop where
  | allocator : Shape ⟨true,⟨true,[],[],.issuer⟩,
      ⟨false,[],[(.mutable,.self),(.value,.usize),(.value,.usize)],.allocationOption⟩,
      ⟨false,[.loc,.nat],[(.mutable,.self),(.value,.raw 0 1)],.unit⟩,req⟩

-- spec: mem.alloc.needs mem.alloc.trait
def accepts (d : Declaration) : Bool :=
  d.fungible &&
  decide (d.id = ⟨true,[],[],.issuer⟩) &&
  decide (d.alloc = ⟨false,[],[(.mutable,.self),(.value,.usize),(.value,.usize)],.allocationOption⟩) &&
  decide (d.free = ⟨false,[.loc,.nat],[(.mutable,.self),(.value,.raw 0 1)],.unit⟩)

-- spec: mem.alloc.needs mem.alloc.trait
theorem shape (d : Declaration) : accepts d = true ↔ Shape d := by
  constructor
  · cases d
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩; exact .allocator
  · intro h; cases h; rfl

-- spec: mem.alloc.needs
def Valid (heap : Ty) (f : MergedKind.Facts) (d : Declaration) (a : Provider)
    (out : Pair × List (List Header)) :=
  Shape d ∧ Needs f a out.1 ∧ ModeLibrary.Valid out.1 (.allocator heap) d.requirements out.2

-- spec: mem.alloc.needs
def check (heap : Ty) (f : MergedKind.Facts) (d : Declaration) (a : Provider) :
    Except Unit (Pair × List (List Header)) :=
  if accepts d then
    match project f a with
    | .error _ => .error ()
    | .ok m => (ModeLibrary.check m (.allocator heap) d.requirements).map (Prod.mk m)
  else .error ()

-- spec: mem.alloc.needs mem.alloc.trait
theorem checked (heap : Ty) (f : MergedKind.Facts) (d : Declaration) (a : Provider)
    (out : Pair × List (List Header)) :
    check heap f d a = .ok out ↔ Valid heap f d a out := by
  rcases out with ⟨m,hs⟩
  simp only [Valid,← projected,← shape,← ModeLibrary.checked]
  constructor
  · rw [check]; split
    · rename_i good
      cases h : project f a with
      | error => intro u; cases u
      | ok p =>
        simp only
        cases g : ModeLibrary.check p (.allocator heap) d.requirements <;>
          intro u <;> cases u
        exact ⟨good,rfl,g⟩
    · intro u; cases u
  · rintro ⟨shapeEq,p,h⟩; simp [check,shapeEq,p,h,Except.map]

-- spec: mem.alloc.needs
def stage (heap : Ty) (f : MergedKind.Facts) (d : Declaration) :=
  Stage.ofDecision (check heap f d) (Valid heap f d) (checked heap f d)

-- spec: mem.alloc.needs mem.alloc.heap mem.alloc.trait
theorem heap_position (ok : check heap f d a = .ok out) :
    Shape d ∧ Needs f a out.1 ∧
      out.2 = [(.shared,heap) :: headers out.1,headers out.1] := by
  obtain ⟨shapeOk,m,_,_,_,h⟩ := (checked ..).mp ok
  exact ⟨shapeOk,m,h⟩

-- spec: mem.alloc.needs mem.alloc.heap
theorem system (ok : check heap f d .malloc = .ok out) :
    out.1 = empty ∧ out.2 = [(.shared,heap) :: headers empty,headers empty] := by
  rcases out with ⟨m,hs⟩
  obtain ⟨_,need,shapeEq⟩ := heap_position ok
  change Needs f .malloc m at need
  cases need; exact ⟨rfl,shapeEq⟩

end Reference.Validity.AllocatorSurface

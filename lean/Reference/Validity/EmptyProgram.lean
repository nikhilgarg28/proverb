import Reference.Validity.EmptyTicket
import Reference.Validity.CellLayout

/-! Connect the layout judgment for unit and ordinary runtime records
to exact target observations, cell slots, checking and erasure. -/
namespace Reference.Validity.EmptyProgram
open EmptyLayout RecordLayout LinearHome

-- spec: types.zero-size mem.layout
inductive Shape where
  | unit
  | record (fields : List (Option Field))

-- spec: types.zero-size mem.layout
def resolve : Shape → Field
  | .unit => empty
  | .record fs => aggregate fs

-- spec: types.zero-size mem.layout
def NoPayload : Shape → Prop
  | .unit => True
  | .record fs => ∀ f, some f ∈ fs → f.bytes = 0

-- spec: types.zero-size mem.layout
theorem zero (s : Shape) : resolve s = empty ↔ NoPayload s := by
  cases s with
  | unit => exact iff_of_true rfl trivial
  | record fs => exact no_payload fs

-- spec: types.zero-size mem.layout
def target : Shape → TargetLayout.Request
  | .unit => .fixed ⟨[],⟨0,1⟩⟩
  | .record fs => .ordinary (pack (fs.filterMap id))

-- spec: types.zero-size mem.layout
theorem observed (abi : ForeignRecord.ABI) (pointer : PointerABI.Target) (s : Shape)
    (l : ArrayLayout.Layout) :
    (TargetLayout.pipeline abi pointer).check (target s) = .ok l ↔
    l = ⟨(resolve s).bytes,(resolve s).align⟩ := by
  rw [TargetLayout.constants]
  cases s <;> cases l <;>
    simp [target,TargetLayout.Required,resolve,empty,aggregate,eq_comm]

-- spec: types.zero-size mem.layout
theorem arrays (s : Shape) (h : NoPayload s) (n limit : Nat) :
    let t := resolve s
    t.bytes = 0 ∧ t.align = 1 ∧
      ArrayLayout.build limit (.array n (.base ⟨t.bytes,t.align⟩ true)) = .ok ⟨0,1⟩ := by
  have z := (zero s).mpr h
  rw [z]
  exact ⟨rfl,rfl,by simp [ArrayLayout.build,empty_array limit n empty rfl]⟩

-- spec: types.zero-size core.ghost.linear
theorem checked (s : Shape) (h : NoPayload s) (v : Bundle F) (n : Nat)
    (data : List UInt8) (encoded : data.length = (resolve s).bytes) :
    PayloadEffects.emit n data (.whole v) = [] ∧ move (.whole v) = .ok (.moved,v) ∧
    held (.whole v) = tickets v.parent ++ v.fields.flatMap Prod.snd ∧
    move (F := F) .moved = .error () :=
  PayloadEffects.checked_move n data v (resolve s) encoded ((exactly _).mp ((zero s).mpr h))

-- spec: types.zero-size mem.layout mem.cell.identity
theorem positions (abi : ForeignRecord.ABI) (pointer : PointerABI.Target)
    (s : Shape) (h : NoPayload s) (base : PointerSpace.Loc) (i j : Nat) (diff : i ≠ j) :
    ∃ x y, (CellLayout.pipeline base i abi pointer).check (target s) = .ok x ∧
      (CellLayout.pipeline base j abi pointer).check (target s) = .ok y ∧
      x.loc.cell ≠ y.loc.cell ∧ x.loc.block = y.loc.block ∧
      ∀ a, ¬ CellLayout.Covers x a := by
  have t : (TargetLayout.pipeline abi pointer).check (target s) = .ok ⟨0,1⟩ :=
    (observed ..).mpr (by rw [(zero s).mpr h]; rfl)
  refine ⟨CellLayout.cell base i ⟨0,1⟩,CellLayout.cell base j ⟨0,1⟩,?_,?_,
    CellLayout.slots base i ⟨0,1⟩ j rfl diff⟩
  all_goals
    apply (Stage.accepts ..).mpr
    exact ⟨_,(Stage.accepts ..).mp t,(CellLayout.indexed ..).mp rfl⟩

end Reference.Validity.EmptyProgram

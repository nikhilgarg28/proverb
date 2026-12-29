import Reference.Validity.TargetLayout
import Reference.Validity.RunPosition

/-! What occupies bytes is a half-open span. What identifies a cell
also includes the slot, even if that span is empty. -/
namespace Reference.Validity.CellLayout
open PointerSpace BlockMemory ArrayLayout

-- spec: mem.layout types.zero-size
structure Span where
  loc : Loc
  bytes : Nat

-- spec: mem.layout types.zero-size ptr.offset
def cell (base : Loc) (index : Nat) (l : Layout) : Span :=
  ⟨elem base l.bytes index,l.bytes⟩

variable (base : Loc) (i : Nat) (l : Layout)

-- spec: mem.layout types.zero-size ptr.offset
def At (s : Span) : Prop :=
  s.loc.block.blk = base.block.blk ∧
  s.loc.block.off = base.block.off + i * l.bytes ∧
  s.loc.region = base.region ∧ s.loc.index = base.index + i ∧ s.bytes = l.bytes

-- spec: mem.layout types.zero-size ptr.offset
theorem indexed (s : Span) : cell base i l = s ↔ At base i l s := by
  rcases s with ⟨⟨⟨b,o⟩,r,n⟩,k⟩
  simp [cell,At,elem,Nat.mul_comm l.bytes,and_assoc,eq_comm]

-- spec: mem.layout types.zero-size
def stage : Stage Layout Span Empty where
  valid := At base i
  rejects _ _ := False
  check t := .ok (cell base i t)
  accepts _ _ := by rw [Except.ok.injEq]; exact indexed ..
  errors _ e := nomatch e

-- spec: mem.layout
def Covers (s : Span) (a : BlockAddr) :=
  a.blk = s.loc.block.blk ∧ s.loc.block.off ≤ a.off ∧ a.off < s.loc.block.off + s.bytes

-- spec: mem.layout
theorem bytes (a : BlockAddr) :
    Covers (cell base i l) a ↔
    ∃ j : Fin l.bytes, a = ⟨base.block.blk,base.block.off + i * l.bytes + j.val⟩ := by
  simp only [Covers,cell,elem,Nat.mul_comm l.bytes]
  constructor
  · rintro ⟨blk,low,high⟩
    refine ⟨⟨a.off - (base.block.off + i*l.bytes),by omega⟩,?_⟩
    cases a
    simp only [BlockAddr.mk.injEq]
    exact ⟨blk,(Nat.add_sub_of_le low).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨rfl,Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩

-- spec: mem.layout ptr.offset
theorem end_bound (m : Proverb.Machine.Raw.Mem) :
    Inside m (cell base i l).loc.block (cell base i l).bytes ↔
      ∃ b, m.live base.block.blk = some b ∧ base.block.off + l.bytes * (i+1) ≤ b.size := by
  simp only [cell,live,elem,Nat.mul_succ,← Nat.add_assoc]

-- spec: mem.layout types.zero-size mem.cell.identity
theorem slots (j : Nat) (z : l.bytes = 0) (different : i ≠ j) :
    (cell base i l).loc.cell ≠ (cell base j l).loc.cell ∧
    (cell base i l).loc.block = (cell base j l).loc.block ∧
    ∀ a, ¬ Covers (cell base i l) a := by
  refine ⟨fun h => different ((RunPosition.distinct base l.bytes i j).mp h),?_,?_⟩
  · simp [cell,elem,z]
  · intro a h
    obtain ⟨k,_⟩ := (bytes ..).mp h
    exact Nat.not_lt_zero k.val (Nat.lt_of_lt_of_eq k.isLt z)

variable (abi : ForeignRecord.ABI) (pointer : PointerABI.Target)

-- spec: mem.layout trust.layout
def pipeline := (TargetLayout.pipeline abi pointer).thenDo (stage base i)

-- spec: mem.layout trust.layout
theorem observed (q : TargetLayout.Request) (s : Span) :
    (pipeline base i abi pointer).check q = .ok s ↔
      ∃ r, TargetLayout.Required abi pointer q r ∧ At base i r.plan.layout s := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨⟨n,a⟩,⟨r,ok,b,e⟩,h⟩
    have same : r.plan.layout = ⟨n,a⟩ := by rw [← show r.plan.layout.bytes = n from b,
      ← show r.plan.layout.align = a from e]
    exact ⟨r,ok,same.symm ▸ h⟩
  · rintro ⟨r,ok,h⟩
    exact ⟨r.plan.layout,⟨r,ok,rfl,rfl⟩,h⟩

-- spec: types.zero-size mem.layout
theorem outer :
    let unit := EmptyLayout.empty
    let inner := EmptyLayout.aggregate []
    let wrapper := EmptyLayout.aggregate [some inner]
    unit.bytes = 0 ∧ unit.align = 1 ∧ inner.bytes = 0 ∧ inner.align = 1 ∧
    wrapper.bytes = 0 ∧ wrapper.align = 1 ∧
    ArrayLayout.build 127 (.array 8 (.base ⟨inner.bytes,inner.align⟩ true)) = .ok ⟨0,1⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.CellLayout

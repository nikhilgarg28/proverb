import Proverb.Identity
import Reference.Validity.Stage

/-! A logical location retains its allocation, byte offset and cell.
The offset of a derived location is mathematical. Only the virtual
address wraps. A placement is chosen separately for each execution. -/
namespace Reference.Validity.PointerSpace

-- spec: mem.model mem.addr
structure BlockAddr where
  blk : Nat
  off : Nat
  deriving DecidableEq

-- spec: mem.cell.identity mem.addr
structure Loc where
  block : BlockAddr
  region : Proverb.CellId
  index : Nat
  deriving DecidableEq

/- Selecting a slot appends its absolute index to the region path.
   An offset advances that index within the same run. -/
-- spec: mem.cell.identity
def Loc.cell (l : Loc) : Proverb.CellId :=
  ⟨l.region.origin,l.region.path ++ [l.index]⟩

-- spec: mem.addr
abbrev Word := Fin (2^64)

-- spec: mem.model mem.addr gen.std.pointer
abbrev Placement := Nat → Word

-- spec: mem.addr mem.model
def place (base : Placement) (a : BlockAddr) : Word :=
  ⟨((base a.blk).val + a.off) % 2^64,Nat.mod_lt _ (by decide)⟩

-- spec: mem.addr gen.std.pointer
def addr (base : Placement) (l : Loc) := place base l.block

-- spec: mem.addr mem.cell.identity gen.std.pointer
abbrev Ptr (base : Placement) := {l : Loc // 0 < (addr base l).val}

-- spec: mem.addr
def bits {base : Placement} : Option (Ptr base) → Word
  | none => 0
  | some p => addr base p.val

-- spec: mem.cell.identity mem.addr
def elem (l : Loc) (size i : Nat) : Loc :=
  ⟨⟨l.block.blk,l.block.off + size * i⟩,l.region,l.index + i⟩

variable (base : Placement) (l m : Loc)

-- spec: mem.addr
theorem formula :
    (addr base l).val = ((base l.block.blk).val + l.block.off) % 2^64 := rfl

-- spec: mem.addr gen.std.pointer
theorem same_block (same : l.block = m.block) : addr base l = addr base m :=
  congrArg (place base) same

-- spec: mem.addr
theorem nullable (q : Option (Ptr base)) :
    (bits q = 0 ↔ q = none) ∧ (∀ p, q = some p → bits q = addr base p.val) := by
  cases q with
  | none => exact ⟨iff_of_true rfl rfl,fun _ h => nomatch h⟩
  | some p =>
    have ne : bits (some p) ≠ 0 := fun h => Nat.ne_of_gt p.property (congrArg Fin.val h)
    exact ⟨iff_of_false ne (fun h => nomatch h),by intro r h; cases h; rfl⟩

-- spec: mem.addr asm.mem.wrap
theorem element (size i : Nat) :
    (addr base (elem l size i)).val = ((addr base l).val + i * size) % 2^64 := by
  rw [formula,formula]
  simp only [elem,← Nat.add_assoc,Nat.mod_add_mod,Nat.mul_comm size]

-- spec: mem.cell.identity
theorem slot (size i : Nat) :
    let start : Proverb.Pointer := ⟨l.block.off,l.region⟩
    let out := elem l size i
    out.block.blk = l.block.blk ∧ out.block.off = (start.slot size i).address ∧
      out.cell = (start.slot size (l.index + i)).cell := ⟨rfl,rfl,rfl⟩

-- spec: mem.cell.identity
theorem slots (size stride i j : Nat) :
    (elem l size i).cell = (elem m stride j).cell ↔
      l.region = m.region ∧ l.index + i = m.index + j := by
  rcases l with ⟨a,⟨o,p⟩,n⟩
  rcases m with ⟨b,⟨u,q⟩,k⟩
  simp [elem,Loc.cell,and_assoc]

-- spec: mem.cell.identity mem.model gen.std.pointer
theorem zero_size (i j : Nat) (different : i ≠ j) :
    (elem l 0 i).cell ≠ (elem l 0 j).cell ∧
    (elem l 0 i).block = (elem l 0 j).block ∧
    addr base (elem l 0 i) = addr base (elem l 0 j) := by
  have eq : (elem l 0 i).block = (elem l 0 j).block := by simp [elem]
  exact ⟨fun h => different (Nat.add_left_cancel ((slots l l 0 0 i j).mp h).2),eq,same_block _ _ _ eq⟩

end Reference.Validity.PointerSpace

import Proverb.Machine.Bytes
import Reference.Validity.PointerSpace

/-! The block and offset in the logical location and those of the raw
machine describe the same address. The distinguished null address has
no block. A physical word is a separate observation of a location. -/
namespace Reference.Validity.BlockMemory
open PointerSpace Proverb.Machine

-- spec: mem.model
abbrev Address := Option Addr

-- spec: mem.model
def raw (a : BlockAddr) : Addr := ⟨a.blk,a.off⟩

-- spec: mem.model
def logical (a : Addr) : BlockAddr := ⟨a.blk,a.off⟩

-- spec: mem.model
theorem coordinates (a : Addr) (b : BlockAddr) :
    raw (logical a) = a ∧ logical (raw b) = b := ⟨rfl,rfl⟩

-- spec: mem.model types.ptr
def ofPointer {w : Placement} (p : Option (Ptr w)) : Address :=
  p.map (fun q => raw q.val.block)

-- spec: mem.model types.ptr
theorem null {w : Placement} (p : Option (Ptr w)) :
    (ofPointer p = none ↔ p = none) ∧ (ofPointer p = none ↔ bits p = 0) := by
  rw [(nullable w p).1]
  cases p <;> simp [ofPointer]

-- spec: mem.model ptr.offset
def Inside (m : Raw.Mem) (a : BlockAddr) (size : Nat) : Prop :=
  ∃ b, m.blocks a.blk = some b ∧ b.live = true ∧ a.off + size ≤ b.size

-- spec: mem.model ptr.offset
def locate (m : Raw.Mem) (size : Nat) (a : BlockAddr) : Except Unit Addr :=
  match m.live a.blk with
  | none => .error ()
  | some b => if a.off + size ≤ b.size then .ok (raw a) else .error ()

variable (m : Raw.Mem) (a : BlockAddr) (size : Nat)

-- spec: mem.model ptr.offset
theorem live : Inside m a size ↔ ∃ b, m.live a.blk = some b ∧ a.off + size ≤ b.size := by
  unfold Inside Raw.Mem.live
  cases m.blocks a.blk with
  | none => simp
  | some b => cases h : b.live <;> simp [h]

-- spec: mem.model ptr.offset
theorem located (out : Addr) :
    locate m size a = .ok out ↔ Inside m a size ∧ out = raw a := by
  rw [live]
  unfold locate
  cases m.live a.blk with
  | none => simp
  | some b =>
    by_cases h : a.off + size ≤ b.size <;> simp [h,eq_comm]

-- spec: mem.model ptr.offset
def stage (m : Raw.Mem) (size : Nat) : Stage BlockAddr Addr Unit :=
  Stage.ofDecision (locate m size) (fun a out => Inside m a size ∧ out = raw a)
    (fun a => located m a size)

/- Alignment one isolates containment. A raw machine read here witnesses
bounds only. It neither performs the access nor issues a typed right. -/
-- spec: mem.model ptr.offset
theorem raw_bounds : Inside m a size ↔
    ∃ bytes, Raw.Step m (.read (raw a) size 1) (.bytes bytes) m := by
  rw [live]
  constructor
  · rintro ⟨b,found,room⟩
    exact ⟨_,.read m (raw a) size 1 b found ⟨room,Nat.mod_one _,Nat.one_dvd _⟩⟩
  · rintro ⟨_,step⟩
    cases step with
    | read _ _ _ b found fits => exact ⟨b,found,fits.1⟩

-- spec: mem.model ptr.offset
theorem no_escape (l : Loc) (i : Nat) (r : Addr)
    (h : locate m size (elem l size i).block = .ok r) :
    r.blk = l.block.blk ∧ r.off = l.block.off + size * i ∧
    ∃ b, m.live l.block.blk = some b ∧ l.block.off + size * (i+1) ≤ b.size := by
  obtain ⟨inside,rfl⟩ := (located ..).mp h
  obtain ⟨b,found,bound⟩ := (live ..).mp inside
  exact ⟨rfl,rfl,b,found,by simpa only [elem,Nat.mul_succ,← Nat.add_assoc] using bound⟩

-- spec: mem.model ptr.offset
theorem zero (l : Loc) (i : Nat) :
    Inside m (elem l 0 i).block 0 ↔
      ∃ b, m.live l.block.blk = some b ∧ l.block.off ≤ b.size := by
  simp [live,elem]

end Reference.Validity.BlockMemory

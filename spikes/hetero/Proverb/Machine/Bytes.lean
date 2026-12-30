/-
Layer 0 of RFC 0082's machine model (`mach.model`): the processor's memory,
nothing more. Blocks of raw bytes and the operations on byte ranges. It
knows no types, no ghost data, no Corps and no permissions; those are layer
1, typed memory (`Machine/Mem.lean`), whose every step is one of these
(`Step.lowers`). Sequential: one thread, no atomics.

A byte that holds part of a pointer remembers which address it came from
(`AByte.ptr`): that is provenance, which LLVM's bytes carry too, not a type.
-/
namespace Proverb.Machine

/-- An address: a block and a byte offset (`mem.model`). -/
structure Addr where
  blk : Nat
  off : Nat
  deriving DecidableEq, Repr

/-- What one byte of memory holds. -/
inductive AByte where
  | uninit
  | data (b : UInt8)
  | ptr (to : Addr) (i : Nat)
  deriving DecidableEq, Repr

namespace Raw

structure Block where
  size : Nat
  align : Nat
  live : Bool
  bytes : Nat → AByte

namespace Block

def read (b : Block) (off n : Nat) : List AByte :=
  (List.range n).map (fun k => b.bytes (off + k))

def write (b : Block) (off : Nat) (bs : List AByte) : Nat → AByte :=
  fun k => if off ≤ k ∧ k < off + bs.length then bs.getD (k - off) .uninit else b.bytes k

/-- `n` bytes at `off`, aligned to `al`, lie inside the block. -/
def fits (b : Block) (off n al : Nat) : Prop :=
  off + n ≤ b.size ∧ off % al = 0 ∧ al ∣ b.align

instance (b : Block) (off n al : Nat) : Decidable (fits b off n al) := by
  unfold fits; infer_instance

end Block

structure Mem where
  blocks : Nat → Option Block
  next : Nat

namespace Mem

def live (m : Mem) (i : Nat) : Option Block :=
  match m.blocks i with
  | some b => if b.live then some b else none
  | none => none

def grow (m : Mem) (b : Block) : Mem :=
  { blocks := fun j => if j = m.next then some b else m.blocks j, next := m.next + 1 }

def set (m : Mem) (i : Nat) (b : Block) : Mem :=
  { m with blocks := fun j => if j = i then some b else m.blocks j }

end Mem

/-- The machine's operations. Reads and writes name the alignment the
    access needs, as a number. -/
inductive Op where
  | read (a : Addr) (n al : Nat)
  | write (a : Addr) (bs : List AByte) (al : Nat)
  | copy (src dst : Addr) (n : Nat)
  | writeBytes (dst : Addr) (n : Nat) (byte : UInt8)
  -- effects of the environment
  | birth (size align : Nat)
  | retire (blk : Nat)

inductive Reply where
  | unit
  | bytes (bs : List AByte)
  | born (blk : Nat)
  | failed

/-- One step of the machine. Where no step exists, the operation faults:
    on a dead or unborn block, out of bounds, misaligned, or (for `copy`)
    overlapping. -/
inductive Step : Mem → Op → Reply → Mem → Prop
  | read m a n al b :
      m.live a.blk = some b → b.fits a.off n al →
      Step m (.read a n al) (.bytes (b.read a.off n)) m
  | write m a bs al b :
      m.live a.blk = some b → b.fits a.off bs.length al →
      Step m (.write a bs al) .unit (m.set a.blk { b with bytes := b.write a.off bs })
  | copy m src dst n bs bd :
      m.live src.blk = some bs → src.off + n ≤ bs.size →
      m.live dst.blk = some bd → dst.off + n ≤ bd.size →
      (src.blk ≠ dst.blk ∨ src.off + n ≤ dst.off ∨ dst.off + n ≤ src.off) →
      Step m (.copy src dst n) .unit
        (m.set dst.blk { bd with bytes := bd.write dst.off (bs.read src.off n) })
  | writeBytes m dst n byte bd :
      m.live dst.blk = some bd → dst.off + n ≤ bd.size →
      Step m (.writeBytes dst n byte) .unit
        (m.set dst.blk { bd with bytes := bd.write dst.off (List.replicate n (.data byte)) })
  | birth m n al :
      0 < al →
      Step m (.birth n al) (.born m.next)
        (m.grow { size := n, align := al, live := true, bytes := fun _ => .uninit })
  /-- The environment may refuse (the allocator returns null). -/
  | birthFails m n al : Step m (.birth n al) .failed m
  | retire m i b :
      m.live i = some b → Step m (.retire i) .unit (m.set i { b with live := false })

def Faults (m : Mem) (op : Op) : Prop := ¬ ∃ r m', Step m op r m'

end Raw

end Proverb.Machine

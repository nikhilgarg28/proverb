import Cases
import Histories
/- Family checks prompted by the Rust source audit. -/
namespace Repr
open Proverb.Machine
variable {R : Type} {a b c d : Code R}

/-- Apply independent mutable projections to neighbouring fields. -/
def Lens.both (v : Lens a b) (w : Lens c d) : Lens (a.pair c) (b.pair d) where
  get x := (v.get x.1,w.get x.2)
  put x y := (v.put x.1 y.1,w.put x.2 y.2)
  image x := by simp only [v.image,w.image]
  keeps x := by simp only [v.keeps,w.keeps]
  unchanged x := Prod.ext (v.unchanged _) (w.unchanged _)
  readback _ _ := Prod.ext (v.readback _ _) (w.readback _ _)
  last _ _ _ := Prod.ext (v.last _ _ _) (w.last _ _ _)

def Lens.each (v : Lens a b) : (n : Nat) → Lens (a.array n) (b.array n)
  | 0 => ⟨id,fun _ y => y,fun _ => rfl,fun _ => rfl,fun _ => rfl,
          fun _ _ => rfl,fun _ _ _ => rfl⟩
  | n+1 => v.both (v.each n)

/-- A checked mutable slice can use a refined domain for each element.
    All replacement elements get a valid interpretation at the source.
    The count includes zero-size elements. -/
theorem checkedSlice (v : Lens a b) (n : Nat) (old : (a.array n).X) (new : (b.array n).X) :
    ∃ next, Maps (b.array n) (a.array n) new next ∧ (v.each n).get next = new :=
  ⟨_,(v.each n).backward old new,(v.each n).readback old new⟩

/-- Regroup by the target stride. A successful address test and validation
    of the whole live image produce the precise shared view obligation. -/
theorem regroup {addr align count n : Nat} {x : (a.array n).X}
    (width : 0 < a.n)
    (extent : ByteCuts.extent addr (n*a.n) b.n align = some count)
    {bs : Bytes (a.array n).n} (source : Encodes (a.array n) x bs)
    {ys : (b.array count).X} {ds : Bytes (b.array count).n}
    (same : bs.val = ds.val) (valid : Reads (b.array count) ds ys) :
    0 < a.n ∧ 0 < b.n ∧ addr % align = 0 ∧ count*b.n = n*a.n ∧
      Maps (a.array n) (b.array count) x ys := by
  obtain ⟨nz,bytes,aligned⟩ := ByteCuts.extent_spec extent
  exact ⟨width,Nat.pos_of_ne_zero nz,aligned,bytes,viaBytes source same valid⟩

/-- Two live u8s fit one u16 but the original allocation has a third byte.
    Even with no live elements, that capacity cannot be represented exactly. -/
theorem spareByte (used : Nat) (fits : used ≤ 1) (cap : Nat) :
    used*2 ≤ 3 ∧ ¬ (3*1 = cap*2) := by omega

/-- The same four bytes give different answers for a reference at an odd
    address and a reference at a suitably aligned address. -/
theorem misaligned :
    ByteCuts.extent 1 4 4 4 = none ∧ ByteCuts.extent 4 4 4 4 = some 1 := by decide

/-- A local field proof cannot certify a relative target. Two archives
    with the same root byte can differ in whether its target is present. -/
theorem needsRange :
    ¬ ∃ accepts : UInt8 → Prop, ∀ (off : UInt8) (len : Nat), 0 < len →
      (accepts off ↔ off.toNat + 1 ≤ len) := by
  rintro ⟨accepts,h⟩
  have good := (h 1 2 (by decide)).mpr (by decide)
  exact (by decide : ¬ (1 : UInt8).toNat + 1 ≤ 1) ((h 1 1 (by decide)).mp good)
end Repr

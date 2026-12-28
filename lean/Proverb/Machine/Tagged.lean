import Proverb.Machine.Mem

/-! Pointer tags (`ptr.tag`). An address is one word. As in `AByte.ptr`,
the block is provenance, not a part of this number that arithmetic can
recover. Two blocks can have the same base. Even two locations within a
block can have one address, when the locations are zero-sized cells. -/
namespace Proverb.Machine.Tagged

variable {w : Nat}

abbrev Base (w : Nat) := Nat → BitVec w

def address (base : Base w) : Option Loc → BitVec w
  | none => 0
  | some p => base p.addr.blk + BitVec.ofNat w p.addr.off

/-- The first cell of a nonempty grant fits its block. The allocator
    aligns the block base, and wrapping an address to a machine word
    preserves every supported alignment. An empty grant has no first
    cell and supplies no such fact. -/
theorem grants_aligned {V : Values} {b : Block V} {t : V.Ty} {p : Loc}
    (base : Base w) (al : b.align ∣ (base p.addr.blk).toNat)
    (word : V.align t ∣ 2 ^ w)
    {n : Nat} (run : ∀ i < n, fits b t (p.addr.off + i * V.size t)) (pos : 0 < n) :
    (address base (some p)).toNat % V.align t = 0 := by
  have fit : fits b t p.addr.off := by simpa using run 0 pos
  rw [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ word,
      Nat.add_mod, Nat.mod_mod_of_dvd _ word, fit.2.1,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans fit.2.2 al)]
  simp

def clear (mask n : BitVec w) : Prop := n &&& mask = 0

def inside (mask n : BitVec w) : Prop := n &&& mask = n

/-- The metadata travels with the pointer. Neither the byte offset nor
the tag is saved separately. The runtime stores just `bits`. -/
structure Word (w : Nat) where
  origin : Option (Nat × Nat)
  bits : BitVec w

def set (base : Base w) (p : Option Loc) (tag : BitVec w) : Word w :=
  ⟨p.map (fun l => (l.addr.blk, l.cell)), address base p ||| tag⟩

def get (base : Base w) (mask : BitVec w) (v : Word w) : Option Loc × BitVec w :=
  let unmarked := v.bits &&& ~~~mask
  let p := v.origin.map fun (blk, cell) =>
    Loc.mk ⟨blk, (unmarked - base blk).toNat⟩ cell
  (p, v.bits &&& mask)

private theorem complement {mask x : BitVec w} :
    clear mask x ↔ inside (~~~mask) x := by
  unfold clear inside
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have bit := congrArg (fun b : BitVec w => b.getLsbD i) h <;>
    simp [hi] at bit ⊢ <;>
    cases hx : x.getLsbD i <;> cases hm : mask.getLsbD i <;> simp_all

theorem split {mask x tag : BitVec w} (hx : clear mask x) (ht : inside mask tag) :
    (x ||| tag) &&& ~~~mask = x ∧ (x ||| tag) &&& mask = tag := by
  have cx : x &&& ~~~mask = x := complement.mp hx
  have ct : tag &&& ~~~mask = 0 := complement.mpr (by simpa using ht)
  unfold clear at hx
  unfold inside at ht
  simp [BitVec.and_or_distrib_right, cx, ct, hx, ht]

/-- No injectivity assumption on base addresses, no assumption that
the mask is contiguous, and no access to a cell or its value. -/
theorem get_set (base : Base w) (mask tag : BitVec w) (p : Option Loc)
    (fits : ∀ l ∈ p, l.addr.off < 2 ^ w)
    (hc : clear mask (address base p)) (ht : inside mask tag) :
    get base mask (set base p tag) = (p, tag) := by
  obtain ⟨ptr, value⟩ := split hc ht
  simp only [get, set, ptr, value]
  cases p with
  | none => rfl
  | some l =>
    have h := fits l rfl
    simp only [Option.map_some, address, BitVec.add_comm (base _), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

def low (w k : Nat) := BitVec.ofNat w (2 ^ k - 1)
def high (w k : Nat) := ~~~(low w k)

private theorem low_nat {k : Nat} (h : k ≤ w) : (low w k).toNat = 2 ^ k - 1 := by
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hp := Nat.two_pow_pos k
  rw [low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem high_nat {k : Nat} (h : k ≤ w) : (high w k).toNat = 2 ^ w - 2 ^ k := by
  rw [high, BitVec.toNat_not, low_nat h]
  have hp := Nat.two_pow_pos k
  omega

theorem clear_low {k : Nat} (h : k ≤ w) (x : BitVec w) :
    clear (low w k) x ↔ x.toNat % 2 ^ k = 0 := by
  unfold clear
  rw [← BitVec.toNat_inj, BitVec.toNat_and, low_nat h, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem inside_low {k : Nat} (h : k ≤ w) (x : BitVec w) :
    inside (low w k) x ↔ x.toNat < 2 ^ k := by
  unfold inside
  rw [← BitVec.toNat_inj, BitVec.toNat_and, low_nat h, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_iff_lt (Nat.ne_of_gt (Nat.two_pow_pos k))]

theorem clear_high {k : Nat} (h : k ≤ w) (x : BitVec w) :
    clear (high w k) x ↔ x.toNat < 2 ^ k := by
  rw [high, complement, BitVec.not_not, inside_low h]

theorem inside_high {k : Nat} (h : k ≤ w) (x : BitVec w) :
    inside (high w k) x ↔ x.toNat % 2 ^ k = 0 := by
  rw [high, ← complement, clear_low h]

-- The same numeric address for two blocks and for two cells. The
-- address wraps round the end of the word when the offset is added.
private def roundTrip (base : Base 64) (mask tag : BitVec 64) (p : Option Loc) : Bool :=
  get base mask (set base p tag) == (p, tag)

#guard roundTrip (fun _ => 0xfffffffffffffff8) (low 64 3) 5 (some ⟨⟨7, 16⟩, 3⟩)
#guard roundTrip (fun _ => 0xfffffffffffffff8) (low 64 3) 5 (some ⟨⟨8, 16⟩, 4⟩)
#guard roundTrip (fun _ => 0x1000) (high 64 48) 0x1234000000000000 (some ⟨⟨1, 5⟩, 0⟩)
#guard roundTrip (fun _ => 0) 0x55 0x51 none

end Proverb.Machine.Tagged

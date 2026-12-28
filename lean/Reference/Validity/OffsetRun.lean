import Reference.Validity.ClaimOffset

/-! Reason about a run from an arbitrary byte offset. Containment is
monotone in the part of the run reached. This argument never cancels
the element size, which can be zero. -/
namespace Reference.Validity.OffsetRun
open Proverb.Machine PointerSpace BlockMemory ClaimOffset

variable {M S : Type} (k : Books M S) (stake : S) (l : Loc) (size count : Nat)

-- spec: ptr.offset mem.model
def Run := ∀ m rest, k.accepts m (k.join stake rest) →
  Inside (k.memory m) l.block (size * count)

-- spec: ptr.offset mem.model
theorem element (run : Run k stake l size count) (i : Nat) (low : i < count) :
    Within k stake l size i := by
  rw [required]
  intro m rest h
  obtain ⟨b,found,bound⟩ := (live ..).mp (run m rest h)
  exact ⟨b,found,Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left size low) _) bound⟩

-- spec: ptr.offset
theorem exact_range (positive : 0 < count) :
    Run k stake l size count ↔ ∀ i, i < count → Within k stake l size i := by
  constructor
  · exact element k stake l size count
  · cases count with
    | zero => contradiction
    | succ n =>
      intro h m rest ok
      exact (live ..).mpr ((required ..).mp (h n (Nat.lt_succ_self n)) m rest ok)

-- spec: ptr.offset
theorem in_run {w : Placement} (p : Ptr w) (same : p.val = l)
    {V : Type} (slots : List V) (holds : slots.length = count)
    (run : Run k stake l size slots.length) (i : Nat) (low : i < count) :
    ∃ h, submit k stake p.val size i h = .ok (elem p.val size i,stake) := by
  subst l
  subst count
  exact ⟨.proved (element _ _ _ _ _ run i low),rfl⟩

-- spec: ptr.offset mem.model
theorem past (m : M) (rest : S) (h : k.accepts m (k.join stake rest))
    (i : Nat) (outside : ¬ Inside (k.memory m) (elem l size i).block size) :
    ∀ proof, submit k stake l size i proof = .error () := by
  intro proof
  cases eq : submit k stake l size i proof with
  | error => rfl
  | ok out => exact False.elim (outside ((possible ..).mp ⟨_,out,eq⟩ m rest h))

-- spec: ptr.offset mem.model
theorem no_live (m : M) (rest : S) (h : k.accepts m (k.join stake rest))
    (gone : (k.memory m).live l.block.blk = none) (i : Nat) :
    ¬ Within k stake l size i := by
  intro proof
  obtain ⟨b,found,_⟩ := (required ..).mp proof m rest h
  rw [gone] at found
  contradiction

-- spec: ptr.offset mem.addr types.ptr
theorem placed (w : Placement) (m : Raw.Mem)
    (fits : ∀ n b, m.live n = some b →
      0 < (w n).val ∧ (w n).val + b.size < 2^64)
    (a : BlockAddr) (ok : Inside m a size) : 0 < (place w a).val := by
  obtain ⟨b,found,room⟩ := (live ..).mp ok
  obtain ⟨low,high⟩ := fits _ _ found
  have bound := Nat.le_trans (Nat.le_add_right a.off size) room
  have limit := Nat.lt_of_le_of_lt (Nat.add_le_add_left bound (w a.blk).val) high
  simp only [place,Nat.mod_eq_of_lt limit]
  exact Nat.lt_of_lt_of_le low (Nat.le_add_right _ a.off)

end Reference.Validity.OffsetRun

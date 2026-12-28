import Proverb.Machine.Mem
import Reference.Validity.OffsetRun

/-! An element offset moves within a run. In particular the same
cell is reached on the suffix of a split range and on the original
range. This concerns the full ghost identity as well as the bytes. -/
namespace Reference.Validity.RunPosition
open PointerSpace ClaimOffset

variable (a : Loc) (size k i : Nat)

-- spec: ptr.offset mem.cell.identity
theorem zero : elem a size 0 = a := by simp [elem]

-- spec: ptr.offset mem.cell.identity heap.grants
theorem steps : elem (elem a size k) size i = elem a size (k + i) := by
  simp [elem,Nat.mul_add,Nat.add_assoc]

-- spec: ptr.offset mem.cell.identity
theorem distinct (j : Nat) :
    (elem a size i).cell = (elem a size j).cell ↔ i = j := by
  simp [slots]

/- Typed machine locations use the numerical slot within one region.
   The region stays fixed throughout this projection. -/
-- spec: ptr.offset mem.cell.identity
def localSlot (l : Loc) : Proverb.Machine.Loc := ⟨BlockMemory.raw l.block,l.index⟩

-- spec: ptr.offset mem.cell.identity
theorem machine :
    (elem a size i).region = a.region ∧
      localSlot (elem a size i) = (localSlot a).elem size i := by
  simp [elem,localSlot,BlockMemory.raw,Proverb.Machine.Loc.elem,Nat.mul_comm size i]

-- spec: ptr.offset mem.cell.identity
theorem exact (b : Loc) (same : a.region = b.region) :
    localSlot a = localSlot b ↔ a = b := by
  rcases a with ⟨⟨_,_⟩,_,_⟩
  rcases b with ⟨⟨_,_⟩,_,_⟩
  simp only at same
  cases same
  simp [localSlot,BlockMemory.raw]

variable {M S : Type} (c : Books M S) (stake : S)

-- spec: ptr.offset heap.grants
theorem suffix : Within c stake (elem a size k) size i ↔ Within c stake a size (k+i) := by
  simp only [Within,steps]

-- spec: ptr.offset mem.cell.identity heap.grants
theorem same_result :
    (∃ proof, submit c stake a size (k+i) proof = .ok (elem a size (k+i),stake)) ↔
    ∃ first second, submit c stake a size k first = .ok (elem a size k,stake) ∧
      submit c stake (elem a size k) size i second = .ok (elem a size (k+i),stake) := by
  constructor
  · rintro ⟨proof,ok⟩
    have both := (possible ..).mp ⟨_,_,ok⟩
    have left : Within c stake a size k := by
      rw [required]
      intro m rest holds
      obtain ⟨b,live,room⟩ := (required ..).mp both m rest holds
      exact ⟨b,live,Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left size
        (Nat.succ_le_succ (Nat.le_add_right k i))) _) room⟩
    exact ⟨.proved left,.proved ((suffix ..).mpr both),rfl,by simp [submit,steps,Equivalence.Body.diagnostic]⟩
  · rintro ⟨_,_,_,ok⟩
    exact ⟨.proved ((suffix ..).mp ((possible ..).mp ⟨_,_,ok⟩)),rfl⟩

end Reference.Validity.RunPosition

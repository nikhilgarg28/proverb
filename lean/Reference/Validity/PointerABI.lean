import Reference.Validity.ArrayLayout
import Reference.Validity.PointerOrder
import Reference.Validity.BlockMemory

/-! A physical representation obligation on a target, never a new
source check. The target supplies its C pointer size and alignment.
An address that does not fit is an invalid placement, not a value
the implementation is free to truncate. -/
namespace Reference.Validity.PointerABI
open PointerSpace ArrayLayout

-- spec: types.ptr mach.value.size
structure Target where
  bytes : Nat
  align : Nat
  positive : 0 < bytes

-- spec: types.ptr mach.value.size
def layout (t : Target) (_pointee : Nat) (_nullable : Bool) : Layout :=
  ⟨t.bytes,t.align⟩

-- spec: types.ptr mach.value.size
theorem single (t : Target) (pointee : Nat) :
    layout t pointee true = layout t pointee false ∧
    (layout t pointee true).bytes = t.bytes ∧ (layout t pointee true).align = t.align :=
  ⟨rfl,rfl,rfl⟩

-- spec: types.ptr mem.model
abbrev Image (t : Target) := Fin (2^(8*t.bytes))

variable (t : Target) {w : Placement}

-- spec: types.ptr mem.model
def encode (q : Option (Ptr w)) : Except Unit (Image t) :=
  if h : (bits q).val < 2^(8*t.bytes) then .ok ⟨(bits q).val,h⟩ else .error ()

-- spec: types.ptr mem.model
def Represents (q : Option (Ptr w)) (x : Image t) : Prop :=
  match q with
  | none => x.val = 0
  | some p => x.val = (place w p.val.block).val ∧ 0 < x.val

-- spec: types.ptr mem.model
theorem encoded (q : Option (Ptr w)) (x : Image t) :
    encode t q = .ok x ↔ Represents t q x := by
  have exactWord : Represents t q x ↔ x.val = (bits q).val := by
    cases q with
    | none => rfl
    | some p =>
      exact ⟨fun h => h.1,fun h => ⟨h,h.symm ▸ p.property⟩⟩
  rw [exactWord]
  unfold encode
  split
  · rw [Except.ok.injEq,Fin.ext_iff]; exact eq_comm
  · rename_i bad
    exact iff_of_false (fun h => nomatch h) (fun h => bad (h ▸ x.isLt))

-- spec: types.ptr mem.model
def stage (w : Placement) : Stage (Option (Ptr w)) (Image t) Unit :=
  Stage.ofDecision (encode t) (Represents t) (encoded t)

-- spec: types.ptr mem.model
theorem fits (q : Option (Ptr w)) :
    (∃ x, encode t q = .ok x) ↔ (bits q).val < 2^(8*t.bytes) := by
  unfold encode
  split
  · rename_i h; exact iff_of_true ⟨_,rfl⟩ h
  · rename_i h; exact iff_of_false (by rintro ⟨_,bad⟩; contradiction) h

-- spec: types.ptr mem.model
theorem nullable (q : Option (Ptr w)) (x : Image t) (ok : encode t q = .ok x) :
    (x.val = 0 ↔ q = none) ∧ (x.val = 0 ↔ BlockMemory.ofPointer q = none) := by
  have h := (encoded ..).mp ok
  rw [(BlockMemory.null _).1]
  cases q with
  | none => exact ⟨iff_of_true h rfl,iff_of_true h rfl⟩
  | some p =>
    have nz : x.val ≠ 0 := Nat.ne_of_gt h.2
    simp [nz]

-- spec: types.ptr mem.addr
theorem native (width : t.bytes = 8) (q : Option (Ptr w)) :
    ∃ x, encode t q = .ok x ∧ x.val = (bits q).val := by
  have small : (bits q).val < 2^(8*t.bytes) := by rw [width]; exact (bits q).isLt
  exact ⟨⟨_,small⟩,by simp [encode,small],rfl⟩

end Reference.Validity.PointerABI

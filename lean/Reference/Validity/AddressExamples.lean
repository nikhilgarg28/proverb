import Reference.Validity.CoreAddress
import Reference.Validity.OffsetRun
import Reference.Validity.PointerIdentity

/-! The source premise for a name in a contract and the pointer
projection of the slice-loop fixture. An address supplied to a register
carries no read authority. The loop's borrow supplies it separately. -/
namespace Reference.Validity.AddressExamples
open PointerSpace BlockMemory CoreAddress

-- spec: asm.mem.address core.rval.addr
inductive Root where
  | byValue | shared | exclusive | staticName | other

-- spec: asm.mem.address core.rval.addr
def signature {w : Placement} (p : Ptr w) : Root → Source w
  | .shared | .exclusive | .staticName => .named p
  | .byValue | .other => .unavailable

variable {w : Placement} (p : Ptr w)

-- spec: asm.mem.address core.rval.addr
theorem named (r : Root) : term (signature p r) = some (.pointer p) ↔
    r = .shared ∨ r = .exclusive ∨ r = .staticName := by
  cases r <;> simp [signature,term]

-- spec: asm.mem.address core.rval.addr
theorem by_value :
    term (signature p .byValue) = none ∧
    lower .input (signature p .byValue) = .error () := ⟨rfl,rfl⟩

-- spec: core.rval.addr types.ptr
theorem entered {S : Type} (s : S) (regs : Registers) (n : Nat) :
    (pipeline s regs n w .input).check (.named p) =
      .ok (assign regs n (addr w p.val),s) := rfl

-- spec: core.rval.addr types.ptr mem.model ptr.offset
theorem slice (m : Proverb.Machine.Raw.Mem) (count i : Nat) (low : i < count)
    (room : Inside m p.val.block (8 * count))
    (fits : (addr w p.val).val + 8 * count < 2^64)
    (lent : List Loc) (all : ∀ j, j < count → elem p.val 8 j ∈ lent)
    (regs : Registers) (n : Nat) :
    ∃ out, (pipeline lent regs n w .input).check (.named p) = .ok out ∧
      out.1 n = some (addr w p.val) ∧
      (addr w (elem p.val 8 i)).val = (addr w p.val).val + 8 * i ∧
      Inside m (elem p.val 8 i).block 8 ∧
      PointerIdentity.access out.2 (elem p.val 8 i) = .ok (elem p.val 8 i) := by
  refine ⟨_,entered p lent regs n,by simp [assign],?_,?_,?_⟩
  · have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt low))
      (addr w p.val).val
    rw [element,Nat.mul_comm i,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits)]
  · obtain ⟨b,liveB,limit⟩ := (live ..).mp room
    have h := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 low) _) limit
    exact (live ..).mpr ⟨b,liveB,by simpa only [elem,Nat.mul_succ,← Nat.add_assoc] using h⟩
  · exact (PointerIdentity.exact_right ..).mpr ⟨all i low,rfl⟩

-- spec: core.rval.addr types.ptr
theorem no_loan (regs : Registers) (n : Nat) (i : Nat) :
    ∃ out, (pipeline ([] : List Loc) regs n w .input).check (.named p) = .ok out ∧
      PointerIdentity.access out.2 (elem p.val 8 i) = .error () :=
  ⟨_,entered ..,rfl⟩

end Reference.Validity.AddressExamples

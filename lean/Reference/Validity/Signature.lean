import Reference.Validity.Primitive

/-! The mode and argument checks on concrete integer and character
signatures. Here we study the candidate signature before checking the
proposition on each proof parameter and before checking the declaration
has no body. The verdict is that of the executable signature checker. -/
namespace Reference.Validity.Signature
open Proverb.CoreSpec
open Reference.Validity.Integer

-- spec: core.check.prim
def Permits (op : ArithOp) (mode : OpMode) : Prop :=
  match op with
  | .div | .rem => mode = .proved
  | .and | .or | .xor | .shr => mode = .wrapping
  | .add | .sub | .mul | .shl => True

-- spec: core.check.prim
def Count : OpMode → Nat
  | .proved => 1
  | .wrapping | .overflowing => 0

-- spec: core.check.prim
def Header (f : FnSig Kernel.KTm Kernel.KTy) (count : Nat) : Prop :=
  f.erased = false ∧ f.generic = [] ∧ f.gives = [] ∧ f.typeParams = [] ∧
    f.needs.length = count

-- spec: core.check.prim
def Right (op : ArithOp) (w d : Nat) (s t z u : Bool) : Prop :=
  match op with
  | .shl | .shr => t = false
  | _ => w = d ∧ s = t ∧ z = u

variable (f : FnSig Kernel.KTm Kernel.KTy)
    (phantom : Kernel.Ty → Bool) (staticMut : Kernel.Ty → Option Kernel.Ty)
    {a b : String} {w d : Nat} {s t z u : Bool} {p q : Mode}

/-- This includes bad passing modes, wrong proof counts and unexpected
generic or return contracts. Both scalar types and the result are fixed
by the stated signature shape. -/
-- spec: core.check.prim
theorem cast (m : OpMode)
    (params : f.params = [(a, p, .int w s z)]) (ret : f.ret = .owned (destination d t u m)) :
    intrinsicOk (.convert m) f phantom staticMut = true ↔
      Header f (Count m) ∧ p = .val := by
  cases h : f.typeParams <;> cases m <;>
    simp [intrinsicOk, params, ret, destination, CTy.intOf?, Header, h, Count] <;> simp only [and_assoc, and_comm, and_left_comm]

-- spec: core.check.prim
theorem negation (m : OpMode)
    (params : f.params = [(a, p, .int w s z)]) (ret : f.ret = .owned (destination w s z m)) :
    intrinsicOk (.neg m) f phantom staticMut = true ↔
      Header f (Count m) ∧ p = .val ∧ s = true := by
  cases h : f.typeParams <;> cases m <;>
    simp [intrinsicOk, params, ret, destination, CTy.intOf?, sameScalar, Header, h, Count] <;> simp only [and_assoc, and_comm, and_left_comm]

-- spec: core.check.prim
theorem from_char (params : f.params = [(a, p, .char)]) (ret : f.ret = .owned (.int 32 false false)) :
    intrinsicOk .charCode f phantom staticMut = true ↔ Header f 0 ∧ p = .val := by
  cases h : f.typeParams <;> simp [intrinsicOk, params, ret, Header, h] <;> simp only [and_assoc, and_comm, and_left_comm]

-- spec: core.check.prim
theorem to_char (params : f.params = [(a, p, .int 32 false false)]) (ret : f.ret = .owned .char) :
    intrinsicOk .charFrom f phantom staticMut = true ↔ Header f 1 ∧ p = .val := by
  cases h : f.typeParams <;> simp [intrinsicOk, params, ret, Header, h] <;> simp only [and_assoc, and_comm, and_left_comm]

-- spec: core.check.prim
theorem binary (op : ArithOp) (m : OpMode)
    (params : f.params = [(a, p, .int w s z), (b, q, .int d t u)])
    (ret : f.ret = .owned (destination w s z m)) :
    intrinsicOk (.arith op m) f phantom staticMut = true ↔
      Header f (Count m) ∧ p = .val ∧ q = .val ∧
        Right op w d s t z u ∧ Permits op m := by
  cases h : f.typeParams <;> cases m <;>
    simp [intrinsicOk, params, ret, destination, CTy.intOf?, sameScalar, Header, h, Count] <;>
    cases op <;> simp [Right, Permits, and_assoc, and_comm, and_left_comm]

end Reference.Validity.Signature

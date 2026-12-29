import Reference.Validity.Character
import Reference.Validity.CopyDepth
import Reference.Validity.ViewDecode

/-! A character is represented by its code point. Its four storage
bytes are independent of the width of its UTF-8 spelling. The order
of the four significance digits below is not a target endianness. -/
namespace Reference.Validity.ViewScalar
open Character

-- spec: text.char text.str.valid
theorem scalar (n : Nat) : n.isValidChar ↔ Scalar n := by
  unfold Nat.isValidChar Scalar
  constructor
  · rintro (lo | ⟨hi,fit⟩)
    · exact ⟨Nat.le_trans (Nat.le_of_lt lo) (by decide),
        fun ⟨l,_⟩ => Nat.not_lt_of_ge l lo⟩
    · exact ⟨Nat.le_of_lt_succ fit,fun ⟨_,u⟩ => Nat.not_lt_of_ge u hi⟩
  · rintro ⟨fit,legal⟩
    rcases Nat.lt_or_ge n 55296 with low|high
    · exact .inl low
    · exact .inr ⟨Nat.lt_of_not_ge (fun u => legal ⟨high,u⟩),Nat.lt_succ_of_le fit⟩

-- spec: text.char text.str.valid
theorem all (c : Char) : Scalar c.toNat := (scalar _).mp c.valid

-- spec: text.char text.str.valid
theorem exactly (n : Nat) : (∃ c : Char, c.toNat = n) ↔ Scalar n := by
  constructor
  · rintro ⟨c,rfl⟩; exact all c
  · exact fun h => ⟨Char.ofNatAux n ((scalar _).mpr h),rfl⟩

-- spec: text.char text.str.valid
theorem encoding (xs : List UInt8) :
    ViewDecode.test xs = true ↔
      ∃ cs : List Char, (∀ c ∈ cs, Scalar c.toNat) ∧ ViewDecode.encode cs = xs := by
  rw [ViewDecode.exact_test]
  exact ⟨fun ⟨cs,e⟩ => ⟨cs,fun c _ => all c,e⟩,fun ⟨cs,_,e⟩ => ⟨cs,e⟩⟩

-- spec: text.char
def code (c : Char) : UInt32 := c.val

-- spec: text.char
theorem model (c : Char) :
    (code c).toNat = c.toNat ∧ c.toNat < 2^32 ∧ Scalar c.toNat :=
  ⟨rfl,c.val.toNat_lt,all c⟩

-- spec: text.char
inductive Evidence (n : Nat) where
  | missing
  | proof (p : Scalar n)

-- spec: text.char
def construct (n : Nat) : Evidence n → Except Unit Char
  | .missing => .error ()
  | .proof p => .ok (Char.ofNatAux n ((scalar _).mpr p))

-- spec: text.char
theorem constructed (n : Nat) (e : Evidence n) (c : Char) :
    construct n e = .ok c ↔ (∃ p, e = .proof p) ∧ c.toNat = n := by
  cases e with
  | missing => simp [construct]
  | proof h =>
    constructor
    · intro a; cases a; exact ⟨⟨_,rfl⟩,rfl⟩
    · rintro ⟨_,eq⟩
      apply congrArg Except.ok
      exact Char.ext (UInt32.toNat_inj.mp eq.symm)

-- spec: text.char
def stage (n : Nat) : Stage (Evidence n) Char Unit :=
  Stage.ofDecision (construct n) (fun e c => (∃ p, e = .proof p) ∧ c.toNat = n)
    (constructed n)

-- spec: text.char
theorem both (c : Char) :
    construct (code c).toNat (.proof (all c)) = .ok c ∧
    construct (code c).toNat .missing = .error () :=
  ⟨(constructed ..).mpr ⟨⟨_,rfl⟩,rfl⟩,rfl⟩

-- spec: text.char
def digits (c : Char) : List UInt8 :=
  [UInt8.ofNat c.toNat,UInt8.ofNat (c.toNat / 256),
   UInt8.ofNat (c.toNat / 65536),UInt8.ofNat (c.toNat / 16777216)]

-- spec: text.char
def number : List UInt8 → Nat
  | [a,b,c,d] => a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat
  | _ => 0

-- spec: text.char
theorem storage (c : Char) :
    CopyDepth.Atomic .char ∧ (digits c).length = 4 ∧ number (digits c) = c.toNat := by
  refine ⟨.character,rfl,?_⟩
  have b := (model c).2.1
  simp only [digits,number,UInt8.toNat_ofNat']
  omega

end Reference.Validity.ViewScalar

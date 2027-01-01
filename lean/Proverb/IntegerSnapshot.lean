import Proverb.IntegerModel

namespace Proverb.IntegerSnapshot

/-- A snapshot retains the source integer's bound in its logical type. The
mathematical model is an unbounded Nat or Int after projection. A target gets
concrete types by supplying its selected pointer width here. -/
def Unsigned (width : Nat) := Fin (IntegerModel.pow2 width)

/-- The dependent pair used by the Core proof kernel for an unsigned
snapshot. Its second field describes the first field at the selected width. -/
def UnsignedCertificate (width : Nat) :=
  PSigma fun value : Nat => value ≤ IntegerModel.pow2 width - 1

/-- Equality of the data determines a snapshot with a proof-valued
second field. Transport works for any bound, including signed ranges. -/
theorem sameCertificate {α : Type} {fits : α → Prop} (x y : PSigma fits)
    (h : x.fst = y.fst) : x = y :=
  Eq.rec (motive := fun v _ => ∀ p : fits v, x = ⟨v, p⟩)
    (fun _ => rfl) h y.snd

def toCertificate (s : Unsigned width) : UnsignedCertificate width :=
  ⟨s.val, Nat.le_sub_one_of_lt s.isLt⟩

def fromCertificate (p : UnsignedCertificate width) : Unsigned width :=
  ⟨p.fst, (Nat.le_sub_one_iff_lt (Nat.two_pow_pos width)).mp p.snd⟩

theorem from_toCertificate (s : Unsigned width) : fromCertificate (toCertificate s) = s := rfl
theorem to_fromCertificate (p : UnsignedCertificate width) : toCertificate (fromCertificate p) = p := rfl

def signedLimit (width : Nat) : Int := Int.ofNat (IntegerModel.pow2 (width - 1))

def FitsSigned (width : Nat) (value : Int) : Prop :=
  -signedLimit width ≤ value ∧ value < signedLimit width

def Signed (width : Nat) := {value : Int // FitsSigned width value}

/-- Both Int constructors store a natural less than the signed half-range.
For a negative value the constructor stores its absolute value minus one. -/
def constructorMagnitude : Int → Nat
  | .ofNat n => n
  | .negSucc n => n

def SignedCertificate (width : Nat) :=
  PSigma fun value : Int => constructorMagnitude value ≤ IntegerModel.pow2 (width - 1) - 1

theorem constructorMagnitude_fits (width : Nat) (value : Int) :
    constructorMagnitude value ≤ IntegerModel.pow2 (width - 1) - 1 ↔ FitsSigned width value := by
  have positive : 0 < IntegerModel.pow2 (width - 1) := Nat.two_pow_pos _
  unfold FitsSigned signedLimit
  generalize IntegerModel.pow2 (width - 1) = limit at *
  cases value <;> simp [constructorMagnitude, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

def signedToCertificate (s : Signed width) : SignedCertificate width :=
  ⟨s.val, (constructorMagnitude_fits width s.val).mpr s.property⟩

def signedFromCertificate (p : SignedCertificate width) : Signed width :=
  ⟨p.fst, (constructorMagnitude_fits width p.fst).mp p.snd⟩

theorem signedFromTo (s : Signed width) : signedFromCertificate (signedToCertificate s) = s := rfl
theorem signedToFrom (p : SignedCertificate width) :
    signedToCertificate (signedFromCertificate p) = p := rfl

def packUnsigned (value : Nat) (fits : value < IntegerModel.pow2 width) : Unsigned width :=
  ⟨value, fits⟩

def packSigned (value : Int) (fits : FitsSigned width value) : Signed width :=
  ⟨value, fits⟩

def unsignedValue (snapshot : Unsigned width) : Nat := snapshot.val

def signedValue (snapshot : Signed width) : Int := snapshot.val

theorem unsignedBound (snapshot : Unsigned width) : unsignedValue snapshot < IntegerModel.pow2 width :=
  snapshot.isLt

theorem signedBound (snapshot : Signed width) : FitsSigned width (signedValue snapshot) :=
  snapshot.property

theorem signedModelFits (snapshot : Signed width) :
    IntegerModel.fits width true (signedValue snapshot) = true := by
  simpa [IntegerModel.fits, FitsSigned, signedLimit] using signedBound snapshot

end Proverb.IntegerSnapshot

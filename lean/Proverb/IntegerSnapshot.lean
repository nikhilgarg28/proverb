import Proverb.IntegerModel

namespace Proverb.IntegerSnapshot

/-- A snapshot retains the source integer's bound in its logical type. The
mathematical model is an unbounded Nat or Int after projection. A target gets
concrete types by supplying its selected pointer width here. -/
def Unsigned (width : Nat) := Fin (IntegerModel.pow2 width)

def signedLimit (width : Nat) : Int := Int.ofNat (IntegerModel.pow2 (width - 1))

def FitsSigned (width : Nat) (value : Int) : Prop :=
  -signedLimit width ≤ value ∧ value < signedLimit width

def Signed (width : Nat) := {value : Int // FitsSigned width value}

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

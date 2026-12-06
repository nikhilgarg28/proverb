import Proverb.IntegerSnapshot

open Proverb.IntegerSnapshot

example : unsignedValue (packUnsigned (width := 32) (2^32-1) (by decide)) = 2^32-1 := rfl
example : unsignedValue (packUnsigned (width := 64) (2^32) (by decide)) = 2^32 := rfl
example : unsignedValue (packUnsigned (width := 128) (2^128-1) (by decide)) = 2^128-1 := rfl
example : Unsigned 64 := by
  fail_if_success
    have bad : Unsigned 32 := packUnsigned (2^32) (by decide)
  fail_if_success
    have bad : Unsigned 64 := packUnsigned (2^64) (by decide)
  exact packUnsigned 0 (by decide)

example : signedValue (packSigned (width := 32) (-2147483648) (by unfold FitsSigned signedLimit; decide)) = -2147483648 := rfl
example : signedValue (packSigned (width := 64) (-2147483649) (by unfold FitsSigned signedLimit; decide)) = -2147483649 := rfl
example : Signed 64 := by
  fail_if_success
    have bad : Signed 32 := packSigned (-2147483649) (by unfold FitsSigned signedLimit; decide)
  fail_if_success
    have bad : Signed 64 := packSigned (2^63) (by unfold FitsSigned signedLimit; decide)
  exact packSigned 0 (by unfold FitsSigned signedLimit; decide)

example (x : Unsigned 32) : unsignedValue x < 2^32 := unsignedBound x
example (x : Signed 64) : -signedLimit 64 ≤ signedValue x := (signedBound x).1
example (x : Int) (p q : FitsSigned 32 x) : packSigned x p = packSigned x q := rfl

private def packetModelField : Bool → Type
  | false => PUnit
  | true => Nat

private def packetSnapshotField : Bool → Type
  | false => PUnit
  | true => Unsigned 8

private def packetFits : PSigma packetModelField → Prop
  | ⟨false, _⟩ => True
  | ⟨true, byte⟩ => (show Nat from byte) < Proverb.IntegerModel.pow2 8

private def capturePacket (packet : PSigma packetModelField) (fits : packetFits packet) :
    PSigma packetSnapshotField :=
  match packet with
  | ⟨false, value⟩ => ⟨false, value⟩
  | ⟨true, byte⟩ => ⟨true, packUnsigned byte fits⟩

example (packet : PSigma packetModelField) (fits : packetFits packet) :
    (capturePacket packet fits).1 = packet.1 := by
  cases packet with
  | mk tag value => cases tag <;> rfl

example (byte : Nat) (fits : packetFits ⟨true, byte⟩) :
    unsignedValue (capturePacket ⟨true, byte⟩ fits).2 = byte := rfl

example (byte : Nat) (_tooWeak : byte ≤ Proverb.IntegerModel.pow2 8) (fits : packetFits ⟨true, byte⟩) :
    PSigma packetSnapshotField := by
  fail_if_success exact capturePacket ⟨true, byte⟩ _tooWeak
  exact capturePacket ⟨true, byte⟩ fits

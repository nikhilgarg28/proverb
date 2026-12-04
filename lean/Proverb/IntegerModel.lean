/-
Mathematical integer contracts for RFC 0005. These definitions do not add
trusted runtime functions or select generic-core intrinsic dispatch. Widths
are explicit parameters: source size types must already be resolved.
-/
import Std

namespace Proverb.IntegerModel

def pow2 (w : Nat) : Nat := 2^w
/-- Logical Int is unbounded and division/remainder are total and truncating. -/
def div (a b : Int) : Int := Int.tdiv a b
def rem (a b : Int) : Int := Int.tmod a b
/-- Internal Euclidean normalization, distinct from logical `%`. -/
def bits (w : Nat) (a : Int) : Nat := (Int.emod a (Int.ofNat (pow2 w))).toNat
def value (w : Nat) (signed : Bool) (a : Nat) : Int :=
  let a := a % pow2 w
  if signed && a >= pow2 (w-1) then Int.ofNat a - Int.ofNat (pow2 w) else Int.ofNat a
def fits (w : Nat) (signed : Bool) (a : Int) : Bool :=
  if signed then -Int.ofNat (pow2 (w-1)) <= a && a < Int.ofNat (pow2 (w-1))
  else 0 <= a && a < Int.ofNat (pow2 w)
def runtimeDivisor (w : Nat) (signed : Bool) (a b : Int) : Bool :=
  b != 0 && !(signed && a == -Int.ofNat (pow2 (w-1)) && b == -1)
def truncate (dest : Nat) (signed : Bool) (a : Int) : Int := value dest signed (bits dest a)
def left (w : Nat) (signed : Bool) (a : Int) (n : Nat) : Int :=
  value w signed (bits w a * pow2 n)
def right (w : Nat) (signed : Bool) (a : Int) (n : Nat) : Int :=
  if signed then Int.ediv (value w true (bits w a)) (Int.ofNat (pow2 n))
  else Int.ofNat (bits w a / pow2 n)
def checkedShift (f : Nat → Bool → Int → Nat → Int) (w : Nat) (signed : Bool) (a : Int) (n : Nat) : Option Int :=
  if n < w then some (f w signed a n) else none
def wrappingShift (f : Nat → Bool → Int → Nat → Int) (w : Nat) (signed : Bool) (a : Int) (n : Nat) : Int := f w signed a (n % w)
def overflowingShift (f : Nat → Bool → Int → Nat → Int) (w : Nat) (signed : Bool) (a : Int) (n : Nat) : Int × Bool :=
  (wrappingShift f w signed a n, n >= w)
def bit (a i : Nat) : Bool := a / pow2 i % 2 == 1
def countOnes (w : Nat) (a : Int) : Nat := ((List.range w).filter (bit (bits w a))).length
def countZeros (w : Nat) (a : Int) : Nat := w - countOnes w a
def trailingZeros (w : Nat) (a : Int) : Nat := ((List.range w).find? (bit (bits w a))).getD w
def leadingZeros (w : Nat) (a : Int) : Nat := ((List.range w).find? fun i => bit (bits w a) (w-1-i)).getD w
/-- All counts are reduced before forming either shift; zero is explicit. -/
def rotateLeft (w : Nat) (signed : Bool) (a : Int) (count : Nat) : Int :=
  let n := count % w
  let a := bits w a
  if n == 0 then value w signed a
  else value w signed (a * pow2 n + a / pow2 (w-n))
def rotateRight (w : Nat) (signed : Bool) (a : Int) (count : Nat) : Int :=
  rotateLeft w signed a ((w - count % w) % w)
def toLE (w : Nat) (a : Int) : List Nat := (List.range (w/8)).map fun i => bits w a / pow2 (8*i) % 256
def toBE (w : Nat) (a : Int) : List Nat := (toLE w a).reverse
def fromLE (w : Nat) (signed : Bool) (bytes : List Nat) : Int :=
  value w signed ((bytes.zipIdx.map fun (b, i) => b * pow2 (8*i)).foldl (· + ·) 0)
def fromBE (w : Nat) (signed : Bool) (bytes : List Nat) : Int := fromLE w signed bytes.reverse
def swapBytes (w : Nat) (signed : Bool) (a : Int) : Int := fromBE w signed (toLE w a)
def toNative (little : Bool) (w : Nat) (a : Int) : List Nat := if little then toLE w a else toBE w a
def fromNative (little : Bool) (w : Nat) (signed : Bool) (a : List Nat) : Int := if little then fromLE w signed a else fromBE w signed a

/-- Fixed edges chosen to distinguish truncating division, Euclidean
normalization and arithmetic right shift. -/
def edgeTests : Bool :=
  div (-7) 3 == -2 && rem (-7) 3 == -1 && div 7 (-3) == -2 && rem 7 (-3) == 1 &&
  div (-7) 0 == 0 && rem (-7) 0 == -7 &&
  !(runtimeDivisor 8 true (-128) (-1)) && rem (-128) (-1) == 0 &&
  truncate 16 false (-1) == 65535 && truncate 16 true (-1) == -1 &&
  truncate 8 true (-129) == 127 &&
  right 8 true (-3) 1 == -2 && div (-3) 2 == -1 &&
  checkedShift left 8 false 128 1 == some 0 && checkedShift left 8 false 1 8 == none &&
  overflowingShift left 8 false 128 1 == (0, false) && overflowingShift left 8 false 1 8 == (1, true) &&
  toLE 32 16909060 == [4,3,2,1] && toBE 32 16909060 == [1,2,3,4]

/-- Each admitted concrete width, signedness and representative count.
Includes zero and max-u32 counts, all integer-pair truncation edges and
both target byte orders. This is executable regression evidence, not a
proof of the full compiler pipeline. -/
def matrixTests : Bool := [8,16,32,64,128].all fun w =>
  [false,true].all fun signed =>
    [0,1,-1,Int.ofNat (pow2 (w-1)),Int.ofNat (pow2 w - 1)].all fun a =>
      let canonical := truncate w signed a
      let normalized := bits w a
      leadingZeros w 0 == w && trailingZeros w 0 == w &&
      countOnes w a + countZeros w a == w &&
      fromLE w signed (toLE w a) == canonical && fromBE w signed (toBE w a) == canonical &&
      fromNative true w signed (toNative true w a) == canonical && fromNative false w signed (toNative false w a) == canonical &&
      swapBytes w signed (swapBytes w signed a) == canonical &&
      [0,1,w-1,w,w+1,4294967295].all (fun n =>
        bits w (rotateLeft w signed a n) == bits w (rotateLeft w signed a (n%w)) &&
        rotateRight w signed (rotateLeft w signed a n) n == canonical &&
        bits w (wrappingShift left w signed a n) == normalized * pow2 (n%w) % pow2 w) &&
      [8,16,32,64,128].all fun dest =>
        bits dest (truncate dest false canonical) == bits dest canonical &&
        bits dest (truncate dest true canonical) == bits dest canonical

example : edgeTests = true := by decide
-- The wider matrix is executed by the litmus runner, without a new axiom.

end Proverb.IntegerModel

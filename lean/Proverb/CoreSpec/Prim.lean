import Proverb.CoreSpec.Syntax

/-!
# Primitive operations

What a primitive operation computes (`core.check.prim`), on integers as
mathematical values: the run of chapter 13 Core (`CoreSpec.Run`) and the run
of the erased IR (`CoreSpec.IRRun`) both use it, and the compiled program is
compared with them (`cargo xtask diff-run --core`).

An operation computes its exact result, then its mode meets a result its
type cannot represent (issues/ir-primitive-modes.md):

* checked: the program aborts (the IR's checked operations; chapter 13
  has none, RFC 0003);
* wrapping: the result is taken modulo `2^width` into the type's range;
* proved: Core holds a proof that the result fits, so a result that does not
  fit is undefined behaviour;
* flag: not the result but a `bool`, whether it does not fit. A chapter 13
  overflowing operation is the pair of its wrapping and its flag operation.

Division and remainder round toward zero. A zero divisor aborts unless the
operation is proved, where it is undefined. `MIN / -1` is out of range like
any other result, and `MIN % -1` is `0`. Bitwise operations act on the two's
complement bits of the width. `a << n` is `a * 2^n` and `a >> n` is
`floor(a / 2^n)`, which always fits; a negative count aborts unless the
operation is proved, where it is undefined (the owner's decision of
2026-12-09: the mathematical meaning, as for `+` and `*`).
-/
namespace Proverb.CoreSpec.Prim

/-- How an operation meets a result its type cannot represent: the IR's
modes. -/
inductive Mode where
  | checked | proved | wrapping | flag
  deriving Repr, DecidableEq, Inhabited, BEq

def Mode.name : Mode → String
  | .checked => "checked" | .proved => "proved" | .wrapping => "wrapping" | .flag => "flag"

/-- A chapter 13 mode as the IR's; an overflowing operation is two, its
wrapping one and its flag (`flag` chooses). -/
def _root_.Proverb.CoreSpec.OpMode.mode (flag : Bool) : OpMode → Mode
  | .proved => .proved
  | .wrapping => .wrapping
  | .overflowing => if flag then .flag else .wrapping

/-- What a primitive operation gives. -/
inductive Result where
  | int (v : Int)
  | bool (b : Bool)
  | abort
  /-- Undefined behaviour, or an operation this model does not run. -/
  | undefined (why : String)
  deriving Inhabited, Repr, BEq

/-- Whether `v` is a value of the integer type of `width` bits. -/
-- spec: core.check.prim ops.split
def fits (width : Nat) (signed : Bool) (v : Int) : Bool :=
  if signed then -(2 ^ (width - 1) : Int) ≤ v && v < 2 ^ (width - 1)
  else 0 ≤ v && v < 2 ^ width

/-- The value of the type congruent to `v` modulo `2^width`. -/
-- spec: core.check.prim ops.int.convert ops.int.variants
def wrap (width : Nat) (signed : Bool) (v : Int) : Int :=
  let m : Int := 2 ^ width
  let r := v % m
  if signed && r ≥ 2 ^ (width - 1) then r - m else r

/-- The exact result `v`, met by the mode. -/
-- spec: core.check.prim ops.split ops.int.variants
def byMode (mode : Mode) (width : Nat) (signed : Bool) (v : Int) : Result :=
  if mode == .flag then .bool !(fits width signed v)
  else if fits width signed v then .int v
  else match mode with
    | .checked => .abort
    | .wrapping | .flag => .int (wrap width signed v)
    | .proved => .undefined "a proved operation whose result does not fit"

/-- The unsigned bits of `v` at a width. -/
def bits (width : Nat) (v : Int) : Nat := (v % (2 ^ width : Int)).toNat

-- spec: core.check.prim ops.int.div ops.int.bits ops.split
def arith (op : ArithOp) (mode : Mode) (width : Nat) (signed : Bool) (a b : Int) : Result :=
  let bitwise (f : Nat → Nat → Nat) : Result :=
    .int (wrap width signed (f (bits width a) (bits width b)))
  match op with
  | .add => byMode mode width signed (a + b)
  | .sub => byMode mode width signed (a - b)
  | .mul => byMode mode width signed (a * b)
  | .div | .rem =>
    if b == 0 then
      if mode == .proved then .undefined "a proved division by zero" else .abort
    else byMode mode width signed (if op == .div then a.tdiv b else a.tmod b)
  | .and => bitwise Nat.land
  | .or => bitwise Nat.lor
  | .xor => bitwise Nat.xor
  | .shl | .shr =>
    if b < 0 then
      if mode == .proved then .undefined "a proved shift by a negative count" else .abort
    else
      -- Past the widest type every count shifts alike; clamping keeps
      -- `2^b` small.
      let p : Int := 2 ^ (min b.toNat 256)
      if op == .shl then byMode mode width signed (a * p)
      -- Floor division, which `/` on `Int` is for a positive divisor.
      else .int (a / p)

-- spec: core.check.prim
def cmp (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

/-- `!a` on an integer: the complement of its bits. -/
def not (width : Nat) (signed : Bool) (a : Int) : Int :=
  wrap width signed (-a - 1)

-- spec: core.check.prim ops.int.variants
def neg (mode : Mode) (width : Nat) (signed : Bool) (a : Int) : Result :=
  byMode mode width signed (-a)

/-- A conversion to the integer type of `width` bits: the same value. -/
-- spec: core.check.prim ops.int.convert
def convert (mode : Mode) (width : Nat) (signed : Bool) (a : Int) : Result :=
  byMode mode width signed a

/-- The number of one bits of `u` below bit `w`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, u => u % 2 + popcount w (u / 2)

/-- The number of zero bits above the highest one bit of `u`, in `w` bits. -/
def leadingZeros (w u : Nat) : Nat := w - Nat.log2 u - (if u == 0 then 0 else 1)

/-- The number of zero bits below the lowest one bit of `u`, in `w` bits:
`w` for zero. -/
def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | w + 1, u => if u % 2 == 1 then 0 else 1 + trailingZeros w (u / 2)

/-- A total operation on the `width`-bit representation of `a`
(`ops.int.bit-methods`, `ops.int.rotate`); `n` is a rotation's count. -/
def bitsOp (op : BitsOp) (width : Nat) (signed : Bool) (a n : Int) : Int :=
  let u := bits width a
  let rotl (k : Nat) : Int := wrap width signed ((u * 2 ^ k + u / 2 ^ (width - k)) % 2 ^ width)
  match op with
  | .countOnes => popcount width u
  | .countZeros => width - popcount width u
  | .leadingZeros => leadingZeros width u
  | .trailingZeros => trailingZeros width u
  | .rotateLeft => rotl (n.toNat % width)
  | .rotateRight => rotl ((width - n.toNat % width) % width)
  | .swapBytes =>
    let bs : List Nat := (List.range (width / 8)).map fun i => u / 256 ^ i % 256
    let v : Nat := bs.foldl (fun acc b => acc * 256 + b) 0
    wrap width signed v

/-- `a`'s `width / 8` bytes, least significant first (`ops.int.bytes`). -/
def toLeBytes (width : Nat) (a : Int) : List Int :=
  (List.range (width / 8)).map fun i => (bits width a / 256 ^ i % 256 : Nat)

/-- The integer of `width` bits whose bytes, least significant first, are
`bs` (`ops.int.bytes`). -/
def fromLeBytes (width : Nat) (signed : Bool) (bs : List Int) : Int :=
  wrap width signed (bs.foldr (fun b acc => b + 256 * acc) 0)

end Proverb.CoreSpec.Prim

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
def fits (width : Nat) (signed : Bool) (v : Int) : Bool :=
  if signed then -(2 ^ (width - 1) : Int) ≤ v && v < 2 ^ (width - 1)
  else 0 ≤ v && v < 2 ^ width

/-- The value of the type congruent to `v` modulo `2^width`. -/
def wrap (width : Nat) (signed : Bool) (v : Int) : Int :=
  let m : Int := 2 ^ width
  let r := v % m
  if signed && r ≥ 2 ^ (width - 1) then r - m else r

/-- The exact result `v`, met by the mode. -/
def byMode (mode : Mode) (width : Nat) (signed : Bool) (v : Int) : Result :=
  if mode == .flag then .bool !(fits width signed v)
  else if fits width signed v then .int v
  else match mode with
    | .checked => .abort
    | .wrapping | .flag => .int (wrap width signed v)
    | .proved => .undefined "a proved operation whose result does not fit"

/-- The unsigned bits of `v` at a width. -/
def bits (width : Nat) (v : Int) : Nat := (v % (2 ^ width : Int)).toNat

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

def neg (mode : Mode) (width : Nat) (signed : Bool) (a : Int) : Result :=
  byMode mode width signed (-a)

/-- A conversion to the integer type of `width` bits: the same value. -/
def convert (mode : Mode) (width : Nat) (signed : Bool) (a : Int) : Result :=
  byMode mode width signed a

end Proverb.CoreSpec.Prim

import Proverb.CoreSpec.KernelLitmus

/-!
# Chapter 13 programs that run primitive operations

Each program declares one primitive operation (`core.check.prim`) and a
`main` that calls it on constants and returns the result. They are accepted
programs, written to `litmus-chapter13/` by `Export.lean`, so that
`cargo xtask diff-run --core` runs each by the model of chapter 13
(`CoreSpec.Run`), by the model of its erased IR (`CoreSpec.IRRun`) and
compiled by every backend, and `cargo xtask lean-compare erase` compares
their erasure. The cases sit at the edges of each mode
(issues/ir-primitive-modes.md, RFC 0003): results that fit and results
that do not, conversions across signedness and width, and shifts by counts
of several types and past the width. An overflowing operation gives a pair,
and each is two programs: one returns its value and one its flag. Division,
remainder and every proved operation take a proof, which these programs do
not write yet.
-/
namespace Proverb.CoreSpec.Kernel.PrimRunLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

/-- An integer constant operand. -/
def int (value : Int) (width : Nat) (signed : Bool) : Operand KTm KTy :=
  .const (.int value width signed false)

/-- One program: `fn op(..) -> R` is the operation, and `main` returns
`op(args..)`, or `op(args..) == want` when the result is 128 bits wide,
which the harness does not print. -/
structure RunCase where
  name : String
  op : Intrinsic
  ins : List Ty
  ret : Ty
  args : List (Operand KTm KTy)
  /-- For a 128-bit result: the value `main` compares it with. -/
  want : Option (Operand KTm KTy) := none
  /-- For an overflowing operation: the half of its pair `main` returns,
  its value `0` or its flag `1`. -/
  half : Option String := none
  /-- A second operation applied to the first's result, and its result
  type: `main` then returns (or compares) that. -/
  next : Option (Intrinsic × Ty) := none

/-- What `main` returns of the operation's result, and its type. -/
def RunCase.result (t : RunCase) : Place KTm KTy × Ty :=
  match t.half, t.ret with
  | some h, .tuple [v, f] => (.field (loc "r") h, if h == "0" then v else f)
  | _, r => (loc "r", r)

def RunCase.program (P : Program) (t : RunCase) : Program :=
  let call : RVal KTm KTy := .call { callee := .fn "op" } (t.args.map .val) [] [] []
  let (res, resTy) := t.result
  -- With a second operation, `s := op2(r)` and `s` is the result.
  let (res, resTy, wrap, nextFns) : Place KTm KTy × Ty × (S → S) × List (String × KernelLitmus.Sig) :=
    match t.next with
    | none => (res, resTy, id, [])
    | some (op2, r2) =>
      (loc "s", r2, fun k => .var "s" r2 (.assign (loc "s")
        (.call { callee := .fn "op2" } [.val (if isCopy P t.ret then .copy (loc "r") else .move (loc "r"))] [] [] []) k),
       [("op2", primSig op2 [t.ret] r2)])
  let (mainRet, body) : Ty × S := match t.want with
    | none => (resTy, .var "r" t.ret (.assign (loc "r") call (wrap (.ret (.copy res) []))))
    | some w =>
      (.bool, .var "r" t.ret (.assign (loc "r") call (wrap
        (.var "b" .bool (.assign (loc "b")
          (.call { callee := .fn "eq" } [.val (.copy res), .val w] [] [] [])
          (.ret (.copy (loc "b")) []))))))
  let eqFns := match t.want with
    | none => []
    | some _ => [("eq", primSig (.cmp .eq) [resTy, resTy] .bool)]
  { P with
    fns := P.fns ++ [("op", primSig t.op t.ins t.ret)] ++ nextFns ++ eqFns
      ++ [("main", { params := [], ret := .owned mainRet })]
    bodies := P.bodies ++ [("main", body)] }

def i8 : Ty := .int 8 true false
def i32 : Ty := .int 32 true false
def u32 : Ty := .int 32 false false
def u64 : Ty := .int 64 false false
def i64 : Ty := .int 64 true false
def i128 : Ty := .int 128 true false
def u128 : Ty := .int 128 false false

def arith (name : String) (op : ArithOp) (mode : OpMode) (T : Ty) (w : Nat) (s : Bool)
    (a b : Int) : RunCase :=
  { name, op := .arith op mode, ins := [T, T], ret := T, args := [int a w s, int b w s] }

/-- An overflowing operation's two programs: its value (compared with
`want` when 128 bits wide) and its flag. Give the case as the wrapping
one. -/
def overflowing (t : RunCase) (want : Option (Operand KTm KTy) := none) : List RunCase :=
  let op := match t.op with
    | .arith o _ => .arith o .overflowing
    | .neg _ => .neg .overflowing
    | .convert _ => .convert .overflowing
    | o => o
  let t := { t with op, ret := .tuple [t.ret, .bool], want := none }
  [{ t with name := s!"{t.name}, its value", half := some "0", want },
   { t with name := s!"{t.name}, its flag", half := some "1" }]

def wide (name : String) (op : ArithOp) (mode : OpMode) (s : Bool) (a b want : Int) : RunCase :=
  let T : Ty := .int 128 s false
  { name, op := .arith op mode, ins := [T, T], ret := T, args := [int a 128 s, int b 128 s],
    want := some (int want 128 s) }

/-- `a << n` or `a >> n`, the count of its own type. -/
def shift (name : String) (op : ArithOp) (mode : OpMode) (w : Nat) (s : Bool) (a : Int)
    (cw : Nat) (cs : Bool) (n : Int) : RunCase :=
  let T : Ty := .int w s false
  { name, op := .arith op mode, ins := [T, .int cw cs false], ret := T, args := [int a w s, int n cw cs]
    want := if w == 128 then some (int 0 128 s) else none }

/-- A 128-bit shift, its result compared with `want`. -/
def wideShift (name : String) (op : ArithOp) (mode : OpMode) (s : Bool) (a n want : Int) : RunCase :=
  { shift name op mode 128 s a 32 false n with want := some (int want 128 s) }

def shiftCases : List RunCase :=
  overflowing (shift "an overflowing left shift that fits" .shl .wrapping 8 false 1 32 false 7) ++
  overflowing (shift "an overflowing left shift that loses bits" .shl .wrapping 8 false 3 32 false 7) ++
  overflowing (shift "an overflowing left shift into the sign bit" .shl .wrapping 8 true 1 32 false 7) ++
  overflowing (shift "an overflowing left shift of minus one to the minimum" .shl .wrapping
    8 true (-1) 32 false 7) ++
  overflowing (shift "an overflowing left shift of zero past the width" .shl .wrapping
    8 false 0 8 false 200) ++
  overflowing (shift "an overflowing left shift past the width" .shl .wrapping 32 false 1 64 false 40) ++
  overflowing ({ shift "an overflowing 128-bit left shift that fits" .shl .wrapping
    128 true 1 32 false 126 with want := none }) (some (int (2 ^ 126) 128 true)) ++
  overflowing ({ shift "an overflowing 128-bit left shift into the sign bit" .shl .wrapping
    128 true 1 32 false 127 with want := none }) (some (int (-(2 ^ 127)) 128 true)) ++ [
  shift "a wrapping left shift that loses bits" .shl .wrapping 8 false 3 32 false 7,
  shift "a wrapping left shift by the width" .shl .wrapping 8 false 1 32 false 8,
  shift "a wrapping left shift into the sign bit" .shl .wrapping 32 true 1 8 false 31,
  shift "a wrapping left shift far past the width" .shl .wrapping 64 false 12345 64 false
    9223372036854775808,
  shift "a signed right shift by two to the power 127" .shr .wrapping 32 true (-5) 128 false (2 ^ 127),
  shift "a right shift past the width" .shr .wrapping 8 false 255 32 false 9,
  shift "a right shift of a negative value past the width" .shr .wrapping 8 true (-128) 8 false 200,
  shift "a right shift rounds toward negative infinity" .shr .wrapping 32 true (-7) 32 false 1,
  shift "a right shift by the width less one" .shr .wrapping 64 true (-1) 16 false 63,
  shift "a right shift by a huge count" .shr .wrapping 32 false 7 64 false 9223372036854775808,
  wideShift "a wrapping 128-bit left shift of minus one" .shl .wrapping true (-1) 127 (-(2 ^ 127)),
  wideShift "a wrapping unsigned 128-bit left shift by the width" .shl .wrapping false 1 128 0,
  wideShift "a 128-bit right shift of a negative value past the width" .shr .wrapping true
    (-(2 ^ 100)) 200 (-1),
  wideShift "a 128-bit right shift across the halves" .shr .wrapping false (2 ^ 100 + 5) 70 (2 ^ 30)]

/-- A negation or conversion of `a`, from `T` to `R`. -/
def unary (name : String) (op : Intrinsic) (T R : Ty) (a : Operand KTm KTy) : RunCase :=
  { name, op, ins := [T], ret := R, args := [a] }

/-- A 128-bit operation's overflowing programs, the value compared with
`want`. -/
def wideOverflowing (name : String) (op : ArithOp) (s : Bool) (a b want : Int) : List RunCase :=
  overflowing { wide name op .wrapping s a b want with want := none } (some (int want 128 s))

def u16 : Ty := .int 16 false false
def i16 : Ty := .int 16 true false

/-- `op(a)` of a bits operation at `T`, a count giving `u32`. -/
def count (name : String) (op : BitsOp) (T : Ty) (w : Nat) (s : Bool) (a : Int) : RunCase :=
  { name, op := .bits op, ins := [T], ret := u32, args := [int a w s] }

/-- A rotation of `a : T` by `n`, compared with `want` at 128 bits. -/
def rotate (name : String) (op : BitsOp) (T : Ty) (w : Nat) (s : Bool) (a n : Int)
    (want : Option Int := none) : RunCase :=
  { name, op := .bits op, ins := [T, u32], ret := T, args := [int a w s, int n 32 false],
    want := want.map (int · w s) }

/-- The bytes of `a : T` by `to`, read back as an integer by `back`. -/
def bytesRound (name : String) (to back : BytesOp) (T : Ty) (w : Nat) (s : Bool) (a : Int)
    (want : Option Int := none) : RunCase :=
  { name, op := .bytes to, ins := [T], ret := .array u8 (.lit (w / 8)), args := [int a w s],
    next := some (.bytes back, T), want := want.map (int · w s) }

/-- Counts, rotations and bytes (`ops.int.bit-methods`, `ops.int.rotate`,
`ops.int.bytes`) at several widths, signed and unsigned. -/
def bitsCases : List RunCase := [
  count "a count of one bits of minus one" .countOnes i8 8 true (-1),
  count "a count of one bits of a u64" .countOnes u64 64 false 61680,
  count "a count of one bits of a u128" .countOnes u128 128 false (2 ^ 127 + 1),
  count "a count of zero bits of a u16" .countZeros u16 16 false 1,
  count "a count of zero bits of minus one" .countZeros i32 32 true (-1),
  count "a count of leading zeros of one" .leadingZeros u8 8 false 1,
  count "a count of leading zeros of zero" .leadingZeros u32 32 false 0,
  count "a count of leading zeros of a negative value" .leadingZeros i64 64 true (-1),
  count "a count of leading zeros of a u128" .leadingZeros u128 128 false 1,
  count "a count of trailing zeros of a u16" .trailingZeros u16 16 false 8,
  count "a count of trailing zeros of zero" .trailingZeros u64 64 false 0,
  count "a count of trailing zeros of a u128" .trailingZeros u128 128 false (2 ^ 100),
  count "a count of trailing zeros of the minimum" .trailingZeros i8 8 true (-128),
  rotate "a left rotation carrying the top bit" .rotateLeft u8 8 false 129 1,
  rotate "a left rotation of the minimum past the width" .rotateLeft i8 8 true (-128) 9,
  rotate "a left rotation by the width" .rotateLeft u32 32 false 1 32,
  rotate "a right rotation carrying the low bit" .rotateRight u16 16 false 1 1,
  rotate "a right rotation of a u128" .rotateRight u128 128 false 1 1 (some (2 ^ 127)),
  rotate "a left rotation of an i64" .rotateLeft i64 64 true (-2) 63,
  { name := "a byte swap of a u32", op := .bits .swapBytes, ins := [u32], ret := u32,
    args := [int 16909060 32 false] },
  { name := "a byte swap of an i16", op := .bits .swapBytes, ins := [i16], ret := i16,
    args := [int 258 16 true] },
  { name := "a byte swap of a u8", op := .bits .swapBytes, ins := [u8], ret := u8,
    args := [int 5 8 false] },
  { name := "a byte swap of a u128", op := .bits .swapBytes, ins := [u128], ret := u128,
    args := [int 1 128 false], want := some (int (2 ^ 120) 128 false) },
  bytesRound "little-endian bytes read back big-endian" .toLe .fromBe u32 32 false 16909060,
  bytesRound "big-endian bytes of a negative value read back" .toBe .fromBe i64 64 true (-2),
  bytesRound "little-endian bytes of an i16 read back" .toLe .fromLe i16 16 true (-300),
  bytesRound "little-endian bytes of a u128 read back" .toLe .fromLe u128 128 false
    (2 ^ 100 + 77) (some (2 ^ 100 + 77)),
  bytesRound "big-endian bytes of an i128 read back little-endian" .toBe .fromLe i128 128 true
    (-1) (some (-1))]

/-- Complement, negation and conversions at 128 bits, in each mode. -/
def wideUnaryCases : List RunCase :=
  let conv (name : String) (T R : Ty) (a : Operand KTm KTy) (want : Option (Operand KTm KTy) := none) :=
    overflowing (unary name (.convert .wrapping) T R a) want
  let wide (v : Int) (s : Bool) := some (int v 128 s)
  conv "an overflowing conversion of a large u128 to u8" u128 u8 (int (2 ^ 100 + 300) 128 false) ++
  conv "an overflowing conversion of a small u128 to u8" u128 u8 (int 200 128 false) ++
  conv "an overflowing conversion of a negative i128 to i8" i128 i8 (int (-100) 128 true) ++
  conv "an overflowing conversion of a negative i128 past i8" i128 i8 (int (-129) 128 true) ++
  conv "an overflowing conversion of a large i128 to i64" i128 i64 (int (2 ^ 63) 128 true) ++
  conv "an overflowing conversion of a negative i128 to u64" i128 u64 (int (-1) 128 true) ++
  conv "an overflowing conversion of an i64 to i128" i64 i128 (int (-5) 64 true) (wide (-5) true) ++
  conv "an overflowing conversion of a negative i8 to u128" i8 u128 (int (-1) 8 true)
    (wide (2 ^ 128 - 1) false) ++
  conv "an overflowing conversion of a u128 past i128" u128 i128 (int (2 ^ 127) 128 false)
    (wide (-(2 ^ 127)) true) ++
  conv "an overflowing conversion of a negative i128 to u128" i128 u128 (int (-2) 128 true)
    (wide (2 ^ 128 - 2) false) ++
  overflowing (unary "an overflowing negation of the 128-bit minimum" (.neg .wrapping) i128 i128
    (int (-(2 ^ 127)) 128 true)) (wide (-(2 ^ 127)) true) ++
  overflowing (unary "an overflowing negation of a 128-bit value" (.neg .wrapping) i128 i128
    (int (2 ^ 64) 128 true)) (wide (-(2 ^ 64)) true) ++ [
  { unary "a complement of a u128" .not u128 u128 (int 0 128 false) with
    want := wide (2 ^ 128 - 1) false },
  { unary "a complement of an i128" .not i128 i128 (int (2 ^ 64) 128 true) with
    want := wide (-(2 ^ 64) - 1) true },
  unary "a wrapping conversion of a u128 to u32" (.convert .wrapping) u128 u32 (int (2 ^ 64 + 7) 128 false)]

/-- Exercise the representation, including a NaN payload and signed zero. -/
def floatCases : List RunCase :=
  [(32, 0x7fc01234), (64, 0x8000000000000000)].map fun (w, bits) =>
    let t := CTy.int w false false
    { name := s!"f{w} bits round trip", op := .floatBits, ins := [t], ret := .float w,
      args := [int bits w false], next := some (.floatBits, t), want := some (int bits w false) }

def cases : List RunCase := floatCases ++ shiftCases ++ bitsCases ++ wideUnaryCases ++
  overflowing (arith "an overflowing addition that fits" .add .wrapping u8 8 false 100 27) ++
  overflowing (arith "an overflowing addition past the maximum" .add .wrapping u8 8 false 200 100) ++
  overflowing (arith "an overflowing subtraction below zero" .sub .wrapping u8 8 false 3 5) ++
  overflowing (arith "an overflowing signed subtraction that fits" .sub .wrapping i32 32 true (-5) 7) ++
  overflowing (arith "an overflowing multiplication of the minimum by minus one" .mul .wrapping
    i8 8 true (-128) (-1)) ++
  overflowing (arith "an overflowing 64-bit addition past the maximum" .add .wrapping
    i64 64 true 9223372036854775807 1) ++
  overflowing (arith "an overflowing 64-bit multiplication" .mul .wrapping
    u64 64 false 4294967296 4294967297) ++
  wideOverflowing "an overflowing 128-bit multiplication that fits" .mul true
    (2 ^ 40) (-(2 ^ 20)) (-(2 ^ 60)) ++
  wideOverflowing "a wide overflowing 128-bit multiplication that fits" .mul true
    (-(2 ^ 62)) (2 ^ 64) (-(2 ^ 126)) ++
  wideOverflowing "an overflowing 128-bit addition past the maximum" .add true
    (2 ^ 127 - 1) 1 (-(2 ^ 127)) ++
  wideOverflowing "an overflowing unsigned 128-bit addition past the maximum" .add false
    (2 ^ 128 - 1) 1 0 ++
  wideOverflowing "an overflowing unsigned 128-bit multiplication past the maximum" .mul false
    (2 ^ 64) (2 ^ 64) 0 ++
  wideOverflowing "an overflowing unsigned 128-bit subtraction below zero" .sub false
    1 2 (2 ^ 128 - 1) ++
  overflowing (unary "an overflowing negation that fits" (.neg .wrapping) i32 i32 (int 5 32 true)) ++
  overflowing (unary "an overflowing negation of the minimum" (.neg .wrapping) i8 i8 (int (-128) 8 true)) ++
  overflowing (unary "an overflowing narrowing conversion that does not fit" (.convert .wrapping) i32 u8 (int 300 32 true)) ++
  overflowing (unary "an overflowing narrowing conversion that fits" (.convert .wrapping) i32 i8 (int (-100) 32 true)) ++
  overflowing (unary "an overflowing conversion of a negative value to unsigned" (.convert .wrapping) i8 u64 (int (-1) 8 true)) ++
  overflowing (unary "an overflowing widening conversion" (.convert .wrapping) u8 i32 (int 200 8 false)) ++
  overflowing (unary "an overflowing conversion of a large unsigned value to signed" (.convert .wrapping) u64 i64 (int 9223372036854775808 64 false)) ++ [
  arith "a wrapping addition past the maximum" .add .wrapping u8 8 false 200 100,
  arith "a wrapping subtraction below zero" .sub .wrapping u8 8 false 3 5,
  arith "a wrapping multiplication of the minimum by minus one" .mul .wrapping i8 8 true (-128) (-1),
  arith "a wrapping 64-bit multiplication" .mul .wrapping u64 64 false 4294967296 4294967297,
  arith "a bitwise and of a negative value" .and .wrapping i8 8 true (-1) 5,
  arith "a bitwise or reaching the sign bit" .or .wrapping i8 8 true (-128) 1,
  arith "a bitwise exclusive or" .xor .wrapping u8 8 false 240 255,
  wide "a wrapping 128-bit addition past the maximum" .add .wrapping true
    (2 ^ 127 - 1) 1 (-(2 ^ 127)),
  wide "a wrapping unsigned 128-bit subtraction below zero" .sub .wrapping false
    1 2 (2 ^ 128 - 1),
  wide "a wrapping unsigned 128-bit multiplication past the maximum" .mul .wrapping false
    (2 ^ 64) (2 ^ 64) 0,
  { name := "a signed comparison", op := .cmp .lt, ins := [i8, i8], ret := .bool,
    args := [int (-1) 8 true, int 1 8 true] },
  { name := "an unsigned comparison", op := .cmp .ge, ins := [u8, u8], ret := .bool,
    args := [int 255 8 false, int 1 8 false] },
  { name := "a comparison of booleans", op := .cmp .gt, ins := [.bool, .bool], ret := .bool,
    args := [.const (.bool true), .const (.bool false)] },
  { name := "a complement of an unsigned integer", op := .not, ins := [u8], ret := u8,
    args := [int 0 8 false] },
  { name := "a complement of a signed integer", op := .not, ins := [i8], ret := i8,
    args := [int 5 8 true] },
  { name := "a complement of a boolean", op := .not, ins := [.bool], ret := .bool,
    args := [.const (.bool true)] },
  { name := "an and of booleans", op := .arith .and .wrapping, ins := [.bool, .bool], ret := .bool,
    args := [.const (.bool true), .const (.bool false)] },
  { name := "an or of booleans", op := .arith .or .wrapping, ins := [.bool, .bool], ret := .bool,
    args := [.const (.bool false), .const (.bool true)] },
  { name := "an xor of booleans", op := .arith .xor .wrapping, ins := [.bool, .bool], ret := .bool,
    args := [.const (.bool true), .const (.bool true)] },
  { name := "a wrapping negation of the minimum", op := .neg .wrapping, ins := [i8], ret := i8,
    args := [int (-128) 8 true] },
  { name := "a wrapping narrowing conversion", op := .convert .wrapping, ins := [i32], ret := u8,
    args := [int 300 32 true] },
  { name := "a wrapping conversion of a negative value to u32", op := .convert .wrapping,
    ins := [i8], ret := u32, args := [int (-1) 8 true] }]

/-- `fn ignore<T>(x: T)` drops `x` (`core.ctx.drop`), and `main` calls it
at each of `types` before returning 42: erasure instantiates the drop at
each type, and nothing it does can be seen. -/
def dropProgram (P : Program) (types : List (Ty × Operand KTm KTy)) : Program :=
  let done : S := .ret (int 42 32 true) []
  let body := (types.zipIdx).foldr (init := done) fun ((T, v), i) k =>
    .var s!"u{i}" (.tuple []) (.assign (loc s!"u{i}")
      (.call { callee := .fn "ignore", types := [T] } [.val v] [] [] []) k)
  { P with
    fns := P.fns ++ [("drop", dropPrimSig), ("ignore", ignoreSig false),
      ("main", { params := [], ret := .owned i32 })]
    bodies := P.bodies ++ [("ignore", ignoreBody), ("main", body)] }

def programs (base : Program) : List (String × Program) :=
  cases.map (fun t => (s!"primitive runs, {t.name}", t.program base)) ++
  [("primitive runs, a drop at two instances",
    dropProgram base [(i32, int 5 32 true), (.int 8 false false, int 7 8 false)])]

end Proverb.CoreSpec.Kernel.PrimRunLitmus

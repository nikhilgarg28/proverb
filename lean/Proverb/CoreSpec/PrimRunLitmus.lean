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
(issues/ir-primitive-modes.md): results that fit and results that do not,
`MIN / -1`, `MIN % -1`, zero divisors, and conversions across signedness
and width, and shifts by counts of several types, past the width and
negative.
-/
namespace Proverb.CoreSpec.Kernel.PrimRunLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

/-- An integer constant operand. -/
def int (value : Int) (width : Nat) (signed : Bool) : Operand KTm KTy :=
  .const (.int value width signed)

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

def RunCase.program (P : Program) (t : RunCase) : Program :=
  let call : RVal KTm KTy := .call { callee := .fn "op" } (t.args.map .val) [] [] []
  let (mainRet, body) : Ty × S := match t.want with
    | none => (t.ret, .var "r" t.ret (.assign (loc "r") call (.ret (.copy (loc "r")) [])))
    | some w =>
      (.bool, .var "r" t.ret (.assign (loc "r") call
        (.var "b" .bool (.assign (loc "b")
          (.call { callee := .fn "eq" } [.val (.copy (loc "r")), .val w] [] [] [])
          (.ret (.copy (loc "b")) [])))))
  let eqFns := match t.want with
    | none => []
    | some _ => [("eq", primSig (.cmp .eq) [t.ret, t.ret] .bool)]
  { P with
    fns := P.fns ++ [("op", primSig t.op t.ins t.ret)] ++ eqFns
      ++ [("main", { params := [], ret := .owned mainRet })]
    bodies := P.bodies ++ [("main", body)] }

def i8 : Ty := .int 8 true
def i32 : Ty := .int 32 true
def u32 : Ty := .int 32 false
def u64 : Ty := .int 64 false
def i64 : Ty := .int 64 true
def i128 : Ty := .int 128 true
def u128 : Ty := .int 128 false

def arith (name : String) (op : ArithOp) (mode : OpMode) (T : Ty) (w : Nat) (s : Bool)
    (a b : Int) : RunCase :=
  { name, op := .arith op mode, ins := [T, T], ret := T, args := [int a w s, int b w s] }

def wide (name : String) (op : ArithOp) (mode : OpMode) (s : Bool) (a b want : Int) : RunCase :=
  let T : Ty := .int 128 s
  { name, op := .arith op mode, ins := [T, T], ret := T, args := [int a 128 s, int b 128 s],
    want := some (int want 128 s) }

/-- `a << n` or `a >> n`, the count of its own type. -/
def shift (name : String) (op : ArithOp) (mode : OpMode) (w : Nat) (s : Bool) (a : Int)
    (cw : Nat) (cs : Bool) (n : Int) : RunCase :=
  let T : Ty := .int w s
  { name, op := .arith op mode, ins := [T, .int cw cs], ret := T, args := [int a w s, int n cw cs]
    want := if w == 128 then some (int 0 128 s) else none }

/-- A 128-bit shift, its result compared with `want`. -/
def wideShift (name : String) (op : ArithOp) (mode : OpMode) (s : Bool) (a n want : Int) : RunCase :=
  { shift name op mode 128 s a 32 false n with want := some (int want 128 s) }

def shiftCases : List RunCase := [
  shift "a checked left shift that fits" .shl .checked 8 false 1 32 false 7,
  shift "a checked left shift that loses bits" .shl .checked 8 false 3 32 false 7,
  shift "a checked left shift into the sign bit" .shl .checked 8 true 1 32 false 7,
  shift "a checked left shift of minus one to the minimum" .shl .checked 8 true (-1) 32 false 7,
  shift "a checked left shift of zero past the width" .shl .checked 8 false 0 8 false 200,
  shift "a checked left shift past the width" .shl .checked 32 false 1 64 false 40,
  shift "a checked left shift by a negative count" .shl .checked 32 true 1 32 true (-1),
  shift "a wrapping left shift that loses bits" .shl .wrapping 8 false 3 32 false 7,
  shift "a wrapping left shift by the width" .shl .wrapping 8 false 1 32 true 8,
  shift "a wrapping left shift into the sign bit" .shl .wrapping 32 true 1 8 false 31,
  shift "a wrapping left shift far past the width" .shl .wrapping 64 false 12345 64 true
    9223372036854775807,
  shift "a right shift past the width" .shr .checked 8 false 255 32 false 9,
  shift "a right shift of a negative value past the width" .shr .checked 8 true (-128) 8 false 200,
  shift "a right shift rounds toward negative infinity" .shr .checked 32 true (-7) 32 false 1,
  shift "a wrapping right shift by the width less one" .shr .wrapping 64 true (-1) 16 false 63,
  shift "a right shift by a huge count" .shr .checked 32 false 7 64 false 9223372036854775808,
  shift "a wrapping right shift by a negative count" .shr .wrapping 16 false 7 8 true (-3),
  wideShift "a checked 128-bit left shift that fits" .shl .checked true 1 126 (2 ^ 126),
  wideShift "a checked 128-bit left shift into the sign bit" .shl .checked true 1 127 0,
  wideShift "a wrapping 128-bit left shift of minus one" .shl .wrapping true (-1) 127 (-(2 ^ 127)),
  wideShift "a wrapping unsigned 128-bit left shift by the width" .shl .wrapping false 1 128 0,
  wideShift "a 128-bit right shift of a negative value past the width" .shr .checked true
    (-(2 ^ 100)) 200 (-1),
  wideShift "a 128-bit right shift across the halves" .shr .checked false (2 ^ 100 + 5) 70 (2 ^ 30)]

def cases : List RunCase := shiftCases ++ [
  arith "a checked addition that fits" .add .checked u8 8 false 100 27,
  arith "a checked addition past the maximum" .add .checked u8 8 false 200 100,
  arith "a wrapping addition past the maximum" .add .wrapping u8 8 false 200 100,
  arith "a checked subtraction below zero" .sub .checked u8 8 false 3 5,
  arith "a wrapping subtraction below zero" .sub .wrapping u8 8 false 3 5,
  arith "a checked signed subtraction that fits" .sub .checked i32 32 true (-5) 7,
  arith "a checked multiplication of the minimum by minus one" .mul .checked i8 8 true (-128) (-1),
  arith "a wrapping multiplication of the minimum by minus one" .mul .wrapping i8 8 true (-128) (-1),
  arith "a wrapping 64-bit multiplication" .mul .wrapping u64 64 false 4294967296 4294967297,
  arith "a checked 64-bit addition past the maximum" .add .checked i64 64 true 9223372036854775807 1,
  arith "a checked division rounds toward zero" .div .checked i32 32 true (-7) 2,
  arith "a checked remainder takes the dividend's sign" .rem .checked i32 32 true (-7) 2,
  arith "a checked division of the minimum by minus one" .div .checked i8 8 true (-128) (-1),
  arith "a wrapping division of the minimum by minus one" .div .wrapping i8 8 true (-128) (-1),
  arith "a checked remainder of the minimum by minus one" .rem .checked i8 8 true (-128) (-1),
  arith "a wrapping remainder of the minimum by minus one" .rem .wrapping i8 8 true (-128) (-1),
  arith "a checked division by zero" .div .checked u8 8 false 7 0,
  arith "a wrapping division by zero" .div .wrapping u8 8 false 7 0,
  arith "a wrapping remainder by zero" .rem .wrapping i32 32 true 7 0,
  arith "a u32 division" .div .checked u32 32 false 4000000000 3,
  arith "a bitwise and of a negative value" .and .checked i8 8 true (-1) 5,
  arith "a bitwise or reaching the sign bit" .or .checked i8 8 true (-128) 1,
  arith "a bitwise exclusive or" .xor .checked u8 8 false 240 255,
  wide "a checked 128-bit multiplication that fits" .mul .checked true
    (2 ^ 40) (-(2 ^ 20)) (-(2 ^ 60)),
  wide "a wide checked 128-bit multiplication that fits" .mul .checked true
    (-(2 ^ 62)) (2 ^ 64) (-(2 ^ 126)),
  wide "a wrapping 128-bit addition past the maximum" .add .wrapping true
    (2 ^ 127 - 1) 1 (-(2 ^ 127)),
  wide "a checked 128-bit addition past the maximum" .add .checked true (2 ^ 127 - 1) 1 0,
  wide "a checked 128-bit division of the minimum by minus one" .div .checked true
    (-(2 ^ 127)) (-1) 0,
  wide "a wrapping 128-bit division of the minimum by minus one" .div .wrapping true
    (-(2 ^ 127)) (-1) (-(2 ^ 127)),
  wide "a wrapping unsigned 128-bit subtraction below zero" .sub .wrapping false
    1 2 (2 ^ 128 - 1),
  wide "a checked unsigned 128-bit addition past the maximum" .add .checked false
    (2 ^ 128 - 1) 1 0,
  wide "a wrapping unsigned 128-bit multiplication past the maximum" .mul .wrapping false
    (2 ^ 64) (2 ^ 64) 0,
  wide "a checked unsigned 128-bit multiplication past the maximum" .mul .checked false
    (2 ^ 64) (2 ^ 64) 0,
  wide "a wrapping 128-bit division rounds toward zero" .div .wrapping true (-7) 2 (-3),
  wide "a checked 128-bit remainder by zero" .rem .checked true 7 0 0,
  wide "a checked unsigned 128-bit subtraction below zero" .sub .checked false 1 2 0,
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
  { name := "a checked negation that fits", op := .neg .checked, ins := [i32], ret := i32,
    args := [int 5 32 true] },
  { name := "a checked negation of the minimum", op := .neg .checked, ins := [i8], ret := i8,
    args := [int (-128) 8 true] },
  { name := "a wrapping negation of the minimum", op := .neg .wrapping, ins := [i8], ret := i8,
    args := [int (-128) 8 true] },
  { name := "a checked narrowing conversion that does not fit", op := .convert .checked, ins := [i32],
    ret := u8, args := [int 300 32 true] },
  { name := "a wrapping narrowing conversion", op := .convert .wrapping, ins := [i32], ret := u8,
    args := [int 300 32 true] },
  { name := "a checked narrowing conversion that fits", op := .convert .checked, ins := [i32],
    ret := i8, args := [int (-100) 32 true] },
  { name := "a checked conversion of a negative value to unsigned", op := .convert .checked,
    ins := [i8], ret := u64, args := [int (-1) 8 true] },
  { name := "a wrapping conversion of a negative value to u32", op := .convert .wrapping,
    ins := [i8], ret := u32, args := [int (-1) 8 true] },
  { name := "a checked widening conversion", op := .convert .checked, ins := [u8], ret := i32,
    args := [int 200 8 false] },
  { name := "a checked conversion of a large unsigned value to signed", op := .convert .checked,
    ins := [u64], ret := i64, args := [int 9223372036854775808 64 false] }]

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
    dropProgram base [(i32, int 5 32 true), (.int 8 false, int 7 8 false)])]

end Proverb.CoreSpec.Kernel.PrimRunLitmus

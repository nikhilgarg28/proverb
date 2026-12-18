import Proverb.CoreSpec.PrimRunLitmus

/-!
# Random chapter 13 programs

`program base seed` is a chapter 13 program built from `seed` alone,
correct by construction: the checker is meant to accept every one, and a
program it rejects is a bug here. `Export.lean`'s `export fuzz` writes them
as fixtures, and `cargo xtask diff-run --fuzz` runs each `main` by the
model of chapter 13 and its erased IR and compiled by every backend
(issues/backend-fuzzing.md).

Each program can also be made with one `Mistake` planted in it, broken in
one known way: the checker must reject each under the rule that mistake
breaks (`Mistake.rule`), and the compiler's checker must give the same
error.

A program is a few helper functions and `main`. Each function body is a
random chain of primitive operations on integers of every width and
signedness and on `bool`: wrapping arithmetic, bit operations and shifts,
overflowing arithmetic (a pair whose two halves are read), comparisons,
negation, `not`, conversions across width and signedness, tuples built
and read by field, branches on a `bool` whose arms each finish the body,
and calls to earlier helpers. `main` calls every helper on constants, then
folds every integer it holds into one `u64` and returns it, since the test
harness prints only a scalar.

Operations that owe a proof (division, remainder, proved arithmetic) and
places other than locals and tuple fields are not generated yet.

This is testing, not proof: it is not part of what is proved, and its
functions need not be total.
-/
namespace Proverb.CoreSpec.Kernel.Fuzz
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

abbrev Op := Operand KTm KTy

instance : Inhabited S := ⟨.ret (.const (.bool true)) []⟩

/-- A mistake planted in an otherwise accepted program: the checker must
reject the program under the rule the mistake breaks (`Mistake.rule`). -/
inductive Mistake where
  /-- A constant one past its type's range. -/
  | literal
  /-- A call argument of another width than the parameter's. -/
  | argType
  /-- A primitive shift declared with a signed count. -/
  | primSig
  /-- A local read before its first assignment. -/
  | readBeforeWrite
  /-- A read of a name never declared. -/
  | unknownLocal
  /-- A call with one argument too many. -/
  | arity
  /-- A `return` of a value of another type than the function's result. -/
  | resultType
  /-- A `case` on a `bool` with its `false` arm dropped. -/
  | missingArm
  /-- A `case` on a `bool` with its `true` arm repeated. -/
  | duplicateArm
  /-- A tuple read at a field past its last. -/
  | noField
  deriving Repr, BEq, Inhabited

def Mistake.all : List Mistake :=
  [.literal, .argType, .primSig, .readBeforeWrite, .unknownLocal, .arity, .resultType,
   .missingArm, .duplicateArm, .noField]

def Mistake.slug : Mistake → String
  | .literal => "literal"
  | .argType => "arg-type"
  | .primSig => "prim-sig"
  | .readBeforeWrite => "read-before-write"
  | .unknownLocal => "unknown-local"
  | .arity => "arity"
  | .resultType => "result-type"
  | .missingArm => "missing-arm"
  | .duplicateArm => "duplicate-arm"
  | .noField => "no-field"

/-- The rule the checker must reject a program under for this mistake. -/
def Mistake.rule : Mistake → String
  | .literal => "core.check.literal"
  | .argType | .arity => "core.check.call"
  | .primSig => "core.check.prim"
  | .readBeforeWrite => "core.check.copy"
  | .unknownLocal => "core.ctx"
  | .resultType => "core.check.return"
  | .missingArm | .duplicateArm => "core.check.case"
  | .noField => "core.syntax.places"

structure Gen where
  seed : Nat
  next : Nat := 0
  /-- The mistake still to plant, if any. -/
  plant : Option Mistake := none
  /-- The primitive operations declared so far, each a function. -/
  prims : List (String × KernelLitmus.Sig) := []
  deriving Inhabited

/-- A 64-bit linear congruential step (Knuth's MMIX constants). -/
def Gen.rand (g : Gen) (n : Nat) : Nat × Gen :=
  let s := (g.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s / 2 ^ 33) % (max n 1), { g with seed := s })

def Gen.fresh (g : Gen) (pre : String) : String × Gen :=
  (s!"{pre}{g.next}", { g with next := g.next + 1 })

def pick {α : Type} [Inhabited α] (xs : List α) (i : Nat) : α :=
  xs.getD (i % max xs.length 1) default

/-- Declare primitive operation `i` at these types, as a fresh function. -/
def Gen.prim (g : Gen) (i : Intrinsic) (ins : List Ty) (r : Ty) : String × Gen :=
  let (f, g) := g.fresh "op"
  (f, { g with prims := g.prims ++ [(f, primSig i ins r)] })

def intTys : List Ty :=
  [8, 16, 32, 64, 128].flatMap fun w => [.int w false false, .int w true false]

def isInt : Ty → Bool
  | .int .. => true
  | _ => false

def isSigned : Ty → Bool
  | .int _ s _ => s
  | _ => false

def width : Ty → Nat
  | .int w _ _ => w
  | _ => 0

/-- A constant of `T`, often at an edge of its range. -/
def Gen.const (g : Gen) (T : Ty) : Op × Gen :=
  match T with
  | .int w s _ =>
    let (k, g) := g.rand 8
    let (r, g) := g.rand (2 ^ 62)
    let lo : Int := if s then -(2 ^ (w - 1) : Nat) else 0
    let hi : Int := if s then (2 ^ (w - 1) - 1 : Nat) else (2 ^ w - 1 : Nat)
    let span := (hi - lo + 1).toNat
    let v : Int := match k with
      | 0 => 0
      | 1 => 1
      | 2 => if s then -1 else hi
      | 3 => hi
      | 4 => lo
      | 5 => hi - 1
      | _ => lo + ((r * 2 ^ 66 + r) % span : Nat)
    (.const (.int v w s false), g)
  | _ =>
    let (b, g) := g.rand 2
    (.const (.bool (b == 1)), g)

/-- A value of `T`: a local of that type in `env`, or a constant. -/
def Gen.operand (g : Gen) (env : List (String × Ty)) (T : Ty) : Op × Gen :=
  let locals := env.filter (·.2 == T)
  let (k, g) := g.rand 4
  if locals.isEmpty || k == 0 then g.const T
  else
    let (i, g) := g.rand 1000
    (.copy (loc (pick locals i).1), g)

/-- A type with a value in `env` more often than not. -/
def Gen.someTy (g : Gen) (env : List (String × Ty)) : Ty × Gen :=
  let (k, g) := g.rand 3
  let (i, g) := g.rand 1000
  if k != 0 && !env.isEmpty then ((pick env i).2, g)
  else
    let (j, g) := g.rand 11
    (if j == 10 then .bool else pick intTys j, g)

def Gen.someInt (g : Gen) (env : List (String × Ty)) : Ty × Gen :=
  let ints := env.filter (isInt ·.2)
  let (k, g) := g.rand 3
  let (i, g) := g.rand 1000
  if k != 0 && !ints.isEmpty then ((pick ints i).2, g) else
  let (j, g) := g.rand 10
  (pick intTys j, g)

/-- `x := f(args)`, `x` fresh of type `r`, then `rest`. -/
def bindCall (x : String) (r : Ty) (f : String) (args : List Op) (rest : S) : S :=
  .var x r (.assign (loc x) (.call { callee := .fn f } (args.map .val) [] [] []) rest)

/-- A helper function: its name, parameters and result. -/
structure Helper where
  name : String
  params : List (String × Ty)
  ret : Ty
  deriving Inhabited

/-- How a body ends: by returning a value of the function's result type,
or, in `main`, by folding every integer it holds into a `u64`. -/
inductive Finish where
  | ret (T : Ty)
  | fold

def u64 : Ty := .int 64 false false

/-- Fold the integers of `env` into `acc`, `acc := acc * 31 + (x as u64)`,
and return it. -/
def Gen.fold (g : Gen) (env : List (String × Ty)) : S × Gen :=
  let ints := env.filter (isInt ·.2)
  let (mul, g) := g.prim (.arith .mul .wrapping) [u64, u64] u64
  let (add, g) := g.prim (.arith .add .wrapping) [u64, u64] u64
  let rec go (g : Gen) (acc : String) : List (String × Ty) → S × Gen
    | [] => (.ret (.copy (loc acc)) [], g)
    | (x, T) :: xs =>
      let (c, g) := g.fresh "c"
      let (m, g) := g.fresh "m"
      let (a, g) := g.fresh "acc"
      let (conv, g) := if T == u64 then ("", g) else g.prim (.convert .wrapping) [T] u64
      let (rest, g) := go g a xs
      let tail := bindCall m u64 mul [.copy (loc acc), .const (.int 31 64 false false)]
        (bindCall a u64 add [.copy (loc m), .copy (loc c)] rest)
      let s := if T == u64 then .var c u64 (.assign (loc c) (.use (.copy (loc x))) tail)
        else bindCall c u64 conv [.copy (loc x)] tail
      (s, g)
  let (acc, g) := g.fresh "acc"
  let (rest, g) := go g acc ints
  (.var acc u64 (.assign (loc acc) (.use (.const (.int 7 64 false false))) rest), g)

/-- Plant mistake `m` here, then go on with `rest` over the locals given
it. The `return` of a wrong type is planted where a body finishes, not
here. -/
def Gen.planted (g : Gen) (m : Mistake) (env : List (String × Ty))
    (rest : Gen → List (String × Ty) → S × Gen) : S × Gen :=
  let g := { g with plant := none }
  let (T, g) := g.someInt env
  let (z, g) := g.fresh "z"
  match m with
  | .literal =>
    -- Not at 128 bits: the compiler's Core holds a constant from `-2^127`
    -- to `2^128 - 1`, so one past `u128` could not even be read.
    let T : Ty := if width T == 128 then .int 64 (isSigned T) false else T
    let v : Int := if isSigned T then 2 ^ (width T - 1) else 2 ^ width T
    let (r, g) := rest g env
    (.var z T (.assign (loc z) (.use (.const (.int v (width T) (isSigned T) false))) r), g)
  | .argType =>
    let U : Ty := .int (if width T == 8 then 16 else 8) (isSigned T) false
    let (f, g) := g.prim (.arith .add .wrapping) [T, T] T
    let (a, g) := g.const U
    let (b, g) := g.operand env T
    let (r, g) := rest g ((z, T) :: env)
    (bindCall z T f [a, b] r, g)
  | .primSig =>
    let (f, g) := g.prim (.arith .shl .wrapping) [T, .int 32 true false] T
    let (a, g) := g.operand env T
    let (r, g) := rest g ((z, T) :: env)
    (bindCall z T f [a, .const (.int 1 32 true false)] r, g)
  | .readBeforeWrite =>
    let (w, g) := g.fresh "w"
    let (r, g) := rest g ((w, T) :: env)
    (.var z T (.var w T (.assign (loc w) (.use (.copy (loc z))) r)), g)
  | .unknownLocal =>
    let (r, g) := rest g ((z, T) :: env)
    (.var z T (.assign (loc z) (.use (.copy (loc "nowhere"))) r), g)
  | .arity =>
    let (f, g) := g.prim (.arith .add .wrapping) [T, T] T
    let (a, g) := g.operand env T
    let (b, g) := g.operand env T
    let (r, g) := rest g ((z, T) :: env)
    (bindCall z T f [a, b, b] r, g)
  | .resultType => rest g env
  | .missingArm =>
    let (c, g) := g.operand env .bool
    let (yes, g) := rest g env
    (.case c z [("true", none, yes)], g)
  | .duplicateArm =>
    let (c, g) := g.operand env .bool
    let (yes, g) := rest g env
    let (no, g) := rest g env
    (.case c z [("true", none, yes), ("true", none, yes), ("false", none, no)], g)
  | .noField =>
    let (a, g) := g.operand env T
    let (t, g) := g.fresh "t"
    let (r, g) := rest g ((z, T) :: env)
    (.var t (.tuple [T, T]) (.assign (loc t) (.tuple [a, a])
      (.var z T (.assign (loc z) (.use (.copy (.field (loc t) "2"))) r))), g)

/-- A random body of at most `fuel` steps, over the values in `env`,
calling only `helpers`. -/
partial def Gen.body (g : Gen) (helpers : List Helper) (env : List (String × Ty))
    (fin : Finish) (fuel : Nat) : S × Gen :=
  if fuel == 0 then
    match g.plant, fin with
    | some .resultType, .ret T =>
      let g := { g with plant := none }
      -- a `bool` for an integer result, a `u8` for a `bool` one
      let (o, g) := g.const (if isInt T then .bool else .int 8 false false)
      (.ret o [], g)
    | some .resultType, .fold => ({ g with plant := none }.const .bool).map (.ret · []) id
    | some m, _ => g.planted m env fun g env => g.body helpers env fin 0
    | none, .ret T => let (o, g) := g.operand env T; (.ret o [], g)
    | none, .fold => g.fold env
  else
  let (here, g) := match g.plant with
    | some .resultType | none => (false, g)
    | some _ => let (k, g) := g.rand 4; (k == 0, g)
  if here then
    g.planted (g.plant.getD default) env fun g env => g.body helpers env fin (fuel - 1)
  else
  let (kind, g) := g.rand 12
  match kind with
  | 0 | 1 | 2 =>
    -- wrapping arithmetic and bit operations
    let (T, g) := g.someInt env
    let (i, g) := g.rand 8
    let op := pick [ArithOp.add, .sub, .mul, .and, .or, .xor, .add, .sub] i
    let (a, g) := g.operand env T
    let (b, g) := g.operand env T
    let (f, g) := g.prim (.arith op .wrapping) [T, T] T
    let (x, g) := g.fresh "x"
    let (rest, g) := g.body helpers ((x, T) :: env) fin (fuel - 1)
    (bindCall x T f [a, b] rest, g)
  | 3 =>
    -- a shift by a count of any unsigned integer type (RFC 0033)
    let (T, g) := g.someInt env
    let (j, g) := g.rand 5
    let C : Ty := .int (pick [8, 16, 32, 64, 128] j) false false
    let (i, g) := g.rand 2
    let op := if i == 0 then ArithOp.shl else .shr
    let (a, g) := g.operand env T
    let (n, g) := g.rand (width T + 2)
    let (f, g) := g.prim (.arith op .wrapping) [T, C] T
    let (x, g) := g.fresh "x"
    let (rest, g) := g.body helpers ((x, T) :: env) fin (fuel - 1)
    (bindCall x T f [a, .const (.int n (width C) (isSigned C) false)] rest, g)
  | 4 =>
    -- overflowing arithmetic, both halves read
    let (T, g) := g.someInt env
    let (i, g) := g.rand 3
    let op := pick [ArithOp.add, .sub, .mul] i
    let (a, g) := g.operand env T
    let (b, g) := g.operand env T
    let P : Ty := .tuple [T, .bool]
    let (f, g) := g.prim (.arith op .overflowing) [T, T] P
    let (r, g) := g.fresh "r"
    let (x, g) := g.fresh "x"
    let (y, g) := g.fresh "y"
    let (rest, g) := g.body helpers ((x, T) :: (y, .bool) :: env) fin (fuel - 1)
    (bindCall r P f [a, b]
      (.var x T (.assign (loc x) (.use (.copy (.field (loc r) "0")))
        (.var y .bool (.assign (loc y) (.use (.copy (.field (loc r) "1"))) rest)))), g)
  | 5 =>
    -- a comparison
    let (T, g) := g.someInt env
    let (i, g) := g.rand 6
    let op := pick [CmpOp.eq, .ne, .lt, .le, .gt, .ge] i
    let (a, g) := g.operand env T
    let (b, g) := g.operand env T
    let (f, g) := g.prim (.cmp op) [T, T] .bool
    let (x, g) := g.fresh "b"
    let (rest, g) := g.body helpers ((x, .bool) :: env) fin (fuel - 1)
    (bindCall x .bool f [a, b] rest, g)
  | 6 =>
    -- a conversion across width and signedness
    let (T, g) := g.someInt env
    let (j, g) := g.rand 10
    let U := pick intTys j
    let (a, g) := g.operand env T
    let (f, g) := g.prim (.convert .wrapping) [T] U
    let (x, g) := g.fresh "x"
    let (rest, g) := g.body helpers ((x, U) :: env) fin (fuel - 1)
    (bindCall x U f [a] rest, g)
  | 7 =>
    -- `not` of a bool or an integer, or the negation of a signed integer
    let (T, g) := g.someTy env
    let (a, g) := g.operand env T
    let (f, g) := if isSigned T then g.prim (.neg .wrapping) [T] T else g.prim .not [T] T
    let (x, g) := g.fresh "x"
    let (rest, g) := g.body helpers ((x, T) :: env) fin (fuel - 1)
    (bindCall x T f [a] rest, g)
  | 8 =>
    -- a tuple built and read back by field
    let (A, g) := g.someTy env
    let (B, g) := g.someTy env
    let (a, g) := g.operand env A
    let (b, g) := g.operand env B
    let (t, g) := g.fresh "t"
    let (x, g) := g.fresh "x"
    let (y, g) := g.fresh "y"
    let P : Ty := .tuple [A, B]
    let (rest, g) := g.body helpers ((y, A) :: (x, B) :: env) fin (fuel - 1)
    (.var t P (.assign (loc t) (.tuple [a, b])
      (.var x B (.assign (loc x) (.use (.copy (.field (loc t) "1")))
        (.var y A (.assign (loc y) (.use (.copy (.field (loc t) "0"))) rest))))), g)
  | 9 =>
    -- a branch: each arm finishes the body on its own
    let (c, g) := g.operand env .bool
    let (h, g) := g.fresh "h"
    let (yes, g) := g.body helpers env fin (fuel / 2)
    let (no, g) := g.body helpers env fin (fuel / 2)
    (.case c h [("true", none, yes), ("false", none, no)], g)
  | _ =>
    -- a call of an earlier helper
    if helpers.isEmpty then g.body helpers env fin (fuel - 1) else
    let (i, g) := g.rand 1000
    let f := pick helpers i
    let rec args (g : Gen) : List (String × Ty) → List Op × Gen
      | [] => ([], g)
      | (_, T) :: ps =>
        let (o, g) := g.operand env T
        let (os, g) := args g ps
        (o :: os, g)
    let (as, g) := args g f.params
    let (x, g) := g.fresh "x"
    let (rest, g) := g.body helpers ((x, f.ret) :: env) fin (fuel - 1)
    (bindCall x f.ret f.name as rest, g)

/-- The program of `seed`: up to four helpers, each calling only earlier
ones, and `main`. -/
def program (base : Program) (seed : Nat) (plant : Option Mistake := none) : Program :=
  let g : Gen := { seed := seed * 2654435761 + 1, plant }
  let (count, g) := g.rand 5
  let rec helpers (g : Gen) (done : List Helper) (bodies : List (String × S)) :
      Nat → List Helper × List (String × S) × Gen
    | 0 => (done, bodies, g)
    | n + 1 =>
      let (k, g) := g.rand 4
      let rec params (g : Gen) (i : Nat) : Nat → List (String × Ty) × Gen
        | 0 => ([], g)
        | m + 1 =>
          let (T, g) := g.someTy []
          let (ps, g) := params g (i + 1) m
          ((s!"a{i}", T) :: ps, g)
      let (ps, g) := params g 0 k
      let (R, g) := g.someTy []
      let name := s!"f{done.length}"
      let (fuel, g) := g.rand 12
      let (b, g) := g.body done ps (.ret R) (fuel + 1)
      helpers g (done ++ [{ name, params := ps, ret := R }]) (bodies ++ [(name, b)]) n
  let (hs, bodies, g) := helpers g [] [] count
  -- `main` calls each helper, then runs a body of its own
  let rec calls (g : Gen) (env : List (String × Ty)) : List Helper → S × Gen
    | [] =>
      let (fuel, g) := g.rand 16
      g.body hs env .fold fuel
    | h :: rest =>
      let rec args (g : Gen) : List (String × Ty) → List Op × Gen
        | [] => ([], g)
        | (_, T) :: ps =>
          let (o, g) := g.const T
          let (os, g) := args g ps
          (o :: os, g)
      let (as, g) := args g h.params
      let (x, g) := g.fresh "x"
      let (s, g) := calls g ((x, h.ret) :: env) rest
      (bindCall x h.ret h.name as s, g)
  let (mainBody, g) := calls g [] hs
  let sig (h : Helper) : KernelLitmus.Sig :=
    { params := h.params.map fun (x, T) => (x, .val, T), ret := .owned h.ret }
  { base with
    fns := base.fns ++ g.prims ++ hs.map (fun h => (h.name, sig h))
      ++ [("main", { params := [], ret := .owned u64 })]
    bodies := base.bodies ++ bodies ++ [("main", mainBody)] }

end Proverb.CoreSpec.Kernel.Fuzz

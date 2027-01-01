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

A program declares up to two structs and an enum, of scalar fields and
payloads, and has a few helper functions and `main`. A helper takes each
parameter by value, by `&` or by `&mut`, of a scalar type or one of those
declared, and returns one. Each body is a random chain of statements:
primitive operations on integers of every width and signedness and on
`bool` (wrapping arithmetic, bit operations and shifts, overflowing
arithmetic whose two halves are read, comparisons, negation, `not`,
conversions across width and signedness); tuples built and read by field;
structs and enums built, moved and passed; a struct's field read, or
written with the struct opened for it; an enum taken apart by `case`;
scalars written again, `&mut` parameters among them; branches on a `bool`;
calls of earlier helpers, lending distinct places; and loops of a few
rounds, nested up to two deep, which list every local their round may
write, a struct often by the one field of it that the round may. Each arm of a branch or `case` finishes the body on its own. `main`
calls every helper, then folds every integer it holds, struct fields
included, into one `u64` and returns it, since the test harness prints
only a scalar.

Operations that owe a proof (division, remainder, proved arithmetic),
arrays and element places, holds, and linear types are not generated yet.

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
  /-- A field of a struct read after the struct was moved. -/
  | useAfterMove
  /-- A struct declared before a loop, moved in its round. -/
  | moveInLoop
  /-- A local written in a loop's round and read after the loop, but not
  listed at the loop's head and exit. -/
  | unlistedWrite
  /-- A field of a local moved out in a loop's round, where the loop's exit
  lists another field of it. -/
  | unlistedField
  /-- One local lent by `&mut` twice to one call. -/
  | mutAlias
  /-- A local lent by `&` where the parameter is `&mut`. -/
  | argMode
  /-- A `break` out of a loop that is not there. -/
  | unknownLoop
  deriving Repr, BEq, Inhabited

def Mistake.all : List Mistake :=
  [.literal, .argType, .primSig, .readBeforeWrite, .unknownLocal, .arity, .resultType,
   .missingArm, .duplicateArm, .noField, .useAfterMove, .moveInLoop, .unlistedWrite,
   .mutAlias, .argMode, .unknownLoop, .unlistedField]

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
  | .useAfterMove => "use-after-move"
  | .moveInLoop => "move-in-loop"
  | .unlistedWrite => "unlisted-write"
  | .unlistedField => "unlisted-field"
  | .mutAlias => "mut-alias"
  | .argMode => "arg-mode"
  | .unknownLoop => "unknown-loop"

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
  | .useAfterMove => "core.check.unpack"
  | .moveInLoop => "core.check.move"
  | .unlistedWrite => "core.check.copy"
  | .unlistedField => "core.check.join"
  | .mutAlias => "core.check.apart"
  | .argMode => "core.check.call"
  | .unknownLoop => "core.check.loop"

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

/-- Declare a function with no body, as a fresh name. -/
def Gen.declare (g : Gen) (sig : KernelLitmus.Sig) : String × Gen :=
  let (f, g) := g.fresh "decl"
  (f, { g with prims := g.prims ++ [(f, sig)] })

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

/-- A body ends by returning a value of the function's result type; in
`main`, by folding every integer it holds into a `u64`; in a loop's body,
by stepping the loop's counter and going round again. -/
inductive Finish where
  | ret (T : Ty)
  | fold
  | next (l i : String)

/-- A helper function: its name, parameters and result. -/
structure Helper where
  name : String
  params : List (String × Mode × Ty)
  ret : Ty
  deriving Inhabited

/-- What a body is generated over. -/
structure Ctx where
  helpers : List Helper
  structs : List StructDecl
  enums : List EnumDecl
  /-- The locals and parameters a statement may read. -/
  env : List (String × Ty)
  /-- Not written: loop counters and `&` parameters. -/
  frozen : List String := []
  /-- Not moved: whatever was declared outside the innermost loop, and
  borrowed parameters. -/
  pinned : List String := []
  /-- The `&` and `&mut` parameters. -/
  borrowed : List String := []
  /-- The structs in `frozen` of which a statement may still write one field,
  with that field. -/
  parts : List (String × String) := []
  fin : Finish
  depth : Nat := 0

def u32 : Ty := .int 32 false false
def u64 : Ty := .int 64 false false

def isScalar (T : Ty) : Bool := isInt T || T == .bool

def Ctx.fields (c : Ctx) : Ty → Option (List (String × Ty))
  | .named n [] [] _ => (c.structs.find? (·.name == n)).map (·.fields)
  | _ => none

def Ctx.variants (c : Ctx) : Ty → Option (List (String × List Ty))
  | .named n [] [] _ => (c.enums.find? (·.name == n)).map (·.variants)
  | _ => none

/-- Whether `T` is a declared `Copy` struct or enum: a value of it passes
by copy, not by move. -/
def Ctx.isCopy (c : Ctx) : Ty → Bool
  | .named n [] [] _ =>
    (c.structs.find? (·.name == n)).map (·.copy) == some true
      || (c.enums.find? (·.name == n)).map (·.copy) == some true
  | _ => false

def Ctx.drop (c : Ctx) (x : String) : Ctx :=
  { c with env := c.env.filter (·.1 != x) }

/-- A scalar value of `T`: a local of that type in `env` other than
`avoid`, or a constant. -/
def Gen.operand (g : Gen) (c : Ctx) (T : Ty) (avoid : List String := []) : Op × Gen :=
  let locals := c.env.filter fun (x, U) => U == T && !avoid.contains x
  let (k, g) := g.rand 4
  if locals.isEmpty || k == 0 then g.const T
  else
    let (i, g) := g.rand 1000
    (.copy (loc (pick locals i).1), g)

/-- A scalar type with a value in `env` more often than not. -/
def Gen.someTy (g : Gen) (env : List (String × Ty)) : Ty × Gen :=
  let scalars := env.filter (isScalar ·.2)
  let (k, g) := g.rand 3
  let (i, g) := g.rand 1000
  if k != 0 && !scalars.isEmpty then ((pick scalars i).2, g)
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

/-- A parameter or result type: a scalar, or one of the program's structs
or enums now and then. -/
def Gen.anyTy (g : Gen) (c : Ctx) : Ty × Gen :=
  let named := c.structs.map (fun d => (.named d.name [] [] [] : Ty))
    ++ c.enums.map (fun d => (.named d.name [] [] [] : Ty))
  let (k, g) := g.rand 4
  let (i, g) := g.rand 1000
  if k == 0 && !named.isEmpty then (pick named i, g) else g.someTy []

/-- `x := f(args)`, `x` fresh of type `r`, then `rest`. -/
def bindCall (x : String) (r : Ty) (f : String) (args : List (Arg KTm KTy)) (rest : S) : S :=
  .var x r (.assign (loc x) (.call { callee := .fn f } args [] [] []) rest)

def vals (os : List Op) : List (Arg KTm KTy) := os.map .val

/-- A value of `T` to pass or return, with the statements that make it.
A scalar is a local or a constant. A struct or enum is a local moved, when
one may be, or one built here. -/
def Gen.value (g : Gen) (c : Ctx) (T : Ty) (avoid : List String := []) :
    (S → S) × Op × Ctx × Gen :=
  if isScalar T then let (o, g) := g.operand c T avoid; (id, o, c, g) else
  let movable := c.env.filter fun (x, U) => U == T && !c.pinned.contains x && !avoid.contains x
  let (k, g) := g.rand 2
  if k == 0 && !movable.isEmpty then
    let (i, g) := g.rand 1000
    let x := (pick movable i).1
    if c.isCopy T then (id, .copy (loc x), c, g) else (id, .move (loc x), c.drop x, g)
  else
    let (x, g) := g.fresh "s"
    let op : Op := if c.isCopy T then .copy (loc x) else .move (loc x)
    let rec ops (g : Gen) : List Ty → List Op × Gen
      | [] => ([], g)
      | U :: us => let (o, g) := g.operand c U avoid; let (os, g) := ops g us; (o :: os, g)
    match c.fields T, c.variants T with
    | some fs, _ =>
      let (os, g) := ops g (fs.map (·.2))
      (fun r => .var x T (.assign (loc x) (.struct T (fs.map (·.1) |>.zip os) []) r),
       op, c, g)
    | none, some vs =>
      let (i, g) := g.rand 1000
      let (v, us) := pick vs i
      let (os, g) := ops g us
      (fun r => .var x T (.assign (loc x) (.variant T v os []) r), op, c, g)
    | none, none => let (o, g) := g.const T; (id, o, c, g)

/-- A place of type `T` to lend, by `&mut` when `exclusive`: a local
other than `avoid`, or one made here. -/
def Gen.place (g : Gen) (c : Ctx) (T : Ty) (exclusive : Bool) (avoid : List String) :
    (S → S) × String × Ctx × Gen :=
  let ok := c.env.filter fun (x, U) =>
    U == T && !avoid.contains x && (!exclusive || !c.frozen.contains x)
  let (k, g) := g.rand 3
  if k != 0 && !ok.isEmpty then
    let (i, g) := g.rand 1000
    (id, (pick ok i).1, c, g)
  else
    let (wrap, o, c, g) := g.value c T avoid
    let (x, g) := g.fresh "p"
    (fun r => wrap (.var x T (.assign (loc x) (.use o) r)), x, { c with env := (x, T) :: c.env }, g)

/-- Fold the integers of `env`, and the integer fields of its structs,
into `acc`, `acc := acc * 31 + (x as u64)`, and return it. -/
def Gen.fold (g : Gen) (c : Ctx) : S × Gen :=
  let items : List (Place KTm KTy × Ty) := c.env.flatMap fun (x, T) =>
    if isInt T then [(loc x, T)]
    else ((c.fields T).getD []).filterMap fun (f, U) =>
      if isInt U then some (.field (loc x) f, U) else none
  let (mul, g) := g.prim (.arith .mul .wrapping) [u64, u64] u64
  let (add, g) := g.prim (.arith .add .wrapping) [u64, u64] u64
  let rec go (g : Gen) (acc : String) : List (Place KTm KTy × Ty) → S × Gen
    | [] => (.ret (.copy (loc acc)) [], g)
    | (p, T) :: xs =>
      let (x, g) := g.fresh "c"
      let (m, g) := g.fresh "m"
      let (a, g) := g.fresh "acc"
      let (conv, g) := if T == u64 then ("", g) else g.prim (.convert .wrapping) [T] u64
      let (rest, g) := go g a xs
      let tail := bindCall m u64 mul (vals [.copy (loc acc), .const (.int 31 64 false false)])
        (bindCall a u64 add (vals [.copy (loc m), .copy (loc x)]) rest)
      let s := if T == u64 then .var x u64 (.assign (loc x) (.use (.copy p)) tail)
        else bindCall x u64 conv (vals [.copy p]) tail
      (s, g)
  let (acc, g) := g.fresh "acc"
  let (rest, g) := go g acc items
  (.var acc u64 (.assign (loc acc) (.use (.const (.int 7 64 false false))) rest), g)

/-- A call of `h`, its result bound to a fresh local. Places lent are
chosen first, distinct from each other and from every local the call
reads, so that no argument overlaps another. -/
def Gen.call (g : Gen) (c : Ctx) (h : Helper) : (S → S) × Ctx × Gen :=
  -- the places lent, in parameter order
  let rec lent (g : Gen) (c : Ctx) (avoid : List String) :
      List (String × Mode × Ty) → List (Option (Arg KTm KTy)) × (S → S) × Ctx × List String × Gen
    | [] => ([], id, c, avoid, g)
    | (_, m, T) :: ps =>
      if m == .val then
        let (as, w, c, avoid, g) := lent g c avoid ps
        (none :: as, w, c, avoid, g)
      else
        let (w1, x, c, g) := g.place c T (m == .mut) avoid
        let (as, w2, c, avoid, g) := lent g c (x :: avoid) ps
        (some (if m == .mut then .mut (loc x) else .shr (loc x)) :: as, w1 ∘ w2, c, avoid, g)
  let (lents, w1, c, avoid, g) := lent g c [] h.params
  -- then the values
  let rec values (g : Gen) (c : Ctx) :
      List ((String × Mode × Ty) × Option (Arg KTm KTy)) → List (Arg KTm KTy) × (S → S) × Ctx × Gen
    | [] => ([], id, c, g)
    | (_, some a) :: ps => let (as, w, c, g) := values g c ps; (a :: as, w, c, g)
    | ((_, _, T), none) :: ps =>
      let (w1, o, c, g) := g.value c T avoid
      let (as, w2, c, g) := values g c ps
      (.val o :: as, w1 ∘ w2, c, g)
  let (args, w2, c, g) := values g c (h.params.zip lents)
  let (x, g) := g.fresh "x"
  (fun r => w1 (w2 (bindCall x h.ret h.name args r)), { c with env := (x, h.ret) :: c.env }, g)

/-- Plant mistake `m` here, then go on with `rest` over the locals given
it. The `return` of a wrong type is planted where a body finishes, not
here. -/
def Gen.planted (g : Gen) (m : Mistake) (c : Ctx) (rest : Gen → Ctx → S × Gen) : S × Gen :=
  let g := { g with plant := none }
  let (T, g) := g.someInt c.env
  let (z, g) := g.fresh "z"
  let with_ (x : String) (T : Ty) : Ctx := { c with env := (x, T) :: c.env }
  match m with
  | .literal =>
    -- Not at 128 bits: the compiler's Core holds a constant from `-2^127`
    -- to `2^128 - 1`, so one past `u128` could not even be read.
    let T : Ty := if width T == 128 then .int 64 (isSigned T) false else T
    let v : Int := if isSigned T then 2 ^ (width T - 1) else 2 ^ width T
    let (r, g) := rest g c
    (.var z T (.assign (loc z) (.use (.const (.int v (width T) (isSigned T) false))) r), g)
  | .argType =>
    let U : Ty := .int (if width T == 8 then 16 else 8) (isSigned T) false
    let (f, g) := g.prim (.arith .add .wrapping) [T, T] T
    let (a, g) := g.const U
    let (b, g) := g.operand c T
    let (r, g) := rest g (with_ z T)
    (bindCall z T f (vals [a, b]) r, g)
  | .primSig =>
    let (f, g) := g.prim (.arith .shl .wrapping) [T, .int 32 true false] T
    let (a, g) := g.operand c T
    let (r, g) := rest g (with_ z T)
    (bindCall z T f (vals [a, .const (.int 1 32 true false)]) r, g)
  | .readBeforeWrite =>
    let (w, g) := g.fresh "w"
    let (r, g) := rest g (with_ w T)
    (.var z T (.var w T (.assign (loc w) (.use (.copy (loc z))) r)), g)
  | .unknownLocal =>
    let (r, g) := rest g (with_ z T)
    (.var z T (.assign (loc z) (.use (.copy (loc "nowhere"))) r), g)
  | .arity =>
    let (f, g) := g.prim (.arith .add .wrapping) [T, T] T
    let (a, g) := g.operand c T
    let (b, g) := g.operand c T
    let (r, g) := rest g (with_ z T)
    (bindCall z T f (vals [a, b, b]) r, g)
  | .resultType => rest g c
  | .missingArm =>
    let (o, g) := g.operand c .bool
    let (yes, g) := rest g c
    (.case o z [("true", none, yes)], g)
  | .duplicateArm =>
    let (o, g) := g.operand c .bool
    let (yes, g) := rest g c
    let (no, g) := rest g c
    (.case o z [("true", none, yes), ("true", none, yes), ("false", none, no)], g)
  | .noField =>
    let (a, g) := g.operand c T
    let (t, g) := g.fresh "t"
    let (r, g) := rest g (with_ z T)
    (.var t (.tuple [T, T]) (.assign (loc t) (.tuple [a, a])
      (.var z T (.assign (loc z) (.use (.copy (.field (loc t) "2"))) r))), g)
  | .useAfterMove | .moveInLoop =>
    let M : Ty := .named "M0" [] [] []
    let (s, g) := g.fresh "s"
    let (t, g) := g.fresh "t"
    let make := fun r => .var s M (.assign (loc s) (.struct M [("f0", .const (.int 1 8 false false))] []) r)
    if m == .useAfterMove then
      let (r, g) := rest g (with_ z u8)
      (make (.var t M (.assign (loc t) (.use (.move (loc s)))
        (.var z u8 (.assign (loc z) (.use (.copy (.field (loc s) "f0"))) r)))), g)
    else
      let (l, g) := g.fresh "l"
      let (r, g) := rest g c
      (make (.loop l [] [] [] [] []
        (.var t M (.assign (loc t) (.use (.move (loc s))) (.endE t (.continue l [])))) r), g)
  | .unlistedWrite =>
    let (l, g) := g.fresh "l"
    let (t, g) := g.fresh "t"
    let (w, g) := g.fresh "w"
    -- two different values: the same one written back would be no mistake
    let a : Op := .const (.int 0 (width T) (isSigned T) false)
    let b : Op := .const (.int 1 (width T) (isSigned T) false)
    let (r, g) := rest g (with_ w T)
    (.var z T (.assign (loc z) (.use a)
      (.loop l [] [] [] [] []
        (.var t T (.assign (loc t) (.use b)
          (.clear (loc z) (.assign (loc z) (.use (.copy (loc t))) (.endE t (.break l []))))))
        (.var w T (.assign (loc w) (.use (.copy (loc z))) r)))), g)
  | .unlistedField =>
    let (l, g) := g.fresh "l"
    let (t, g) := g.fresh "t"
    let (v, g) := g.fresh "v"
    let a : Op := .const (.int 0 (width T) (isSigned T) false)
    let second := Place.field (loc t) "1"
    let (r, g) := rest g c
    -- The field is left moved-out. Another value there is a mistake too
    -- (`KernelLitmus.partCases`), but one Lean's kernel can take minutes to
    -- see among a random program's definitions.
    (.var t (.tuple [T, T]) (.assign (loc t) (.tuple [a, a])
      (.loop l [] [] [] [{ place := t, fields := ["0"], var := v }] []
        (.unpack (loc t) (.clear second (.break l []))) r)), g)
  | .mutAlias | .argMode =>
    let ps := if m == .mutAlias then [("a", Mode.mut, T), ("b", .mut, T)] else [("a", Mode.mut, T)]
    let (f, g) := g.declare { params := ps, ret := .owned (.tuple []) }
    let (u, g) := g.fresh "u"
    let (a, g) := g.const T
    let args : List (Arg KTm KTy) := if m == .mutAlias then [.mut (loc z), .mut (loc z)] else [.shr (loc z)]
    let (r, g) := rest g (with_ z T)
    (.var z T (.assign (loc z) (.use a) (bindCall u (.tuple []) f args r)), g)
  | .unknownLoop => (.break "nowhere" [], g)

/-- How a body finishes, by `c.fin`. -/
def Gen.finish (g : Gen) (c : Ctx) : S × Gen :=
  match g.plant, c.fin with
  | some .resultType, .ret T =>
    let g := { g with plant := none }
    -- a `bool` for any other result, a `u8` for a `bool` one
    let (o, g) := g.const (if T == .bool then .int 8 false false else .bool)
    (.ret o [], g)
  | some .resultType, .fold => ({ g with plant := none }.const .bool).map (.ret · []) id
  | _, .ret T => let (w, o, _, g) := g.value c T; (w (.ret o []), g)
  | _, .fold => g.fold c
  | _, .next l i =>
    let (add, g) := g.prim (.arith .add .wrapping) [u32, u32] u32
    let (t, g) := g.fresh "t"
    (bindCall t u32 add (vals [.copy (loc i), .const (.int 1 32 false false)])
      (.clear (loc i) (.assign (loc i) (.use (.copy (loc t))) (.continue l []))), g)

/-- End, before each `continue l` and `break l` in `s`, the locals declared
since the start of loop `l`'s round (`declared`, newest first): a loop goes
round, and leaves, with the locals it started with. -/
partial def closeRound (l : String) (declared : List String) : S → S
  | .var x T r => .var x T (closeRound l (x :: declared) r)
  | .assign p v r => .assign p v (closeRound l declared r)
  | .clear p r => .clear p (closeRound l declared r)
  | .unpack p r => .unpack p (closeRound l declared r)
  | .pack p ts r => .pack p ts (closeRound l declared r)
  | .endE x r => .endE x (closeRound l (declared.erase x) r)
  | .case o h arms => .case o h (arms.map fun (v, ys, b) =>
      (v, ys, closeRound l ((ys.getD []).reverse ++ declared) b))
  | .loop k ls ps is es eps body r =>
    .loop k ls ps is es eps (closeRound l declared body) (closeRound l declared r)
  | .continue k as =>
    if k == l then declared.foldr (fun x s => .endE x s) (.continue k as) else .continue k as
  | .break k as =>
    if k == l then declared.foldr (fun x s => .endE x s) (.break k as) else .break k as
  | s => s

/-- A random body of at most `fuel` steps over `c`. -/
partial def Gen.body (g : Gen) (c : Ctx) (fuel : Nat) : S × Gen :=
  if fuel == 0 then
    match g.plant with
    | some .resultType | none => g.finish c
    | some m => g.planted m c fun g c => g.finish c
  else
  let (here, g) := match g.plant with
    | some .resultType | none => (false, g)
    | some _ => let (k, g) := g.rand 4; (k == 0, g)
  if here then
    g.planted (g.plant.getD default) c fun g c => g.body c (fuel - 1)
  else
  let next (g : Gen) (x : String) (T : Ty) : S × Gen :=
    g.body { c with env := (x, T) :: c.env } (fuel - 1)
  let (kind, g) := g.rand 18
  match kind with
  | 0 | 1 | 2 =>
    -- wrapping arithmetic and bit operations
    let (T, g) := g.someInt c.env
    let (i, g) := g.rand 8
    let op := pick [ArithOp.add, .sub, .mul, .and, .or, .xor, .add, .sub] i
    let (a, g) := g.operand c T
    let (b, g) := g.operand c T
    let (f, g) := g.prim (.arith op .wrapping) [T, T] T
    let (x, g) := g.fresh "x"
    let (rest, g) := next g x T
    (bindCall x T f (vals [a, b]) rest, g)
  | 3 =>
    -- a shift by a count of any unsigned integer type (RFC 0033)
    let (T, g) := g.someInt c.env
    let (j, g) := g.rand 5
    let C : Ty := .int (pick [8, 16, 32, 64, 128] j) false false
    let (i, g) := g.rand 2
    let op := if i == 0 then ArithOp.shl else .shr
    let (a, g) := g.operand c T
    let (n, g) := g.rand (width T + 2)
    let (f, g) := g.prim (.arith op .wrapping) [T, C] T
    let (x, g) := g.fresh "x"
    let (rest, g) := next g x T
    (bindCall x T f (vals [a, .const (.int n (width C) (isSigned C) false)]) rest, g)
  | 4 =>
    -- overflowing arithmetic, both halves read
    let (T, g) := g.someInt c.env
    let (i, g) := g.rand 3
    let op := pick [ArithOp.add, .sub, .mul] i
    let (a, g) := g.operand c T
    let (b, g) := g.operand c T
    let P : Ty := .tuple [T, .bool]
    let (f, g) := g.prim (.arith op .overflowing) [T, T] P
    let (r, g) := g.fresh "r"
    let (x, g) := g.fresh "x"
    let (y, g) := g.fresh "y"
    let (rest, g) := g.body { c with env := (x, T) :: (y, .bool) :: c.env } (fuel - 1)
    (bindCall r P f (vals [a, b])
      (.var x T (.assign (loc x) (.use (.copy (.field (loc r) "0")))
        (.var y .bool (.assign (loc y) (.use (.copy (.field (loc r) "1"))) rest)))), g)
  | 5 =>
    -- a comparison
    let (T, g) := g.someInt c.env
    let (i, g) := g.rand 6
    let op := pick [CmpOp.eq, .ne, .lt, .le, .gt, .ge] i
    let (a, g) := g.operand c T
    let (b, g) := g.operand c T
    let (f, g) := g.prim (.cmp op) [T, T] .bool
    let (x, g) := g.fresh "b"
    let (rest, g) := next g x .bool
    (bindCall x .bool f (vals [a, b]) rest, g)
  | 6 =>
    -- a conversion across width and signedness
    let (T, g) := g.someInt c.env
    let (j, g) := g.rand 10
    let U := pick intTys j
    let (a, g) := g.operand c T
    let (f, g) := g.prim (.convert .wrapping) [T] U
    let (x, g) := g.fresh "x"
    let (rest, g) := next g x U
    (bindCall x U f (vals [a]) rest, g)
  | 7 =>
    -- `not` of a bool or an integer, or the negation of a signed integer
    let (T, g) := g.someTy c.env
    let (a, g) := g.operand c T
    let (f, g) := if isSigned T then g.prim (.neg .wrapping) [T] T else g.prim .not [T] T
    let (x, g) := g.fresh "x"
    let (rest, g) := next g x T
    (bindCall x T f (vals [a]) rest, g)
  | 8 =>
    -- a tuple built and read back by field
    let (A, g) := g.someTy c.env
    let (B, g) := g.someTy c.env
    let (a, g) := g.operand c A
    let (b, g) := g.operand c B
    let (t, g) := g.fresh "t"
    let (x, g) := g.fresh "x"
    let (y, g) := g.fresh "y"
    let P : Ty := .tuple [A, B]
    let (rest, g) := g.body { c with env := (y, A) :: (x, B) :: c.env } (fuel - 1)
    (.var t P (.assign (loc t) (.tuple [a, b])
      (.var x B (.assign (loc x) (.use (.copy (.field (loc t) "1")))
        (.var y A (.assign (loc y) (.use (.copy (.field (loc t) "0"))) rest))))), g)
  | 9 =>
    -- a branch: each arm finishes the body on its own
    let (o, g) := g.operand c .bool
    let (h, g) := g.fresh "h"
    let (yes, g) := g.body c (fuel / 2)
    let (no, g) := g.body c (fuel / 2)
    (.case o h [("true", none, yes), ("false", none, no)], g)
  | 10 =>
    -- a call of an earlier helper
    if c.helpers.isEmpty then g.body c (fuel - 1) else
    let (i, g) := g.rand 1000
    let (w, c, g) := g.call c (pick c.helpers i)
    let (rest, g) := g.body c (fuel - 1)
    (w rest, g)
  | 11 =>
    -- a scalar written again: a local, or a `&mut` parameter
    let ok := c.env.filter fun (x, T) => isScalar T && !c.frozen.contains x
    if ok.isEmpty then g.body c (fuel - 1) else
    let (i, g) := g.rand 1000
    let (x, T) := pick ok i
    let (a, g) := g.operand c T
    let (b, g) := g.operand c T
    let (f, g) := if T == .bool then g.prim (.arith .xor .wrapping) [T, T] T
      else g.prim (.arith .add .wrapping) [T, T] T
    let (t, g) := g.fresh "t"
    let (rest, g) := g.body c (fuel - 1)
    -- the new value first: once cleared, `x` cannot be read
    (bindCall t T f (vals [a, b]) (.clear (loc x) (.assign (loc x) (.use (.copy (loc t))) rest)), g)
  | 12 | 13 =>
    -- a struct or enum built
    if c.structs.isEmpty && c.enums.isEmpty then g.body c (fuel - 1) else
    let named := c.structs.map (fun d => (.named d.name [] [] [] : Ty))
      ++ c.enums.map (fun d => (.named d.name [] [] [] : Ty))
    let (i, g) := g.rand 1000
    let T := pick named i
    let (w, o, c, g) := g.value c T
    let (x, g) := g.fresh "s"
    let (rest, g) := g.body { c with env := (x, T) :: c.env } (fuel - 1)
    (w (.var x T (.assign (loc x) (.use o) rest)), g)
  | 14 =>
    -- a struct's field read
    let ok := c.env.filterMap fun (x, T) => (c.fields T).map ((x, ·))
    if ok.isEmpty then g.body c (fuel - 1) else
    let (i, g) := g.rand 1000
    let (s, fs) := pick ok i
    let (j, g) := g.rand 1000
    let (f, T) := pick fs j
    let (x, g) := g.fresh "x"
    let (rest, g) := next g x T
    (.var x T (.assign (loc x) (.use (.copy (.field (loc s) f))) rest), g)
  | 15 =>
    -- a struct's field written, the struct opened for it
    let ok := c.env.filterMap fun (x, T) =>
      if c.borrowed.contains x then none else
      match c.parts.lookup x with
      | some f => (c.fields T).map fun fs => (x, fs.filter (·.1 == f))
      | none => (c.fields T).map ((x, ·))
    if ok.isEmpty then g.body c (fuel - 1) else
    let (i, g) := g.rand 1000
    let (s, fs) := pick ok i
    let (j, g) := g.rand 1000
    let (f, T) := pick fs j
    let (a, g) := g.operand c T
    let (rest, g) := g.body c (fuel - 1)
    (.unpack (loc s) (.clear (.field (loc s) f) (.assign (.field (loc s) f) (.use a)
      (.pack (loc s) [] rest))), g)
  | 16 =>
    -- an enum taken apart, each arm finishing the body
    let ok := c.env.filterMap fun (x, T) =>
      if c.pinned.contains x then none else (c.variants T).map ((x, ·))
    if ok.isEmpty then g.body c (fuel - 1) else
    let (i, g) := g.rand 1000
    let (e, vs) := pick ok i
    let (h, g) := g.fresh "h"
    let c' := c.drop e
    let rec arms (g : Gen) : List (String × List Ty) →
        List (String × Option (List String) × S) × Gen
      | [] => ([], g)
      | (v, us) :: rest =>
        let rec binders (g : Gen) : List Ty → List (String × Ty) × Gen
          | [] => ([], g)
          | U :: us => let (y, g) := g.fresh "y"; let (ys, g) := binders g us; ((y, U) :: ys, g)
        let (ys, g) := binders g us
        let (body, g) := g.body { c' with env := ys ++ c'.env } (fuel / 2)
        let (more, g) := arms g rest
        ((v, some (ys.map (·.1)), body) :: more, g)
    let (as, g) := arms g vs
    (.case (.move (loc e)) h as, g)
  | _ =>
    -- a loop of a few rounds, counted by a `u32`
    if c.depth ≥ 2 then g.body c (fuel - 1) else
    let (l, g) := g.fresh "l"
    let (i, g) := g.fresh "i"
    let (b, g) := g.fresh "b"
    let (h, g) := g.fresh "h"
    let (n, g) := g.rand 4
    let (lt, g) := g.prim (.cmp .lt) [u32, u32] .bool
    let outer : Ctx := { c with env := (i, u32) :: c.env, frozen := i :: c.frozen }
    -- A struct's round may write one field of it only, the same one as in
    -- the loops around it.
    let rec part (g : Gen) : List (String × Ty) → List (String × String) × Gen
      | [] => (c.parts, g)
      | (x, T) :: xs =>
        let (ps, g) := part g xs
        match c.fields T with
        | some (f :: fs) =>
          if c.frozen.contains x then (ps, g) else
          let (one, g) := g.rand 2
          let (j, g) := g.rand 1000
          (if one == 0 then ps else (x, (pick (f :: fs) j).1) :: ps, g)
        | _ => (ps, g)
    let (parts, g) := part g c.env
    let inner : Ctx := { outer with
      frozen := parts.map (·.1) ++ outer.frozen, parts
      pinned := c.env.map (·.1) ++ c.pinned, fin := .next l i, depth := c.depth + 1 }
    let (round, g) := g.body inner (fuel / 2)
    let (rest, g) := g.body outer (fuel - 1)
    -- Every local the round may write is listed at the head and at the
    -- exit, its value a fresh variable there: all of them but the `&`
    -- parameters, which nothing writes. A struct it writes one field of is
    -- listed by that field.
    let places := i :: (c.env.map (·.1)).filter fun x => !(c.frozen.contains x && c.borrowed.contains x)
    let rec listed (g : Gen) : List String → List (Listed KTm) × Gen
      | [] => ([], g)
      | x :: xs => let (v, g) := g.fresh "v"; let (ls, g) := listed g xs; ({ place := x, fields := (parts.lookup x).toList, var := v } :: ls, g)
    let (head, g) := listed g places
    let (exit, g) := listed g places
    let test := closeRound l [] <|
      bindCall b .bool lt (vals [.copy (loc i), .const (.int (n + 1) 32 false false)])
        (.case (.copy (loc b)) h [("true", none, round), ("false", none, .break l [])])
    (.var i u32 (.assign (loc i) (.use (.const (.int 0 32 false false)))
      (.loop l head [] [] exit [] test rest)), g)

/-- Up to two structs and one enum, of scalar fields and payloads, and
sometimes a `Big` of five `u64`s, over four words, `Copy` now and then,
so that large values pass by move and by copy. -/
def Gen.decls (g : Gen) : List StructDecl × List EnumDecl × Gen :=
  let rec tys (g : Gen) (pre : String) (i : Nat) : Nat → List (String × Ty) × Gen
    | 0 => ([], g)
    | k + 1 =>
      let (T, g) := g.someTy []
      let (ts, g) := tys g pre (i + 1) k
      ((s!"{pre}{i}", T) :: ts, g)
  let (ns, g) := g.rand 3
  let rec structs (g : Gen) (i : Nat) : Nat → List StructDecl × Gen
    | 0 => ([], g)
    | k + 1 =>
      let (n, g) := g.rand 3
      let (fs, g) := tys g "f" 0 (n + 1)
      let (ds, g) := structs g (i + 1) k
      ({ name := s!"S{i}", fields := fs, plain := true } :: ds, g)
  let (ss, g) := structs g 0 ns
  let (big, g) := g.rand 3
  let bigDecl : StructDecl := { name := "Big", fields := [("f0", u64), ("f1", u64), ("f2", u64), ("f3", u64), ("f4", u64)], plain := true, copy := big == 1 }
  let ss := if big == 2 then ss else ss ++ [bigDecl]
  let (ne, g) := g.rand 2
  let rec variants (g : Gen) (i : Nat) : Nat → List (String × List Ty) × Gen
    | 0 => ([], g)
    | k + 1 =>
      let (n, g) := g.rand 3
      let (ps, g) := tys g "p" 0 n
      let (vs, g) := variants g (i + 1) k
      ((s!"V{i}", ps.map (·.2)) :: vs, g)
  let (es, g) := if ne == 0 then ([], g) else
    let (n, g) := g.rand 2
    let (vs, g) := variants g 0 (n + 2)
    ([{ name := "E0", variants := vs, plain := true }], g)
  (ss, es, g)

/-- The program of `seed`, with `plant` planted in it: up to two structs
and an enum, up to four helpers, each calling only earlier ones, and
`main`. -/
def program (base : Program) (seed : Nat) (plant : Option Mistake := none) : Program :=
  let g : Gen := { seed := seed * 2654435761 + 1, plant }
  let (structs, enums, g) := g.decls
  -- the struct the mistakes about moves are planted with
  let structs := if plant == some .useAfterMove || plant == some .moveInLoop then
      structs ++ [{ name := "M0", fields := [("f0", .int 8 false false)], plain := true }]
    else structs
  let top : Ctx := { helpers := [], structs, enums, env := [], fin := .fold }
  let (count, g) := g.rand 5
  let rec helpers (g : Gen) (done : List Helper) (bodies : List (String × S)) :
      Nat → List Helper × List (String × S) × Gen
    | 0 => (done, bodies, g)
    | n + 1 =>
      let (k, g) := g.rand 4
      let rec params (g : Gen) (i : Nat) : Nat → List (String × Mode × Ty) × Gen
        | 0 => ([], g)
        | m + 1 =>
          let (T, g) := g.anyTy top
          let (j, g) := g.rand 5
          let mode : Mode := if j == 0 then .shr else if j == 1 then .mut else .val
          let (ps, g) := params g (i + 1) m
          ((s!"a{i}", mode, T) :: ps, g)
      let (ps, g) := params g 0 k
      let (R, g) := g.anyTy top
      let name := s!"f{done.length}"
      let (fuel, g) := g.rand 12
      let byRef := ps.filter (·.2.1 != .val) |>.map (·.1)
      let c : Ctx := { top with
        helpers := done, env := ps.map fun (x, _, T) => (x, T),
        frozen := ps.filter (·.2.1 == .shr) |>.map (·.1),
        pinned := byRef, borrowed := byRef, fin := .ret R }
      let (b, g) := g.body c (fuel + 1)
      helpers g (done ++ [{ name, params := ps, ret := R }]) (bodies ++ [(name, b)]) n
  let (hs, bodies, g) := helpers g [] [] count
  -- `main` calls each helper, then runs a body of its own
  let rec calls (g : Gen) (c : Ctx) : List Helper → S × Gen
    | [] => let (fuel, g) := g.rand 16; g.body c fuel
    | h :: rest =>
      let (w, c, g) := g.call c h
      let (s, g) := calls g c rest
      (w s, g)
  let (mainBody, g) := calls g { top with helpers := hs } hs
  let sig (h : Helper) : KernelLitmus.Sig :=
    { params := h.params, ret := .owned h.ret }
  { base with
    structs := base.structs ++ structs
    enums := base.enums ++ enums
    fns := base.fns ++ g.prims ++ hs.map (fun h => (h.name, sig h))
      ++ [("main", { params := [], ret := .owned u64 })]
    bodies := base.bodies ++ bodies ++ [("main", mainBody)] }

end Proverb.CoreSpec.Kernel.Fuzz

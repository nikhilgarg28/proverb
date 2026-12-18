import Proverb.CoreSpec.Rules

/-!
# Chapter 13 core, as specified: an executable checker

`checkFn` decides `FnChecks` for a logic and declarations whose judgements
are decidable. It follows `CoreSpec.Rules` constructor by constructor: each
function here is named after the relation it decides and takes the same
arguments. Where the relation chooses something that the syntax does not
write, the checker computes it:

- a fresh variable (the final content of a `&mut` argument, the result of a
  call) is the next unused name `%n`;
- the locals that merge as unavailable at a join point are those that
  differ at some jump to it, and for a loop head the least set that is
  stable under checking the body;
- the holds an accessor passes to its caller are released innermost first.

That the checker implies the relation is not proved here.
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]

deriving instance BEq for RProj
deriving instance BEq for RPlace
deriving instance BEq for CTy
deriving instance BEq for Bound
deriving instance BEq for TyParam
deriving instance BEq for Callee
deriving instance BEq for Target
deriving instance BEq for Content
deriving instance BEq for Local
deriving instance BEq for PermVar
deriving instance BEq for Inst
deriving instance BEq for HoldKind
deriving instance BEq for Hold

/-- The judgements of the logic and the declarations, decided
(`Logic.hasType`, `Logic.conv`, `Logic.convTy`, and the predicates of
`Decls`). -/
structure Oracle (Tm LT : Type) where
  hasType : List (String × LT) → Tm → LT → Bool
  conv : List (String × LT) → List Tm → LT → LT → Bool
  convTy : List (String × LT) → List Tm → CTy Tm LT → CTy Tm LT → Bool
  /-- `Logic.same`. -/
  same : List (String × LT) → Tm → Tm → Bool := fun _ _ _ => false
  implements : CTy Tm LT → Bound Tm LT → Bool
  copy : CTy Tm LT → Bool
  plain : CTy Tm LT → Bool
  /-- `Decls.anyType`. -/
  anyType : CTy Tm LT → Bool := fun _ => true
  droppable : CTy Tm LT → Bool
  dependedOn : CTy Tm LT → String → Bool
  destructible : CTy Tm LT → Bool
  /-- Declared `!Discard` (`Decls.linear`). -/
  linear : CTy Tm LT → Bool := fun _ => false
  complete : CTy Tm LT → Bool
  erasable : CTy Tm LT → Bool
  root : LT → Bool
  /-- `Decls.sealedFrom`. -/
  sealedFrom : CTy Tm LT → Option String → Bool := fun _ _ => false
  /-- `Decls.phantom`. -/
  phantom : CTy Tm LT → Bool := fun _ => false
  /-- `Decls.norm`. -/
  norm : CTy Tm LT → CTy Tm LT := id
  /-- The holes (`none`) and current values (`some x`) a term or a type
  holds, by id (`elab.hole`). A checked program has none. -/
  holes : Tm → List (Nat × Option String) := fun _ => []
  holesTy : LT → List (Nat × Option String) := fun _ => []
  /-- Write found terms in place of holes and current values, by id. -/
  fill : List (Nat × Tm) → Tm → Tm := fun _ t => t
  fillTy : List (Nat × Tm) → LT → LT := fun _ A => A
  /-- The id of a term that is a hole. -/
  hole? : Tm → Option Nat := fun _ => none
  /-- The term that names a logical variable. -/
  var : String → Option Tm := fun _ => none
  /-- A hole's first step (`logic.hole`): the newest fact in `L` whose type
  is the one wanted, up to evaluation. -/
  solve : List (String × LT) → LT → Option Tm := fun _ _ => none

/-- A rejection: the rule that rejects, the statement it rejects, and the
rest of the message. `decl` names the function whose body or signature is
rejected, empty for a rejection of the program as a whole. `path` locates the statement in the function body:
`[n]` is the `n`th statement of the body's chain (from 0), and
`n :: i :: p` is the statement at `p` in child `i` of the `n`th statement,
where a `case`'s children are its arms in order and a `join`'s or
`loop`'s are its body (0) and its rest (1). An error outside any statement
has the empty path. -/
structure CoreError where
  decl : String := ""
  rule : String
  path : List Nat := []
  detail : String
  deriving Repr, BEq

def err (rule detail : String) : CoreError := { rule, detail }

instance : ToString CoreError :=
  ⟨fun e => (if e.decl.isEmpty then "" else s!"{e.decl}: ") ++ s!"{e.rule}: {e.detail}"⟩

namespace CoreError
/-- The error seen from the statement before: one further along the chain. -/
def next (e : CoreError) : CoreError :=
  match e.path with
  | n :: p => { e with path := (n + 1) :: p }
  | [] => e
/-- The error seen from the statement whose child `i` raised it. -/
def child (i : Nat) (e : CoreError) : CoreError := { e with path := 0 :: i :: e.path }
/-- The error as one of the function `f`'s. -/
def inDecl (f : String) (e : CoreError) : CoreError := { e with decl := f }
/-- The error as the declaration `d`'s, unless a declaration already owns it. -/
def orDecl (d : String) (e : CoreError) : CoreError := if e.decl.isEmpty then { e with decl := d } else e
/-- An error raised by a statement itself. -/
def here (e : CoreError) : CoreError := if e.path.isEmpty then { e with path := [0] } else e
end CoreError

/-- A rejection, with the rule that rejects. -/
abbrev Chk := Except CoreError

/-- The next fresh name, and for each jump to a join point being checked,
the locals found to differ from the join point's and the locals moved-out
there. -/
structure Gen (Tm LT : Type) where
  next : Nat := 0
  diffs : List (String × List String × List String × List (String × Content Tm LT)) := []
  /-- Filling (`elab.hole`): holes and current values are resolved where
  they stand, and what each resolved to is listed by id. Otherwise a
  program holding one is rejected. -/
  filling : Bool := false
  fills : List (Nat × Tm) := []

abbrev M (Tm LT : Type) := StateT (Gen Tm LT) Chk

def need (b : Bool) (why : CoreError) : Chk Unit := if b then pure () else throw why

variable (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT)

/-! ## Places apart -/

/-- `PathSep`, or `none` where no constructor applies. -/
def pathSep : List (RProj Tm) → List (RProj Tm) → Option (Sep LT)
  | [], _ => some .overlap
  | _, [] => some .overlap
  | a :: p, b :: q =>
    if a = b then pathSep p q
    else
      match a, b with
      | .field _, .field _ => some .disjoint
      | .elem i, .elem j => some (.given (K.ne i j))
      | .elem i, .range lo hi => some (.given (K.outside i lo hi))
      | .range lo hi, .elem i => some (.given (K.outside i lo hi))
      | .range lo1 hi1, .range lo2 hi2 => some (.given (K.rangesApart lo1 hi1 lo2 hi2))
      | _, _ => none

/-- `PlaceSep`. -/
def placeSep (a b : RPlace Tm) : Option (Sep LT) :=
  if a.root = b.root then pathSep K a.path b.path else some .disjoint

/-- `Overlaps`. -/
def overlaps (a b : RPlace Tm) : Bool :=
  match placeSep K a b with
  | some .disjoint => false
  | _ => true

/-- `State.exclusive`. -/
def exclusive (S : State Tm LT) (p : RPlace Tm) : Bool :=
  match p.root with
  | .stat _ => false
  | .loc x =>
    match S.lookup x with
    | none => false
    | some l =>
      !l.content.sharedOpenOn p.path &&
      match l.access with
      | .owned => true
      | .lent e => e
      | .yielded es =>
        match p.path.head? with
        | some (.field f) => (es.zipIdx.any fun e => e.1 && toString e.2 == f)
        | _ => false

/-- `State.canRead`. -/
def canRead (S : State Tm LT) (p : RPlace Tm) : Bool :=
  S.held.all fun e => !overlaps K e.1 p || e.2 == .shr

/-- `State.canWrite`. -/
def canWrite (S : State Tm LT) (p : RPlace Tm) : Bool :=
  (S.held.all fun e => !overlaps K e.1 p) && exclusive S p

/-! ## Reading and writing a place -/

def elemTy : CTy Tm LT → Option (CTy Tm LT)
  | .array U _ => some U
  | .slice U => some U
  | _ => none

/-- The payload of a variant of an enum or a union type. -/
def payloadOf (T : CTy Tm LT) (v : String) : Option (List (CTy Tm LT)) :=
  match D.variants T with
  | some vs => vs.lookup v
  | none =>
    match D.union T with
    | some vs => vs.lookup v
    | none => none

/-- `Through`. -/
def through : CTy Tm LT → List (RProj Tm) → Bool
  | _, [] => true
  | T, .field f :: π =>
    match D.fieldsOf T with
    | some fs =>
      match fs.lookup f with
      | some U => !O.dependedOn T f && through U π
      | none => false
    | none => false
  | T, .elem _ :: π =>
    match elemTy T with
    | some U => through U π
    | none => false
  | T, .range _ _ :: π =>
    match elemTy T with
    | some U => through (.slice U) π
    | none => false
  | T, .payload v :: π =>
    match payloadOf D T v with
    | some Us => through (.tuple Us) π
    | none => false
  | _, .any :: _ => false

/-- `Replace`. -/
def replace : CTy Tm LT → Content Tm LT → List (RProj Tm) → Content Tm LT →
    Chk (Content Tm LT)
  | _, _, [], c' => pure c'
  | _, .opened fs ob, .field f :: π, c' =>
    match fs.lookup f with
    | some (U, c) => do
      let c1 ← replace U c π c'
      pure (.opened (fs.map fun e => if e.1 = f then (f, U, c1) else e) ob)
    | none => throw (err "core.syntax.places" s!"the open place has no field {f}")
  | _, .anyOpen m t U c, .any :: π, c' => do
    let c1 ← replace U c π c'
    pure (.anyOpen m t U c1)
  | T, .whole t, j :: π, .whole v =>
    if through D O T (j :: π) then pure (.whole (withPath K D T t (j :: π) v))
    else throw (err "core.check.call.part" "the path leaves the value or goes through a field a sibling's type mentions")
  | _, _, _, _ => throw (err "core.check.move" "a part of a whole value is not moved-out or opened; unpack first")

/-- `Writes`. -/
def writesHere (S : State Tm LT) (p : RPlace Tm) (c : Content Tm LT) : Chk (State Tm LT) :=
  match p.root with
  | .stat x => throw (err "core.check.static" s!"the static {x} is not written")
  | .loc x =>
    match S.lookup x with
    | none => throw (err "core.ctx" s!"no local {x}")
    | some l => do
      let c1 ← replace K D O l.ty l.content p.path c
      pure ((S.setContent x c1).forget p)

/-- `Writes`: a write through a payload a `case` fixed first sets the place
to the arm's value of it. -/
def writes (S : State Tm LT) (p : RPlace Tm) (c : Content Tm LT) : Chk (State Tm LT) :=
  match S.payloadUnder p with
  | none => writesHere K D O S p c
  | some e => do
    let S0 ← writesHere K D O S e.1 (.whole e.2.2)
    writesHere K D O S0 p c

/-- `WritesAll`. -/
def writesAll (S : State Tm LT) : List (RPlace Tm × Tm) → Chk (State Tm LT)
  | [] => pure S
  | (p, t) :: rest => do
    let S1 ← writes K D O S p (.whole t)
    writesAll S1 rest

/-- `ConstOk`: the type of a constant. -/
def constTy : Const → Chk (CTy Tm LT)
  | .int n w false z => do
    need (decide (0 ≤ n ∧ n < 2 ^ w)) (err "core.check.literal" "the integer is out of range")
    pure (.int w false z)
  | .int n w true z => do
    need (decide (0 < w ∧ -(2 ^ (w - 1)) ≤ n ∧ n < 2 ^ (w - 1)))
      (err "core.check.literal" "the integer is out of range")
    pure (.int w true z)
  | .bool _ => pure .bool
  | .char c => do
    need (decide (c < 0xD800 ∨ (0xDFFF < c ∧ c < 0x110000)))
      (err "core.check.literal" "not a Unicode scalar value")
    pure .char
  | .unit => pure (.tuple [])
  | .str _ => pure .str

/-- The width and signedness of an integer type. -/
def CTy.intOf? : CTy Tm LT → Option (Nat × Bool)
  | .int w s _ => some (w, s)
  | _ => none

/-- `a` and `b` are one scalar type that has an order: an integer type,
`bool` or `char`. -/
def sameScalar : CTy Tm LT → CTy Tm LT → Bool
  | .int w s z, .int w' s' z' => w == w' && s == s' && z == z'
  | .bool, .bool | .char, .char => true
  | _, _ => false

/-- The signature has the shape of the primitive operation
(`core.check.prim`): runtime parameters by value, one proof entry in
`needs` (after the parameters it mentions) exactly when the operation is
proved, no generic group, no permissions, no type parameters,
and the operation's types. A shift's amount may be any unsigned integer type (RFC 0033). An
overflowing operation returns its wrapped result and a `bool`. Each
operation takes the modes it has: `+`, `-`, `*`, `<<`, negation and
conversion all three; division and remainder only `proved`, since a zero
divisor has no wrapped result; `&`, `|`, `^` and `>>` only `wrapping`,
since they never leave the type and their wrapped result is exact. It
has no `gives`: what it gives is its result's definition (`Kernel.primValue`),
not a statement taken on trust. -/
def memOpOk (op : MemOp) (sig : FnSig Tm LT) : Bool :=
  let ptr (T : String) : CTy Tm LT → Bool
    | .ptr (.param a) => a == T
    | _ => false
  let isParam (T : String) : CTy Tm LT → Bool
    | .param a => a == T
    | _ => false
  let usize : CTy Tm LT → Bool
    | .int _ false true => true
    | _ => false
  let unit : Result Tm LT → Bool
    | .owned (.tuple [] ..) => true
    | _ => false
  let byVal := sig.params.all (·.2.1 == Mode.val)
  !sig.erased && !sig.cAbi &&
  match op, sig.typeParams.map (·.name), sig.params.map (fun (_, m, t) => (m, t)) with
  | .load, [T], [(Mode.val, p)] | .take, [T], [(Mode.val, p)] =>
    ptr T p && (match sig.ret with | .owned r => isParam T r | _ => false)
  | .store, [T], [(Mode.val, p), (Mode.val, v)] => ptr T p && isParam T v && unit sig.ret
  | .copy, [T], [s, d, n] | .move, [T], [s, d, n] =>
    byVal && ptr T s.2 && ptr T d.2 && usize n.2 && unit sig.ret
  | .writeBytes, [T], [d, b, n] =>
    byVal && ptr T d.2 && b.2 == .int 8 false false && usize n.2 && unit sig.ret
  | .via, [T, P], [(Mode.val, p), (Mode.shr, c)] =>
    ptr T p && isParam P c && (match sig.ret with | .places [(false, r)] => isParam T r | _ => false)
  | .viaMut, [T, P], [(Mode.val, p), (Mode.mut, c)] =>
    ptr T p && isParam P c && (match sig.ret with | .places [(true, r)] => isParam T r | _ => false)
  | .sizeOf, [_], [] | .alignOf, [_], [] =>
    match sig.ret with | .owned r => usize r | _ => false
  | _, _, _ => false

def intrinsicOk (i : Intrinsic) (sig : FnSig Tm LT) : Bool :=
  -- A memory operation (`mach.model`) is checked for its runtime shape; its
  -- contract is its declaration's.
  if let .mem op := i then memOpOk op sig else
  let proofs (m : OpMode) := if m == .proved then 1 else 0
  let result (m : OpMode) (a r : CTy Tm LT) : Bool :=
    if m == .overflowing then
      match r with
      | .tuple [v, .bool] .. => sameScalar v a
      | _ => false
    else sameScalar r a
  let ins := sig.params.map (·.2)
  ins.all (·.1 == .val) && sig.needs.all (fun q => !q.perm && q.mode == .val) && !sig.erased &&
  sig.generic.isEmpty && sig.gives.isEmpty &&
  match i, sig.typeParams, ins.map (·.2), sig.ret with
  | .drop, [T], [CTy.param a], .owned (.tuple [] ..) =>
    a == T.name && T.bounds.isEmpty && sig.needs.isEmpty && sig.gives.isEmpty
  | _, _ :: _, _, _ => false
  | _, [], _, _ =>
  match i, ins.map (·.2), sig.ret with
  -- `&`, `|` and `^` on `bool` (`ops.int.bits`), exact
  | .arith op .wrapping, [CTy.bool, CTy.bool], .owned CTy.bool =>
    (op == .and || op == .or || op == .xor) && sig.needs.isEmpty
  | .arith op m, [a, b], .owned r =>
    a.intOf?.isSome && result m a r && sig.needs.length == proofs m &&
      (if op == .shl || op == .shr then (b.intOf?.map (·.2)) == some false else sameScalar a b) &&
      (match op with
       | .add | .sub | .mul | .shl => true
       | .div | .rem => m == .proved
       | .and | .or | .xor | .shr => m == .wrapping)
  | .cmp _, [a, b], .owned .bool => sameScalar a b && sig.needs.isEmpty
  | .not, [a], .owned r =>
    sameScalar r a && (a.intOf?.isSome || a matches .bool) && sig.needs.isEmpty
  | .neg m, [a], .owned r =>
    result m a r && (a.intOf?.map (·.2)) == some true && sig.needs.length == proofs m
  | .charFrom, [.int 32 false false], .owned .char => sig.needs.length == 1
  | .charCode, [.char], .owned (.int 32 false false) => sig.needs.isEmpty
  | .floatBits, [.float w], .owned (.int v false false)
  | .floatBits, [.int v false false], .owned (.float w) =>
    sig.needs.isEmpty && w == v && (w == 32 || w == 64)
  | .convert m, [a], .owned r =>
    let v := if m == .overflowing then (match r with | .tuple [v, .bool] => v | _ => .bool) else r
    a.intOf?.isSome && v.intOf?.isSome && (m != .overflowing || r matches .tuple [_, .bool] ..) &&
      sig.needs.length == proofs m
  -- Total: counts give `u32`; a rotation takes a `u32` count.
  | .bits op, ins, .owned r => sig.needs.isEmpty &&
    match op, ins with
    | .countOnes, [a] | .countZeros, [a] | .leadingZeros, [a] | .trailingZeros, [a] =>
      a.intOf?.isSome && r == .int 32 false false
    | .rotateLeft, [a, n] | .rotateRight, [a, n] =>
      a.intOf?.isSome && sameScalar r a && n == .int 32 false false
    | .swapBytes, [a] => a.intOf?.isSome && sameScalar r a
    | _, _ => false
  -- `[u8; W/8]` and the integer of width `W`.
  | .bytes op, [a], .owned r =>
    let bytes (t : CTy Tm LT) (w : Nat) : Bool := match t with
      | .array (.int 8 false false) (.lit n) => n == w / 8
      | _ => false
    sig.needs.isEmpty &&
    match op with
    | .toLe | .toBe => (a.intOf?.map fun (w, _) => bytes r w) == some true
    | .fromLe | .fromBe => (r.intOf?.map fun (w, _) => bytes a w) == some true
  | _, _, _ => false

/-- `IndicesOk`. -/
def indices (L : List (String × LT)) : Inst Tm LT → List Tm → List (String × LT) →
    Chk (Inst Tm LT)
  | σ, [], [] => pure σ
  | σ, t :: ts, (y, A) :: ps => do
    need (O.hasType L t (K.subst σ A)) (err "core.check.call" s!"the index for {y} does not check")
    indices L (σ.bind y t) ts ps
  | _, _, _ => throw (err "core.check.call" "the number of logical indices differs")

/-- The open names (`State.openName`). -/
def openNames (S : State Tm LT) : List String :=
  S.openParams ++ S.opened.map Prod.fst ++
    (S.logic.map Prod.fst).filter (!S.closedVars.contains ·)

def mentionsName (T : CTy Tm LT) (x : String) : Bool :=
  T.mentions x (K.occursTm x) (K.occurs x)

/-- `TyClosed`. -/
def tyClosed (S : State Tm LT) (T : CTy Tm LT) : Bool := (openNames S).all fun x => !mentionsName K T x

/-- `TmClosed`. -/
def tmClosed (S : State Tm LT) (t : Tm) : Bool := (openNames S).all fun x => !K.occursTm x t

/-- `ClosedArgs`. -/
def closedArgs (S : State Tm LT) (fs : FnSig Tm LT) (f : Target Tm LT) : Chk Unit := do
  need ((fs.typeParams.zip f.types).all fun e => !fs.closed.contains e.1.name || tyClosed K S e.2)
    (err "core.any.witness" "the type argument for a Closed parameter is not closed")
  need ((fs.generic.zip f.indices).all fun e => !fs.closed.contains e.1.1 || tmClosed K S e.2)
    (err "core.any.witness" "the index for a Closed parameter is not closed")

/-- `ClosedGives`. -/
def closedGives (S : State Tm LT) (closed : List String) (args : List (LArg Tm LT))
    (gives : List (String × LT)) : Bool :=
  (args.zip gives).all fun e => !closed.contains e.2.1 || match e.1 with
    | .term t => tmClosed K S t
    | _ => true

/-- `Instantiates`. -/
def instantiate (L : List (String × LT)) (typeParams : List (TyParam Tm LT))
    (generic : List (String × LT)) (f : Target Tm LT) : Chk (Inst Tm LT) := do
  need (f.types.length == typeParams.length) (err "core.check.call" "the number of type arguments differs")
  let types := (typeParams.map TyParam.name).zip f.types
  let σ ← indices K O L { types, params := typeParams } f.indices generic
  need ((typeParams.zip f.types).all fun e => e.1.bounds.all fun b => O.implements e.2 (K.substBound σ b))
    (err "core.check.trait" "a type argument does not meet its bound")
  need ((typeParams.zip f.types).all fun e => !e.1.phantom || O.phantom e.2)
    (err "types.class.phantom" "a type argument bounded Phantom has a runtime representation")
  pure σ

def Operand.isMove : Operand Tm LT → Bool
  | .move _ => true
  | _ => false

/-- The width of an unsigned integer type, which an index has
(`core.check.element`). -/
def unsignedWidth : CTy Tm LT → Option Nat
  | .int w false _ => some w
  | _ => none

/-- The current values the holes `hs` name, read where they stand: each
`now i x` is the content of `x`, which must be whole and readable (`logic.capture`).
They are listed by id. -/
def nowsHere (S : State Tm LT) (hs : List (Nat × Option String)) : M Tm LT (List (Nat × Tm)) := do
  let g ← get
  need (hs.isEmpty || g.filling)
    (err "core.syntax.terms" "a proof or a value is left for elaboration to fill in")
  let vs ← hs.filterMapM fun
    | (i, some x) => match S.lookup x with
      | some { content := .whole t, .. } => do
        need (canRead K S ⟨.loc x, []⟩) (err "core.check.hold" s!"{x} is held by &mut where its value is read")
        pure (some (i, t))
      | _ => throw (err "core.syntax.terms" s!"{x} is not whole where its value is read")
    | (_, none) => pure none
  modify fun g => { g with fills := g.fills ++ vs }
  pure vs

/-- A type written in a statement, with its current values filled in. -/
def tyHere (S : State Tm LT) (A : LT) : M Tm LT LT := do
  let vs ← nowsHere K S (O.holesTy A)
  pure (O.fillTy vs A)

/-- A join point's or loop's parameters, their current values read where
it is declared; a listed place's current value is its listed variable,
which each arrival binds to the place's content there (`core.check.join`). -/
def paramsHere (S : State Tm LT) (listed : List (Listed Tm))
    (ps : List (String × LT)) : M Tm LT (List (String × LT)) :=
  ps.mapM fun (x, A) => do
    let hs := O.holesTy A
    let isListed (h : Nat × Option String) : Bool :=
      match h.2 with
      | some y => listed.any (·.place == y)
      | none => false
    let mine := (hs.filter isListed).filterMap fun
      | (i, some y) => (listed.find? (·.place == y)).bind fun xv => (O.var xv.var).map ((i, ·))
      | _ => none
    modify fun g => { g with fills := g.fills ++ mine }
    let vs ← nowsHere K S (hs.filter (! isListed ·))
    pure (x, O.fillTy (mine ++ vs) A)

/-- A term written where a term of type `A` is wanted, with its current
values filled in and, when it is a hole, the proof found for it
(`elab.hole`). Whether it checks is left to the caller. -/
def termHere (S : State Tm LT) (t : Tm) (A : LT) : M Tm LT Tm := do
  let vs ← nowsHere K S (O.holes t)
  let t := O.fill vs t
  match O.hole? t with
  | some i =>
    -- A place is read more than once (its uses, then its value): a hole
    -- already filled keeps its proof.
    if let some p := (← get).fills.lookup i then return p
    let some p := O.solve S.logic A
      | throw (err "elab.hole" "no fact in scope proves what the hole needs")
    modify fun g => { g with fills := g.fills ++ [(i, p)] }
    pure p
  | none => pure t

/-- `ApartFrom`: the proofs left after one use is set against the later
ones. -/
def apartFrom (S : State Tm LT) (a : RPlace Tm × Mode) :
    List (RPlace Tm × Mode) → List Tm → M Tm LT (List Tm)
  | [], us => pure us
  | b :: rest, us =>
    if a.2 == .shr && b.2 == .shr then apartFrom S a rest us
    else
      match placeSep K a.1 b.1, us with
      | some .disjoint, us => apartFrom S a rest us
      | some (.given P), u :: us' => do
        let u ← termHere K O S u P
        need (O.hasType S.logic u P) (err "core.check.apart" "the proof does not show the places apart")
        apartFrom S a rest us'
      | some (.given _), [] => throw (err "core.check.apart" "two places overlap and no proof is given")
      | _, _ => throw (err "core.check.apart" "two places overlap")

/-- `ApartAll`. -/
def apartAll (S : State Tm LT) : List (RPlace Tm × Mode) → List Tm → M Tm LT Unit
  | [], [] => pure ()
  | [], _ :: _ => throw (err "core.check.apart" "a proof is given for no pair")
  | a :: rest, us => do
    let us' ← apartFrom K O S a rest us
    apartAll S rest us'

mutual
/-- `PlaceOk`. -/
def place (S : State Tm LT) : Place Tm LT → M Tm LT (RPlace Tm × CTy Tm LT × Content Tm LT)
  | .loc x =>
    match S.lookup x with
    | some l => pure (⟨.loc x, []⟩, l.ty, l.content)
    | none => throw (err "core.ctx" s!"no local {x}")
  | .stat x =>
    match D.statics x with
    | some (T, t) => pure (⟨.stat x, []⟩, T, .whole t)
    | none => throw (err "core.check.static" s!"no static {x}")
  | .field p f => do
    let (rp, T, c) ← place S p
    match c with
    | .opened fs _ =>
      match fs.lookup f with
      | some (U, c) => pure (rp.push (.field f), U, c)
      | none => throw (err "core.syntax.places" s!"no field {f}")
    | .whole t =>
      match D.fieldsOf T with
      | some fs =>
        match fs.lookup f with
        | some U =>
          pure (rp.push (.field f), K.substTy (K.siblings t fs) U, .whole (K.part t (.field f)))
        | none => throw (err "core.syntax.places" s!"no field {f}")
      | none => throw (err "core.syntax.places" s!"a field {f} of a type that has no fields")
    | .moved => throw (err "core.check.unpack" s!"the field {f} of a moved-out place")
    | .anyOpen .. => throw (err "core.any.open" s!"the field {f} of an open trait value; its payload is p@any")
  | .elem p o pr => do
    let (rp, T, c) ← place S p
    let .whole t := c | throw (err "core.check.element" "an element of a place that is not whole")
    let some (U, n) := K.elems T t | throw (err "core.check.element" "not an array or a slice")
    need (!o.isMove) (err "core.check.element" "an index is not moved")
    let (Ti, i, _) ← operand S o
    let some w := unsignedWidth Ti | throw (err "core.check.element" "the index is not an unsigned integer")
    let i := K.indexModel w i
    let pr ← termHere K O S pr (K.inBounds i n)
    need (O.hasType S.logic pr (K.inBounds i n)) (err "core.check.element" "the index is not shown in bounds")
    pure (rp.push (.elem i), U, .whole (K.elem T t i pr))
  | .range p o1 o2 pr => do
    let (rp, T, c) ← place S p
    let .whole t := c | throw (err "core.check.element" "a range of a place that is not whole")
    let some (U, n) := K.elems T t | throw (err "core.check.element" "not an array or a slice")
    need (!o1.isMove && !o2.isMove) (err "core.check.element" "an index is not moved")
    let (T1, lo, _) ← operand S o1
    let (T2, hi, _) ← operand S o2
    let some w := unsignedWidth T1 | throw (err "core.check.element" "the bounds are not unsigned integers of one type")
    need (T1 == T2) (err "core.check.element" "the bounds are not unsigned integers of one type")
    need (w <= D.usize) (err "core.check.element" "the range bound type is wider than usize")
    let f := K.indexFits w hi
    let (lo, hi) := (K.indexModel w lo, K.indexModel w hi)
    let pr ← termHere K O S pr (K.rangeIn lo hi n)
    need (O.hasType S.logic pr (K.rangeIn lo hi n)) (err "core.check.element" "the range is not shown in bounds")
    pure (rp.push (.range lo hi), .slice U, .whole (K.range T t lo hi f))
  | .payload p v => do
    let (rp, T, c) ← place S p
    let .whole t := c | throw (err "core.check.case" "the payload of a place that is not whole")
    need (S.known.contains (rp, v)) (err "core.check.select" s!"the variant {v} is not known here")
    let some Us := payloadOf D T v | throw (err "core.check.case" s!"no variant {v}")
    pure (rp.push (.payload v), .tuple Us, .whole (S.payloadTerm K rp v t))
  | .anyPayload p => do
    let (rp, _, c) ← place S p
    let .anyOpen _ _ U c := c | throw (err "core.any.open" "p@any of a place that is not an open trait value")
    pure (rp.push .any, U, c)

/-- `OperandOk`. -/
def operand (S : State Tm LT) : Operand Tm LT → M Tm LT (CTy Tm LT × Tm × State Tm LT)
  | .copy p => do
    let (rp, T, c) ← place S p
    let .whole t := c | throw (err "core.check.copy" "the place is not whole")
    need (O.copy T) (err "core.check.copy" "the type is not Copy")
    need (!T.unsized) (err "core.ctx.unsized" "an unsized place is not copied")
    need (canRead K S rp) (err "core.check.hold" "the place is held by &mut")
    pure (T, t, S)
  | .move p => do
    let (rp, T, c) ← place S p
    let .whole t := c | throw (err "core.check.move" "the place is not whole")
    need (!O.copy T) (err "core.check.move" "the type is Copy")
    need (!T.unsized) (err "core.ctx.unsized" "an unsized place is not moved")
    need (!T.isLogical) (err "core.check.put" "a place of permission type is not moved")
    need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not the function's to move")
    let S' ← writes K D O S rp .moved
    pure (T, t, S')
  | .const c => do
    let T ← constTy c
    need (!T.unsized) (err "core.ctx.unsized" "an unsized constant is not an operand")
    pure (T, K.const c, S)
  | .fnAddr g types idx => do
    let some sig := D.sig (.fn g) | throw (err "core.check.fn-address" s!"no function {g}")
    need (!sig.erased) (err "fn.erase.signature" "an erased function has no address")
    need (sig.needs.isEmpty && sig.gives.isEmpty)
      (err "core.check.fn-address" "the function has a needs or gives block")
    let .owned R := sig.ret | throw (err "core.check.fn-address" "the function yields places")
    let σ ← instantiate K O S.logic sig.typeParams sig.generic ⟨.fn g, types, idx⟩
    closedArgs K S sig ⟨.fn g, types, idx⟩
    let T : CTy Tm LT :=
      if sig.cAbi then
        .externFn (sig.params.map fun q => K.substTy σ q.2.2) (K.substTy σ R)
      else
        .fnPtr (sig.params.map fun q => q.2.1) (sig.params.map fun q => K.substTy σ q.2.2)
          (K.substTy σ R)
    pure (T, K.fnAddr g, S)
end

/-- `OperandsOk`. -/
def operands (S : State Tm LT) : List (Operand Tm LT) →
    M Tm LT (List (CTy Tm LT) × List Tm × State Tm LT)
  | [] => pure ([], [], S)
  | o :: os => do
    let (T, t, S1) ← operand K D O S o
    let (Ts, ts, S2) ← operands S1 os
    pure (T :: Ts, t :: ts, S2)

/-- `OperandUses`. -/
def operandUses (S : State Tm LT) : Operand Tm LT → M Tm LT (List (RPlace Tm × Mode))
  | .copy p => do
    let (rp, _, _) ← place K D O S p
    pure [(rp, .shr)]
  | .move p => do
    let (rp, _, _) ← place K D O S p
    pure [(rp, .val)]
  | _ => pure []

/-! ## Arguments -/

/-- The next fresh name, checked to be unused in `S`. -/
def fresh (S : State Tm LT) : M Tm LT String := do
  let g ← get
  let x := s!"%{g.next}"
  set { g with next := g.next + 1 }
  if x ∈ S.names then throw (err "core.ctx" s!"the name {x} is taken") else pure x

/-- `ArgsOk`. -/
def args (S : State Tm LT) : List (Arg Tm LT) → List (String × Mode × CTy Tm LT) → Inst Tm LT →
    M Tm LT (State Tm LT × Inst Tm LT × List (RPlace Tm × Tm) × List (RPlace Tm × Mode) ×
      List (RPlace Tm × Mode))
  | [], [], σ => pure (S, σ, [], [], [])
  | .val o :: as, (x, .val, P) :: ps, σ => do
    let u ← operandUses K D O S o
    let (T, t, S1) ← operand K D O S o
    need (O.convTy S.logic [] T (K.substTy σ P)) (err "core.check.call" s!"the argument for {x} has another type")
    let (S2, σ2, ws, used, held) ← args S1 as ps (σ.bind x t)
    pure (S2, σ2, ws, u ++ used, held)
  | .shr p :: as, (x, .shr, P) :: ps, σ => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.call" s!"the place passed for {x} is not whole")
    need (canRead K S rp) (err "core.check.hold" s!"the place passed for {x} is held by &mut")
    need (O.convTy S.logic [] T (K.substTy σ P)) (err "core.check.call" s!"the argument for {x} has another type")
    let (S2, σ2, ws, used, held) ← args S as ps (σ.bind x t)
    pure (S2, σ2, ws, (rp, .shr) :: used, (rp, .shr) :: held)
  | .mut p :: as, (x, .mut, P) :: ps, σ => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.call" s!"the place passed for {x} is not whole")
    need (canWrite K S rp) (err "core.check.hold" s!"the place passed for {x} is held, or is not exclusive")
    need (O.convTy S.logic [] T (K.substTy σ P)) (err "core.check.call" s!"the argument for {x} has another type")
    let v ← fresh S
    let (S2, σ2, ws, used, held) ←
      args (S.addLogic [(v, K.snap T)]) as ps ((σ.bind x t).bind (finalName x) (K.var v))
    pure (S2, σ2, (rp, K.var v) :: ws, (rp, .mut) :: used, (rp, .mut) :: held)
  | .shrs qs :: as, (x, .shr, P) :: ps, σ => do
    let parts ← qs.mapM fun q => do
      let (rp, T, c) ← place K D O S q
      let .whole t := c | throw (err "core.check.place-tuple" s!"a part passed for {x} is not whole")
      need (canRead K S rp) (err "core.check.hold" s!"a part passed for {x} is held by &mut")
      pure (rp, T, t)
    let T := CTy.tuple (parts.map (·.2.1))
    need (O.convTy S.logic [] T (K.substTy σ P)) (err "core.check.call" s!"the argument for {x} has another type")
    let (S2, σ2, ws, used, held) ← args S as ps (σ.bind x (K.tuple T (parts.map (·.2.2))))
    pure (S2, σ2, ws, parts.map (fun e => (e.1, Mode.shr)) ++ used,
      parts.map (fun e => (e.1, Mode.shr)) ++ held)
  | .muts qs :: as, (x, .mut, P) :: ps, σ => do
    let parts ← qs.mapM fun q => do
      let (rp, T, c) ← place K D O S q
      let .whole t := c | throw (err "core.check.place-tuple" s!"a part passed for {x} is not whole")
      need (canWrite K S rp) (err "core.check.hold" s!"a part passed for {x} is held, or is not exclusive")
      pure (rp, T, t)
    let T := CTy.tuple (parts.map (·.2.1))
    need (O.convTy S.logic [] T (K.substTy σ P)) (err "core.check.call" s!"the argument for {x} has another type")
    let v ← fresh S
    let (S2, σ2, ws, used, held) ←
      args (S.addLogic [(v, K.snap T)]) as ps
        ((σ.bind x (K.tuple T (parts.map (·.2.2)))).bind (finalName x) (K.var v))
    pure (S2, σ2, parts.mapIdx (fun i e => (e.1, K.part (K.var v) (.field (toString i)))) ++ ws,
      parts.map (fun e => (e.1, Mode.mut)) ++ used, parts.map (fun e => (e.1, Mode.mut)) ++ held)
  | _, _, _ => throw (err "core.check.call" "the arguments do not match the parameters")

def pinned (S : State Tm LT) (k : String) : Bool := S.holds.any fun h => h.pinned == some k

/-- `State.permHeld`. -/
def permHeld (S : State Tm LT) (k : String) (exclusiveOnly : Bool) : Bool :=
  S.holds.any fun h => h.perms.any fun e => e.1 == k && (!exclusiveOnly || e.2 == .mut)

/-- `LArgsOk`. -/
def largs (erased : Bool) (S : State Tm LT) : List (LArg Tm LT) → List (NeedsParam LT) → Inst Tm LT →
    M Tm LT (State Tm LT × Inst Tm LT × List (RPlace Tm × Tm) × List (RPlace Tm × Mode) ×
      List (String × Mode))
  | [], [], σ => pure (S, σ, [], [], [])
  | .term t :: as, q :: qs, σ => do
    need (!q.perm) (err "core.check.call" s!"{q.name} is a permission and a term is passed")
    let t ← termHere K O S t (K.subst σ q.ty)
    need (O.hasType S.logic t (K.subst σ q.ty))
      (err "core.check.call" s!"the term for {q.name} does not check")
    largs erased S as qs (σ.bind q.name t)
  | .perm k .val :: as, q :: qs, σ => do
    need (q.perm && q.mode == .val) (err "core.check.call" s!"{q.name} is not a permission taken by value")
    let some pv := S.perms.lookup k | throw (err "core.check.call" s!"no permission {k} in L")
    need pv.lent.isNone (err "core.check.call" s!"the permission {k} is borrowed and is not passed by value")
    need (O.conv S.logic [] pv.ty (K.subst σ q.ty)) (err "core.check.call" s!"the permission {k} has another type")
    need (!pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is passed by value")
    need (!permHeld S k false) (err "core.check.hold" s!"the permission {k} is held")
    let (S2, σ2, ws, used, pu) ← largs erased (S.removePerm k) as qs (σ.bind q.name pv.snap)
    pure (S2, σ2, ws, used, (k, .val) :: pu)
  | .perm k .shr :: as, q :: qs, σ => do
    need (q.perm && q.mode == .shr) (err "core.check.call" s!"{q.name} is not a permission taken by &")
    let some pv := S.perms.lookup k | throw (err "core.check.call" s!"no permission {k} in L")
    need (O.conv S.logic [] pv.ty (K.subst σ q.ty)) (err "core.check.call" s!"the permission {k} has another type")
    need (!erased || !pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is an argument of an erased call")
    need (!permHeld S k true) (err "core.check.hold" s!"the permission {k} is held by &mut")
    let (S2, σ2, ws, used, pu) ← largs erased S as qs (σ.bind q.name pv.snap)
    pure (S2, σ2, ws, used, (k, .shr) :: pu)
  | .perm k .mut :: as, q :: qs, σ => do
    need (q.perm && q.mode == .mut) (err "core.check.call" s!"{q.name} is not a permission taken by &mut")
    let some pv := S.perms.lookup k | throw (err "core.check.call" s!"no permission {k} in L")
    need (pv.lent != some false) (err "core.check.call" s!"the permission {k} is borrowed by &")
    need (O.conv S.logic [] pv.ty (K.subst σ q.ty)) (err "core.check.call" s!"the permission {k} has another type")
    need (!erased || !pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is an argument of an erased call")
    need (!permHeld S k false) (err "core.check.hold" s!"the permission {k} is held")
    let v ← fresh S
    let after := (q.after.map (K.subst σ)).getD pv.ty
    let (S2, σ2, ws, used, pu) ←
      largs erased ((S.setPerm k { pv with ty := after, snap := K.var v }).addLogic
          [(v, K.permSnap after)]) as qs
        ((σ.bind q.name pv.snap).bind (finalName q.name) (K.var v))
    pure (S2, σ2, ws, used, (k, .mut) :: pu)
  | .place p ex :: as, q :: qs, σ => do
    need (q.perm && q.mode == modeOf ex) (err "core.check.call" s!"{q.name} is not a permission taken by that mode")
    let (rp, T, c) ← place K D O S p
    let .logical A := T | throw (err "core.check.call" "the place does not hold a permission")
    let .whole t := c | throw (err "core.check.call" "the place holding the permission is not whole")
    need (O.conv S.logic [] A (K.subst σ q.ty)) (err "core.check.call" s!"the permission for {q.name} has another type")
    if ex then
      need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
      let v ← fresh S
      let (S2, σ2, ws, used, pu) ←
        largs erased (S.addLogic [(v, K.permSnap A)]) as qs
          ((σ.bind q.name t).bind (finalName q.name) (K.var v))
      pure (S2, σ2, (rp, K.var v) :: ws, (rp, .mut) :: used, pu)
    else
      need (canRead K S rp) (err "core.check.hold" "the place is held by &mut")
      let (S2, σ2, ws, used, pu) ← largs erased S as qs (σ.bind q.name t)
      pure (S2, σ2, ws, (rp, .shr) :: used, pu)
  | _, _, _ => throw (err "core.check.call" "the logical arguments do not match the needs block")

/-- `PermsApart`. -/
def permsApart : List (String × Mode) → Bool
  | [] => true
  | a :: rest => (rest.all fun b => a.1 != b.1 || (a.2 == .shr && b.2 == .shr)) && permsApart rest

/-- `GivesOk`. -/
def gives (S : State Tm LT) : Inst Tm LT → List String → List (String × LT) →
    Chk (State Tm LT × Inst Tm LT)
  | σ, [], [] => pure (S, σ)
  | σ, x :: xs, (w, A) :: gs => do
    need (decide (x ∉ S.names)) (err "core.check.call" s!"the name {x} is not fresh")
    if K.isPerm A then
      gives
        { S with
          logic := S.logic ++ [(x, K.permSnap (K.subst σ A))]
          perms := S.perms ++ [(x, { ty := K.subst σ A, snap := K.var x })] }
        (σ.bind w (K.var x)) xs gs
    else gives (S.addLogic [(x, K.subst σ A)]) (σ.bind w (K.var x)) xs gs
  | _, _, _ => throw (err "core.check.call" "the names bound differ in number from the gives block")

/-- The message for a callee with no signature (`core.check.call`,
`core.check.trait`). -/
def noSig : Callee Tm LT → CoreError
  | .fn _ => (err "core.check.call" "no such function")
  | .member I _ m _ => (err "core.check.trait" s!"{I}::{m} has no implementation for this receiver")

/-- A call's indices with their holes and current values filled in where
the call stands (`elab.hole`), each at its parameter's type. -/
def indicesHere (S : State Tm LT) (σ : Inst Tm LT) : List Tm → List (String × LT) → M Tm LT (List Tm)
  | t :: ts, (y, A) :: ps => do
    let t ← termHere K O S t (K.subst σ A)
    pure (t :: (← indicesHere S (σ.bind y t) ts ps))
  | ts, _ => pure ts

/-- `Passes`. -/
def passes (S : State Tm LT) (f : Target Tm LT) (as : List (Arg Tm LT)) (ls : List (LArg Tm LT))
    (us : List Tm) :
    M Tm LT (FnSig Tm LT × Inst Tm LT × State Tm LT × List (RPlace Tm × Tm) ×
      List (RPlace Tm × Mode) × List (String × Mode)) := do
  let some fs := D.sig f.callee | throw (noSig f.callee)
  let fs := D.settle fs f.types
  let idx ← indicesHere K O S { types := (fs.typeParams.map TyParam.name).zip f.types, params := fs.typeParams } f.indices fs.generic
  let f := { f with indices := idx }
  let σ0 ← instantiate K O S.logic fs.typeParams fs.generic f
  closedArgs K S fs f
  need ((fs.needs.zip ls).all fun e => !fs.closed.contains e.1.name || match e.2 with
      | .term t => tmClosed K S t
      | _ => true)
    (err "core.any.witness" "the term for a Closed parameter is not closed")
  need (fs.intrinsic != some .drop || f.types.all O.droppable)
    (err "core.ctx.drop" "no drop exists for the type")
  let (S1, σ1, ws, used, held) ← args K D O S as fs.params σ0
  let (S2, σ2, lws, lused, pu) ← largs K D O fs.erased S1 ls fs.needs σ1
  apartAll K O S (used ++ lused) us
  need (permsApart pu) (err "core.check.call" "one permission is passed twice and not both by &")
  pure (fs, σ2, S2, ws ++ lws, held ++ lused, pu)

/-- `JumpArgsOk`. -/
def jumpArgs (S : State Tm LT) : Inst Tm LT → List (LArg Tm LT) → List (String × LT) →
    M Tm LT (State Tm LT)
  | _, [], [] => pure S
  | σ, .term t :: as, (y, A) :: ps => do
    need (!K.isPerm A) (err "core.check.join" s!"{y} is a permission and a term is passed")
    let t ← termHere K O S t (K.subst σ A)
    need (O.hasType S.logic t (K.subst σ A)) (err "core.check.join" s!"the proof for {y} does not check")
    jumpArgs S (σ.bind y t) as ps
  | σ, .perm k .val :: as, (y, A) :: ps => do
    need (K.isPerm A) (err "core.check.join" s!"{y} is not a permission")
    let some pv := S.perms.lookup k | throw (err "core.check.call" s!"no permission {k} in L")
    need pv.lent.isNone (err "core.check.call" s!"the permission {k} is borrowed and is not passed by value")
    need (O.conv S.logic [] pv.ty (K.subst σ A)) (err "core.check.call" s!"the permission {k} has another type")
    need (!pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is an argument of a jump or return")
    need (!permHeld S k false) (err "core.check.hold" s!"the permission {k} is held")
    jumpArgs (S.removePerm k) (σ.bind y pv.snap) as ps
  | _, _, _ => throw (err "core.check.join" "the arguments do not match the logical parameters")

/-- `ListedWhole`. -/
def listedWhole (S : State Tm LT) : List (Listed Tm) → Inst Tm LT → Chk (Inst Tm LT)
  | [], σ => pure σ
  | { place := x, var := v, value := d } :: rest, σ =>
    match S.lookup x with
    | some { content := .whole t, .. } => do
      if let some u := d then
        need (O.same S.logic t u)
          (err "core.check.join" s!"the content of {x} is not the value its variable is defined as")
      listedWhole S rest (σ.bind v t)
    | _ => throw (err "core.check.join" s!"the place {x} is not whole")

/-- `NoLinear`. -/
def noLinear (S : State Tm LT) : Bool :=
  S.perms.all fun e => e.2.lent.isSome || !K.isLinear e.2.ty

/-- `NoLinearAtJump`. -/
def noLinearAtJump (S : State Tm LT) : Bool :=
  S.perms.all fun e => e.2.lent.isSome || pinnedTo S e.1 || !K.isLinear e.2.ty

/-- `Mergeable`. -/
def mergeable (S : State Tm LT) (x : String) : Bool :=
  match S.lookup x with
  | some l => l.access == .owned && O.plain l.ty && S.held.all fun e => e.1.root != .loc x
  | none => false

/-- The unlisted locals of two states that differ, when the two have the
same unlisted locals in the same order with the same types and accesses. -/
def differing (listed : List (Listed Tm)) (S base : State Tm LT) : Chk (List String) := do
  let mine := S.locals.filter fun e => e.1 ∉ listed.map (·.place)
  let theirs := base.locals.filter fun e => e.1 ∉ listed.map (·.place)
  need (mine.map Prod.fst == theirs.map Prod.fst)
    (err "core.check.join" "the locals in scope differ from those at the join point")
  need ((mine.zip theirs).all fun e => e.1.2.ty == e.2.2.ty && e.1.2.access == e.2.2.access)
    (err "core.check.join" "a local's type differs from that at the join point")
  pure ((mine.zip theirs).filterMap fun e => if e.1.2.content == e.2.2.content then none else some e.1.1)

def recordDiffs (j : String) (d moved : List String) (partly : List (String × Content Tm LT)) :
    M Tm LT Unit :=
  modify fun g => { g with diffs := (j, d, moved, partly) :: g.diffs }

/-- The jumps recorded for `j`, which are then forgotten. -/
def takeJumps (j : String) :
    M Tm LT (List (List String × List String × List (String × Content Tm LT))) := do
  let g ← get
  set { g with diffs := g.diffs.filter (·.1 != j) }
  pure ((g.diffs.filter (·.1 == j)).map Prod.snd)

/-- Put back the jumps of an enclosing join point of the same name. -/
def putJumps (j : String) (es : List (List String × List String × List (String × Content Tm LT))) :
    M Tm LT Unit :=
  modify fun g => { g with diffs := es.reverse.map (fun e => (j, e)) ++ g.diffs }

/-- The locals that differ at some jump to `j` and do not keep one shape
there, those moved-out at every jump to it, and those partly moved in one
shape at every jump, with the shape; the jumps are then forgotten. -/
def takeDiffs (j : String) :
    M Tm LT (List String × List String × List (String × Content Tm LT)) := do
  let es ← takeJumps j
  let d := (es.flatMap Prod.fst).eraseDups
  let moved := d.filter fun x => es.all fun e => e.2.1.contains x
  let shaped := d.filterMap fun x =>
    match es.head? with
    | none => none
    | some e0 =>
      match e0.2.2.lookup x with
      | none => none
      | some c =>
        if es.all (fun e => match e.2.2.lookup x with
            | some c' => c'.sameShape c
            | none => false) then some (x, c) else none
  pure (d.filter (fun x => !(shaped.map Prod.fst).contains x), moved, shaped)

/-- `Arrives`, with the unavailable locals computed: every unlisted local
that differs from the join point's must be one that may merge as
unavailable, and is recorded for the join point `j`. -/
def arrives (S : State Tm LT) (j : String) (sig : JoinSig Tm LT) (as : List (LArg Tm LT)) :
    M Tm LT Unit := do
  let σ ← listedWhole O S sig.listed {}
  let S2 ← jumpArgs K O S σ as sig.params
  need (noLinearAtJump K S2) (err "core.check.return" "a linear permission is left in L at a jump")
  let d ← differing sig.listed S sig.base
  let moved := (S.locals.filter fun e => e.2.content == .moved).map Prod.fst
  let partly := (S.locals.filter fun e => d.contains e.1 && e.2.content.partlyMoved).map
    fun e => (e.1, e.2.content)
  need (d.all fun x => mergeable O sig.base x || moved.contains x || (partly.lookup x).isSome)
    (err "core.check.join" "a place differs from its state at the join point and is neither moved-out, partly moved, nor a plain unborrowed local")
  need (S.holds == sig.base.holds) (err "core.check.hold.exit" "the holds in force differ from those at the join point")
  need (keptPerms S2 == keptPerms sig.base)
    (err "core.check.join" "a lent or pinned permission differs from its state at the join point")
  recordDiffs j d moved partly

/-- `Enters`. -/
def enters (base : State Tm LT) (listed : List (Listed Tm)) (params : List (String × LT))
    (unavailable moved : List String) (shaped : List (String × Content Tm LT) := []) :
    Chk (State Tm LT) := do
  let leafName := fun (x : String) (p : List String) => x ++ "." ++ ".".intercalate p
  let shaped := shaped.map fun e => (e.1, e.2.renameLeaves (fun p => K.var (leafName e.1 p)) [])
  let shapeVars := shaped.flatMap fun e =>
    (e.2.wholePaths .bool []).map fun pT => (leafName e.1 pT.1, K.snap pT.2)
  need (shaped.all fun e => e.2.partlyMoved && e.1 ∉ listed.map (·.place) && e.1 ∉ unavailable &&
      (base.lookup e.1).isSome)
    (err "core.check.join" "a local partly moved at the jumps is listed, unavailable or not in scope")
  let names := listed.map (·.var) ++ shapeVars.map Prod.fst ++ params.map Prod.fst
  need (decide names.Nodup) (err "core.check.join" "a variable or parameter of the join point is repeated")
  need (names.all fun v => decide (v ∉ base.names)) (err "core.check.join" "a variable of the join point is not fresh")
  let typed ← listed.mapM fun xv =>
    match base.lookup xv.place, xv.value with
    | some l, none => pure (xv.var, K.snap l.ty)
    | some l, some t => do
      need (O.hasType base.logic t (K.snap l.ty))
        (err "core.check.join" s!"the value defining {xv.var} is not of the type of {xv.place} at the join point")
      pure (xv.var, K.defined (K.snap l.ty) t)
    | none, _ => throw (err "core.check.join" s!"no local {xv.place}")
  need (unavailable.all fun x => (mergeable O base x || moved.contains x) && x ∉ listed.map (·.place))
    (err "core.check.join" "a local that merges as unavailable is not plain and unborrowed, nor moved-out on every path")
  pure
    { locals := base.locals.map (fun e =>
        match listed.find? (·.place == e.1) with
        | some xv => (e.1, { e.2 with content := .whole (K.var xv.var) })
        | none =>
          match shaped.lookup e.1 with
          | some c => (e.1, { e.2 with content := c })
          | none => if e.1 ∈ unavailable then (e.1, { e.2 with content := .moved }) else e)
      holds := base.holds
      logic := base.logic ++ typed ++ shapeVars ++
        params.map (fun q => (q.1, if K.isPerm q.2 then K.permSnap q.2 else q.2))
      perms := keptPerms base ++
        (params.filter fun q => K.isPerm q.2).map (fun q => (q.1, { ty := q.2, snap := K.var q.1 }))
      known := base.known.filter fun e =>
        match e.1.root with
        | .loc x => x ∉ listed.map (·.place) ++ shaped.map Prod.fst
        | .stat _ => true
      payloads := base.payloads.filter fun e =>
        match e.1.root with
        | .loc x => x ∉ listed.map (·.place) ++ shaped.map Prod.fst
        | .stat _ => true
      opened := base.opened
      openParams := base.openParams
      closedVars := base.closedVars
      module := base.module }

/-! ## Trait values (chapter 25) -/

/-- `TypeWitnessOk`. -/
def typeWitnessOk (S : State Tm LT) (T C : CTy Tm LT) : Bool :=
  let opened := S.opened.map Prod.fst
  (match C with
    | .param a =>
      match S.opened.lookup a with
      | some U => (openNames S).all fun x =>
          opened.contains x || !mentionsName K U x || mentionsName K T x
      | none => false
    | _ => false) ||
  (((S.openParams ++ opened).all fun a => !mentionsName K C a) &&
    (openNames S).all fun x => !mentionsName K C x || mentionsName K T x)

/-- `LogicWitnessOk`. -/
def logicWitnessOk (S : State Tm LT) (t : Tm) : Bool :=
  (S.opened.any fun e => t == K.var e.1) || (openNames S).all fun x => !K.occursTm x t

/-! ## Right-hand sides -/

/-- The steps of a transport (`logic.transport`): for each index that
changes, in order, with its proof, the proof is checked at
`@(a === b)`; when the snapshot's type moves with the indices, the value
is cast along it and kept as a defined variable. -/
def transportSteps (from_ : CTy Tm LT) (dst : List Tm) (same : Bool) :
    List (Nat × Tm) → List Tm → Tm → State Tm LT → M Tm LT (Tm × State Tm LT)
  | [], _, w, S => pure (w, S)
  | (i, p) :: rest, now, w, S => do
    let (some a, some b) := (now[i]?, dst[i]?)
      | throw (err "logic.transport" "a logical argument is missing")
    let some want := K.eqAt S.logic a b
      | throw (err "logic.transport" "a logical argument does not check")
    let h ← termHere K O S p want
    need (O.hasType S.logic h want)
      (err "logic.transport" "a proof does not prove its logical arguments equal")
    let next := now.set i b
    if same then transportSteps from_ dst same rest next w S
    else
      let motive := fun z => K.snap (from_.withIndices (now.set i z))
      let some v := K.cast S.logic a b h motive w
        | throw (err "logic.transport" "the value is not cast along the proof")
      let atB := motive b
      need (O.hasType S.logic v atB)
        (err "logic.transport" "the value cast along the proof does not check")
      let x ← fresh S
      transportSteps from_ dst same rest next (K.var x) (S.addLogic [(x, K.defined atB v)])

/-- `RValOk`. -/
def rval (S : State Tm LT) (dest : CTy Tm LT) : RVal Tm LT → M Tm LT (CTy Tm LT × Tm × State Tm LT)
  | .term t => do
    let .logical A := dest | throw (err "core.check.assign" "a term requires a logical destination")
    need (!K.isPerm A) (err "core.check.put" "a place of permission type is not assigned")
    let t ← termHere K O S t A
    need (O.hasType S.logic t A) (err "core.check.construct" "the logical field does not check")
    pure (dest, t, S)
  | .use o => operand K D O S o
  | .call f as ls binds us => do
    let some fs := D.sig f.callee | throw (noSig f.callee)
    let S ← if fs.scopeExit then do
      -- `RValOk.exitCall`
      let [.shr (.loc x)] := as | throw (err "core.check.enter.pinned" "exit is called with &x for the hold")
      let [.perm pin .val] := ls | throw (err "core.check.enter.pinned" "exit takes the pinned permission by value")
      let some h := S.holds.find? (·.name == x) | throw (err "core.check.enter.pinned" s!"{x} is not a hold")
      need (h.entered && h.pinned == some pin && h.exitFn == some f)
        (err "core.check.enter.pinned" "the permission is not the one pinned to this hold, or the function is not its exit")
      need (S.perms.lookup pin).isSome (err "core.check.call" s!"no permission {pin} in L")
      -- Unpin only for this call, then apply all ordinary call checks.
      pure { S with holds := S.holds.map fun h' =>
        if h'.name == x then { h' with pinned := none, exited := true } else h' }
    else pure S
    let (fs, σ, S2, ws, _, _) ← passes K D O S f as ls us
    need (fs.scopeEnter.isNone) (err "core.check.enter" "a function implementing Scope::enter is called only by enter")
    let .owned R := fs.ret | throw (err "core.check.accessor" "an accessor is called only by hold")
    let S3 ← writesAll K D O S2 ws
    -- the logical results first, which the result's type may name
    -- (`core.check.call`)
    let (S3, σ) ← gives K S3 σ (binds.take fs.results) (fs.gives.take fs.results)
    let r ← fresh S3
    let v := K.var r
    let (S4, _) ← gives K (S3.addLogic [(r, K.resultTy fs σ R)]) (σ.bind fs.result v)
      (binds.drop fs.results) (fs.gives.drop fs.results)
    pure (K.substTy σ R, v, S4.close (closedBinds fs.closed binds fs.gives))
  | .callPtr o as => do
    let (T, _, S1) ← operand K D O S o
    let .fnPtr ms Ts R := T | throw (err "core.check.call-pointer" "the operand is not a function pointer")
    need (ms.length == Ts.length) (err "core.check.call-pointer" "malformed function pointer type")
    let (S2, _, ws, used, _) ← args K D O S1 as (pointerParams ms Ts) {}
    apartAll K O S1 used []
    let S3 ← writesAll K D O S2 ws
    let r ← fresh S3
    pure (R, K.var r, S3.addLogic [(r, K.snap R)])
  | .struct ty rf lf => do
    let some fs := D.fieldsOf ty | throw (err "core.syntax.statements" "not a struct type")
    need (!O.sealedFrom ty S.module) (err "perm.struct" "the struct is sealed: it is built only in its own module")
    need ((fs.filter fun e => !e.2.isLogical).map Prod.fst == rf.map Prod.fst)
      (err "core.syntax.statements" "the runtime fields given are not the struct's")
    need ((fs.filter fun e => e.2.isLogical).map Prod.fst == lf.map Prod.fst)
      (err "core.syntax.statements" "the logical fields given are not the struct's")
    let (Ts, ts, S1) ← operands K D O S (rf.map Prod.snd)
    let σ : Inst Tm LT := { terms := (rf.map Prod.fst).zip ts ++ lf }
    need (((rf.map Prod.fst).zip Ts).all fun e =>
        match fs.lookup e.1 with
        | some U => O.convTy S.logic [] e.2 (K.substTy σ U)
        | none => true)
      (err "core.syntax.statements" "a field's operand has another type")
    need (lf.all fun e =>
        match fs.lookup e.1 with
        | some (.logical A) => !K.isPerm A && O.hasType S.logic e.2 (K.subst σ A)
        | _ => true)
      (err "core.check.construct" "a logical field is a permission, or its term does not check")
    pure (ty, K.struct ty ((rf.map Prod.fst).zip ts ++ lf), S1)
  | .variant ty v os lts => do
    need (ty != .bool) (err "core.syntax.statements" "a bool is a constant")
    let some Us := payloadOf D ty v | throw (err "core.syntax.statements" s!"no variant {v}")
    let (Ts, ts, S1) ← operands K D O S os
    let runtime := Us.filter fun U => !U.isLogical
    let logical := Us.filter fun U => U.isLogical
    need (Ts.length == runtime.length && (Ts.zip runtime).all fun e => O.convTy S.logic [] e.1 e.2)
      (err "core.syntax.statements" "the payload's operands do not match the variant")
    need (lts.length == logical.length && (lts.zip logical).all fun e =>
        match e.2 with
        | .logical A => !K.isPerm A && O.hasType S.logic e.1 A
        | _ => false)
      (err "core.syntax.statements" "the payload's logical fields do not match the variant")
    pure (ty, K.variant ty v (mergePayload Us ts lts), S1)
  | .tuple os none ls => do
    need ls.isEmpty
      (err "types.tuple.dependent" "a tuple with logical components that does not give its type")
    let (Ts, ts, S1) ← operands K D O S os
    pure (.tuple Ts, K.tuple (.tuple Ts) ts, S1)
  -- a dependent tuple (`types.tuple.dependent`): each component at its
  -- type with the components before it in place of their names, as a
  -- struct's fields
  | .tuple os (some T) ls => do
    let (Ts, ts, S1) ← operands K D O S os
    let .tuple Us _ := T | throw (err "types.tuple.dependent" "the type given is not a tuple")
    let runtime := (Us.filter fun U => !U.isLogical).length
    need (Ts.length == runtime && ls.length + runtime == Us.length)
      (err "types.tuple.dependent" "the components differ in number from the tuple's")
    let some fs := D.fieldsOf T | throw (err "types.tuple.dependent" "the type given is not a tuple")
    -- each component's type at the values before it; a hole in a logical
    -- component is found there (`elab.hole`)
    let mut σ : Inst Tm LT := {}
    let mut rt := Ts.zip ts
    let mut lg := ls
    let mut values := []
    for (f, U) in fs do
      let W := K.substTy σ U
      let v ← match W with
        | .logical A => do
          let e :: rest := lg | throw (err "types.tuple.dependent" s!"the component {f} is missing")
          lg := rest
          let e ← termHere K O S1 e A
          need (O.hasType S1.logic e A)
            (err "types.tuple.dependent" s!"the component {f}'s term does not check")
          pure e
        | _ => do
          let (V, e) :: rest := rt | throw (err "types.tuple.dependent" s!"the component {f} is missing")
          rt := rest
          need (O.convTy S.logic [] V W)
            (err "types.tuple.dependent" s!"the component {f}'s operand has another type")
          pure e
      σ := σ.bind f v
      values := values ++ [v]
    pure (T, K.tuple T values, S1)
  | .transport o ty proofs => do
    let (T, w, S1) ← operand K D O S o
    let src := (O.norm T).indicesOf
    let dst := (O.norm ty).indicesOf
    need (src.length == dst.length && (O.norm T).withIndices dst == O.norm ty)
      (err "logic.transport" "the types differ in more than their logical arguments")
    let changed := changedIndices src dst
    need (changed.length == proofs.length)
      (err "logic.transport" s!"{changed.length} logical arguments change, and {proofs.length} proofs are given")
    let from_ := O.norm T
    let same := O.conv S1.logic [] (K.snap from_) (K.snap (O.norm ty))
    transportSteps K O from_ dst same (changed.zip proofs) src w S1 >>= fun (v, S2) => pure (ty, v, S2)
  | .array U os => do
    let (Ts, ts, S1) ← operands K D O S os
    need (Ts.all fun T => O.convTy S.logic [] T U) (err "core.syntax.statements" "an element has another type")
    pure (.array U (.lit os.length), K.array U ts, S1)
  | .repeated o n => do
    let (T, t, S1) ← operand K D O S o
    need (O.copy T || n == 1) (err "core.syntax.statements" "[o; n] copies a value that is not Copy")
    pure (.array T (.lit n), K.repeated T t n, S1)
  | .len p => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.len" "the place is not whole")
    need T.unsized (err "core.check.len" "not a slice or text")
    need (canRead K S rp) (err "core.check.hold" "the place is held by &mut")
    pure (.int D.usize false true, K.len T t, S)
  | .replace p o => do
    let (U, t, S1) ← operand K D O S o
    let (rp, T, c) ← place K D O S1 p
    let .whole t0 := c | throw (err "core.check.replace" "the place is not whole")
    need (!T.unsized) (err "core.check.replace" "the place is unsized")
    need (!T.isLogical) (err "core.check.replace" "the place holds a permission or logical value")
    need (canWrite K S1 rp) (err "core.check.hold" "the place replaced is held, or is not exclusive")
    need (O.convTy S1.logic [] U T) (err "core.check.replace" "the value has another type")
    let S2 ← writes K D O S1 rp (.whole t)
    pure (T, t0, S2)
  | .anyMk T Cs ts o => do
    let .any binders ls body := T | throw (err "core.any.construct" "the type built is not a trait value type")
    need (O.anyType T) (err "core.any.type"
      "a binder names a trait twice or out of declaration order, or the body holds a hidden type inline")
    need (Cs.length == binders.length && ts.length == ls.length)
      (err "core.any.construct" "the witnesses differ in number from the binders")
    let (U, _, S1) ← operand K D O S o
    need (O.convTy S.logic [] U (anyAt K Cs ts body))
      (err "core.any.construct" "the value is not of the body's type at the witnesses")
    need ((binders.zip Cs).all fun e => (boundsAt K Cs ts e.1.1).all fun b => O.implements e.2 b)
      (err "core.any.construct" "a witness does not meet its binder's bound")
    need ((binders.zip Cs).all fun e => e.1.2 || !O.linear e.2)
      (err "core.any.construct" "a linear witness for a binder whose bound is not ?Discard")
    let σ : Inst Tm LT := { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) }
    need ((ls.zip ts).all fun e => O.hasType S.logic e.2 (K.subst σ e.1))
      (err "core.any.construct" "a logical witness does not have its binder's type")
    need (Cs.all (typeWitnessOk K S T)) (err "core.any.witness"
      "a witness mentions a name that is not closed and that the trait value type does not mention")
    need (ts.all (logicWitnessOk K S))
      (err "core.any.witness" "a logical witness mentions a name that is not closed")
    let x ← fresh S1
    pure (T, K.var x, S1.addLogic [(x, K.snap T)])

/-! ## Holds -/

/-- `YieldedWhole`. -/
def yieldedWhole : Content Tm LT → Chk (List Tm)
  | .whole t => pure [t]
  | .opened fs _ => fs.mapM fun e =>
    match e.2.2 with
    | .whole t => pure t
    | _ => throw (err "core.check.release" "a yielded component is not whole")
  | .moved | .anyOpen .. => throw (err "core.check.release" "the yielded place is not whole")

/-- `Releases`. The names `zs` are given for the hold of an accessor call. -/
def releases (S : State Tm LT) (x : String) (zs : List String) : Chk (State Tm LT) := do
  let some h := S.holds.find? (·.name == x) | throw (err "core.check.release" s!"{x} is not a hold in force")
  need (S.held.all fun e => e.1.root != .loc x) (err "core.check.release" "a hold derived from this one is in force")
  need (!h.entered || h.exited) (err "core.check.enter.pinned" "the pinned permission has not been passed to exit")
  let some l := S.lookup x | throw (err "core.ctx" s!"no local {x}")
  match h.kind, h.held with
  | .path, [(_, .shr)] => do
    need zs.isEmpty (err "core.check.release" "the hold of a path binds nothing")
    pure (S.dropHold x)
  | .path, [(rp, .mut)] => do
    need zs.isEmpty (err "core.check.release" "the hold of a path binds nothing")
    let .whole t := l.content | throw (err "core.check.release" "the held place is not whole")
    writes K D O (S.dropHold x) rp (.whole t)
  | .accessor σ finals ws res, _ => do
    let ts ← yieldedWhole l.content
    let S1 ← writesAll K D O (S.dropHold x) ws
    let (S2, _) ← gives K S1 (σ.bind (finalName res) (resultTerm K l.ty ts)) zs finals
    pure S2
  | _, _ => throw (err "core.check.release" "malformed hold")

/-- Fresh names for the `final` entries a hold binds at its release. -/
def freshNames (S : State Tm LT) : Nat → M Tm LT (List String)
  | 0 => pure []
  | n + 1 => do
    let x ← fresh S
    let xs ← freshNames (S.addLogic [(x, K.snap .never)]) n
    pure (x :: xs)

/-- The open trait value places in a content, outermost first, other than
those opened with owned access (`core.any.exit`). -/
def anyOpens (c : Content Tm LT) (p : Place Tm LT) : List (Place Tm LT) :=
  match c with
  | .opened fs _ => fs.attach.flatMap fun (e : { x // x ∈ fs }) =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      anyOpens e.1.2.2 (.field p e.1.1)
  | .anyOpen m _ _ c => (if m == .val then [] else [p]) ++ anyOpens c (.anyPayload p)
  | _ => []
termination_by sizeOf c

/-- `Unwinds.close`: the open trait value at `p` is closed as `pack` closes
it, when its payload is whole and no hold is on it. -/
def closeOpen? (S : State Tm LT) (p : Place Tm LT) : M Tm LT (Option (State Tm LT)) := do
  let (rp, T, c) ← place K D O S p
  match c with
  | .anyOpen m t _ (.whole _) =>
    if m != .val && S.held.all fun e => !(rp.push .any).prefixOf e.1 then
      let x ← fresh S
      let t' := if m == .shr then t else K.var x
      let S1 ← writes K D O S rp (.whole t')
      pure (some (S1.addLogic [(x, K.snap T)]))
    else pure none
  | _ => pure none

/-- Every open trait value that may be closed now is closed; closing one may
make the place it is in closable. `fuel` is the number of open places. -/
def closeOpens (S : State Tm LT) : Nat → M Tm LT (State Tm LT)
  | 0 => pure S
  | fuel + 1 => do
    let ps := S.locals.flatMap fun e => anyOpens e.2.content (.loc e.1)
    let mut next := none
    for p in ps do
      if next.isNone then next ← closeOpen? K D O S p
    match next with
    | some S1 => closeOpens S1 fuel
    | none => pure S

def openCount (S : State Tm LT) : Nat :=
  (S.locals.flatMap fun e => anyOpens e.2.content (.loc e.1)).length

/-- `Unwinds`: every hold in force is released, innermost first, and each
trait value place left open is closed as soon as it may be. -/
def unwinds (S : State Tm LT) : M Tm LT (State Tm LT) := do
  let S ← closeOpens K D O S (openCount S)
  S.holds.reverse.foldlM (init := S) fun S h => do
    let zs ←
      match h.kind with
      | .path => pure []
      | .accessor _ finals _ _ => freshNames K S finals.length
    let S1 ← releases K D O S h.name zs
    closeOpens K D O S1 (openCount S1)

/-- `Rooted`, with the holds the root goes through. `fuel` bounds the chain
of holds. -/
def rooted (sig : FnSig Tm LT) (S : State Tm LT) : Nat → RPlace Tm → Bool → Chk (List String)
  | 0, _, _ => throw (err "core.check.accessor-def" "the holds do not end in a root")
  | fuel + 1, rp, ex =>
    match rp.root with
    | .stat _ =>
      if ex then throw (err "core.check.accessor-def" "a static is not a &mut root") else pure []
    | .loc x =>
      match S.holds.find? (·.name == x) with
      | some h => do
        need (!ex || exclusive S rp) (err "core.check.accessor-def" "a &mut result needs a &mut root")
        need (h.perms.all fun e => sig.needs.any fun q =>
            q.name == e.1 && q.perm && q.mode != .val && (e.2 != .mut || q.mode == .mut))
          (err "core.check.accessor-def" "the hold borrows a permission the needs block does not lend")
        let hs ← h.held.mapM fun e => rooted sig S fuel e.1 (e.2 == .mut)
        pure (x :: hs.flatten)
      | none =>
        match sig.params.find? (·.1 == x) with
        | some (_, m, _) => do
          need (m != .val) (err "core.check.accessor-def" "a local is not a root")
          need (!ex || m == .mut) (err "core.check.accessor-def" "a &mut result needs a &mut root")
          pure []
        | none => throw (err "core.check.accessor-def" "a local is not a root")

/-- `Depended`: `p` is, or is a part of, a field that another field of its
struct mentions, such as the fields a proof field relates. Any write to it
the result's mode permits could break that field, and no signature form
restores it yet (`fn.accessor.restore`). -/
def depended (S : State Tm LT) : Place Tm LT → M Tm LT Bool
  | .loc _ | .stat _ => pure false
  | .field q f => do
    let (_, T, _) ← place K D O S q
    let mentioned := match D.fieldsOf T with
      | some fs => fs.any fun (g, U) => g != f && mentionsName K U f
      | none => false
    if mentioned then pure true else depended S q
  | .elem q _ _ | .range q _ _ _ | .payload q _ | .anyPayload q => depended S q

/-- `Yields`. -/
def yields (sig : FnSig Tm LT) (S : State Tm LT) : List (Place Tm LT) → List (Bool × CTy Tm LT) →
    M Tm LT (List Tm × List (RPlace Tm × Bool) × List String)
  | [], [] => pure ([], [], [])
  | p :: ps, (ex, U) :: cs => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.accessor.pass" "a yielded place is not whole")
    need (O.convTy S.logic [] T U) (err "core.check.accessor.pass" "a yielded place has another type")
    let hs1 ← rooted sig S (S.holds.length + 1) rp ex
    if ex then
      need (!(← depended K D O S p))
        (err "core.check.accessor-def" "an exclusive yielded place is a field another field of its parent depends on")
    need ((S.opened.map Prod.fst).all fun a => !mentionsName K T a)
      (err "core.any.exit" "the type of a place returned from an open trait value mentions an opened name")
    need (!ex || match rp.root with
        | .loc x => (S.lookup x).all fun l => !l.content.sharedOpenOn rp.path
        | .stat _ => true)
      (err "core.any.exit" "a place of a trait value opened with read access is returned by &mut")
    let (ts, rps, hs) ← yields sig S ps cs
    -- coexisting yielded places, one of them exclusive, are apart
    need (rps.all fun (q, qex) => !(ex || qex) || !overlaps K rp q)
      (err "core.check.accessor-def" "an exclusive yielded place overlaps another")
    pure (t :: ts, (rp, ex) :: rps, hs1 ++ hs)
  | _, _ => throw (err "core.check.accessor.pass" "the places yielded differ in number from the result")

/-! ## Statements -/

/-- `Discardable`. -/
def discardable (T : CTy Tm LT) (c : Content Tm LT) : Bool :=
  match c with
  | .moved => true
  | .whole _ => O.plain T
  | .anyOpen .val _ _ .moved => true
  | .anyOpen .. => false
  | .opened fs ob =>
    O.plain T || (!ob && fs.attach.all fun e =>
      have : sizeOf e.1.2.2 < 1 + sizeOf fs + 1 := by
        have h := List.sizeOf_lt_of_mem e.2
        have h2 : sizeOf e.1.2.2 < sizeOf e.1 := by
          rcases e with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      discardable e.1.2.1 e.1.2.2)
termination_by sizeOf c

/-- `DropSelf`. -/
def dropSelf (sig : FnSig Tm LT) (S : State Tm LT) : Bool :=
  !sig.dropDef ||
    match sig.params.head? with
    | none => false
    | some (x, _, _) =>
      match S.lookup x with
      | some { content := .whole _, .. } => true
      | some { content := .opened fs _, .. } =>
        fs.all fun e =>
          match e.2.2 with
          | .moved => true
          | .whole _ => O.plain e.2.1 || O.droppable e.2.1
          | .opened _ _ | .anyOpen .. => false
      | _ => false

/-- `core.check.logical-results`: a return's first `n` gives are the logical
results' terms, each wanted at its declared type with the earlier ones
substituted (holes filled once). The instantiation of the logical results,
and the gives with those terms filled. -/
def logicalResults (S : State Tm LT) :
    List (String × LT) → List (LArg Tm LT) → Inst Tm LT → M Tm LT (Inst Tm LT × List (LArg Tm LT))
  | [], gs, σ => pure (σ, gs)
  | (y, A) :: rest, .term t :: gs, σ => do
    let t ← termHere K O S t (K.subst σ A)
    let (σ, gs) ← logicalResults S rest gs (σ.bind y t)
    pure (σ, .term t :: gs)
  | (y, _) :: _, _, _ => throw (err "core.check.return" s!"the logical result {y} is not returned as a term")

/-- The end of a function: what `return` and `return places` share
(`core.check.return`). -/
def leaves (sig : FnSig Tm LT) (S : State Tm LT) (σ0 : Inst Tm LT) (gs : List (LArg Tm LT)) :
    M Tm LT Unit := do
  let σ ← listedWhole O S (mutParams sig) { terms := permFinals S }
  let S2 ← jumpArgs K O S { σ with terms := σ0.terms ++ σ.terms } gs sig.gives
  need (noLinear K S2) (err "core.check.return" "a linear permission is left in L")

/-- Check the rest of a statement's chain, locating its errors
(`CoreError.next`). -/
def inRest (m : M Tm LT Unit) : M Tm LT Unit := tryCatch m fun e => throw e.here.next

/-- Check child `i` of a statement, locating its errors (`CoreError.child`). -/
def inChild (i : Nat) (m : M Tm LT Unit) : M Tm LT Unit := tryCatch m fun e => throw (e.here.child i)

/-- `Checks`. -/
def checkStmt (sig : FnSig Tm LT) (J : Joins Tm LT) (S : State Tm LT) : Stmt Tm LT → M Tm LT Unit
  | .var x T s => do
    need (decide (x ∉ S.names)) (err "core.syntax.statements" s!"the name {x} is not fresh")
    need (!T.unsized) (err "core.ctx.unsized" "a local of an unsized type")
    inRest <| checkStmt sig J (S.addLocal x { ty := T, content := .moved }) s
  | .assign p r s => do
    let (rp, T, c) ← place K D O S p
    let .moved := c | throw (err "core.check.assign" "the place is not moved-out")
    need (canWrite K S rp) (err "core.check.hold" "the place assigned is held, or is not exclusive")
    -- Only checked pure terms can initialize logical fields. A permission
    -- still has to move from the permission context through put.
    need (!T.isLogical || ((p, r) matches (.field .., .term _))) (err "core.check.put" "a place of permission type is not assigned")
    let S2 ← match p, r, T with
      | .field q f, .term _, .logical _ => do
        let (rq, record, cq) ← place K D O S q
        let .opened fs ob := cq | throw (err "core.check.construct" "the struct is not open")
        need (canWrite K S rq) (err "core.check.hold" "the struct is held, or is not exclusive")
        let some U := (D.fieldsOf record).bind (·.lookup f)
          | throw (err "core.check.construct" "the struct has no such field")
        let some expected := initFieldType K fs U
          | throw (err "core.check.construct" "a field needed by the logical initializer is not whole")
        let (actual, t, S1) ← rval K D O S expected r
        writes K D O S1 rq
          (.opened (fs.map fun e => if e.1 = f then (f, actual, .whole t) else e) ob)
      | _, _, _ => do
        let (T', t, S1) ← rval K D O S T r
        need (O.convTy S1.logic [] T' T) (err "core.check.assign" "the value has another type")
        writes K D O S1 rp (.whole t)
    inRest <| checkStmt sig J S2 s
  | .letE x A t s => do
    need (decide (x ∉ S.names)) (err "core.syntax.statements" s!"the name {x} is not fresh")
    need (!K.isPerm A) (err "core.syntax.terms" "a term never has a permission type")
    let A ← tyHere K O S A
    let t ← termHere K O S t A
    need (O.hasType S.logic t A) (err "core.syntax.terms" s!"the term bound to {x} does not check")
    inRest <| checkStmt sig J (S.addLogic [(x, K.defined A t)]) s
  | .bind x p s => do
    need (decide (x ∉ S.names)) (err "core.syntax.statements" s!"the name {x} is not fresh")
    let (rp, T, c) ← place K D O S p
    need (canRead K S rp) (err "core.check.hold" "the place is held exclusively")
    let .logical A := T | throw (err "core.check.bind" "the place does not hold a logical value")
    need (!K.isPerm A) (err "core.check.bind" "the place does not hold a logical value")
    let .whole t := c | throw (err "core.check.bind" "the place is moved-out or open")
    -- `core.ctx`: a logical value is shared, so the place stays as it was
    inRest <| checkStmt sig J (S.addLogic [(x, K.defined A t)]) s
  | .take k p s => do
    let (rp, T, c) ← place K D O S p
    -- a permission, or a logical trait value (`core.any.held`)
    let A ← match T, K.anyLT T with
      | .logical A, _ => do
        need (K.isPerm A) (err "core.check.take" "the place does not hold a permission")
        pure A
      | _, some A => pure A
      | _, none => throw (err "core.check.take" "the place does not hold a permission")
    let .whole t := c | throw (err "core.check.take" "the place is not whole")
    need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
    need (decide (k ∉ S.names)) (err "core.check.take" s!"the name {k} is not fresh")
    let S1 ← writes K D O S rp .moved
    inRest <| checkStmt sig J { S1 with perms := S1.perms ++ [(k, { ty := A, snap := t })] } s
  | .put p k s => do
    let some pv := S.perms.lookup k | throw (err "core.check.put" s!"no permission {k} in L")
    need pv.lent.isNone (err "core.check.put" s!"the permission {k} is borrowed")
    need (!pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is put in a place")
    need (!permHeld S k false) (err "core.check.hold" s!"the permission {k} is held")
    let (rp, T, c) ← place K D O S p
    let .moved := c | throw (err "core.check.put" "the place is not moved-out")
    need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
    match p, rp.path with
    | _, [] =>
      let A ← match T, K.anyLT T with
        | .logical A, _ => pure A
        | _, some A => pure A
        | _, none => throw (err "core.check.put" "the place does not hold a permission")
      need (O.conv S.logic [] pv.ty A) (err "core.check.put" "the permission's type is not the place's")
      let S1 ← writes K D O S rp (.whole pv.snap)
      inRest <| checkStmt sig J (S1.removePerm k) s
    | .field q f, _ =>
      let (rq, _, cq) ← place K D O S q
      let .opened fs ob := cq | throw (err "core.check.put" "the field is not a field of an open struct")
      need T.isLogical (err "core.check.put" "the field does not hold a permission")
      need (canWrite K S rq) (err "core.check.hold" "the struct is held, or is not exclusive")
      let S1 ← writes K D O S rq
        (.opened (fs.map fun e => if e.1 = f then (f, .logical pv.ty, .whole pv.snap) else e) ob)
      inRest <| checkStmt sig J (S1.removePerm k) s
    | _, _ => throw (err "core.check.put" "the place is not a permission local or a field of an open struct")
  | .unpack p s => do
    let (rp, T, c) ← place K D O S p
    let some fs := D.fieldsOf T | throw (err "core.check.unpack" "not a struct")
    need (!O.sealedFrom T S.module) (err "perm.struct" "the struct is sealed: its fields are opened only in its own module")
    need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
    match c with
    | .whole t =>
      let S1 ← writes K D O S rp
        (.opened (fs.map fun e =>
          (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) (O.linear T))
      inRest <| checkStmt sig J S1 s
    | .moved =>
      let S1 ← writes K D O S rp (.opened (fs.map fun e => (e.1, e.2, .moved)) false)
      inRest <| checkStmt sig J S1 s
    | .opened _ _ => throw (err "core.check.unpack" "the place is already open")
    | .anyOpen .. => throw (err "core.check.unpack" "the place is an open trait value")
  | .destruct p s => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.destruct" "the place is not whole")
    let some fs := D.fieldsOf T | throw (err "core.check.destruct" "not a struct")
    need (!O.sealedFrom T S.module) (err "perm.struct" "the struct is sealed: its fields are opened only in its own module")
    need (O.destructible T) (err "core.check.destruct" "the fields may not be taken apart here")
    need (match rp.root with
        | .loc x => (S.lookup x).any fun l => l.access == .owned
        | .stat _ => false)
      (err "core.check.destruct" "the struct is not owned")
    need (canWrite K S rp) (err "core.check.hold" "the place is held")
    let S1 ← writes K D O S rp
      (.opened (fs.map fun e =>
        (e.1, K.substTy (K.siblings t fs) e.2, .whole (K.part t (.field e.1)))) false)
    inRest <| checkStmt sig J S1 s
  | .pack p proofs s => do
    let (rp, T, c) ← place K D O S p
    if let .anyOpen m t _ pc := c then
      -- `core.any.close`
      need proofs.isEmpty (err "core.any.close" "pack of a trait value takes no proofs")
      let .whole _ := pc | throw (err "core.any.close" "the payload is not whole")
      need (S.held.all fun e => !(rp.push .any).prefixOf e.1)
        (err "core.any.close" "a hold on the payload is in force")
      let x ← fresh S
      let t' := if m == .shr then t else K.var x
      let S1 ← writes K D O S rp (.whole t')
      inRest <| checkStmt sig J (S1.addLogic [(x, K.snap T)]) s
    else do
      let .opened cs _ := c | throw (err "core.check.pack" "the place is not open")
      let some fs := D.fieldsOf T | throw (err "core.check.pack" "not a struct")
      need (cs.map Prod.fst == fs.map Prod.fst) (err "core.check.pack" "the open fields are not the struct's")
      let ts ← cs.mapM fun e =>
        match e.2.2 with
        | .whole t => pure t
        | _ => throw (err "core.check.pack" s!"the field {e.1} is not whole")
      let σ : Inst Tm LT := { terms := (cs.map Prod.fst).zip ts }
      need (cs.all fun e =>
          match fs.lookup e.1 with
          | some U =>
            let expected := K.substTy σ U
            O.convTy S.logic proofs e.2.1 expected ||
              match e.2.1, expected with
              | .logical A, .logical B => K.isPerm A && K.isPerm B && O.conv S.logic [] A B
              | _, _ => false
          | none => true)
        (err "core.check.pack" "a field's type is not its declared type at the fields' values")
      need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
      let S1 ← writes K D O S rp (.whole (K.struct T ((cs.map Prod.fst).zip ts)))
      inRest <| checkStmt sig J S1 s
  | .anyHold x T Cs ts k s => do
    let .any binders ls (.logical B) := T
      | throw (err "core.any.held" "the type built is not a logical trait value type")
    need (O.anyType T) (err "core.any.type"
      "a binder names a trait twice or out of declaration order, or the body holds a hidden type inline")
    let some A := K.anyLT T | throw (err "core.any.held" "the trait value type has no form in L")
    need (Cs.length == binders.length && ts.length == ls.length)
      (err "core.any.construct" "the witnesses differ in number from the binders")
    let some pv := S.perms.lookup k | throw (err "core.any.construct" s!"no permission {k} in L")
    need pv.lent.isNone (err "core.any.construct" s!"the permission {k} is borrowed")
    need (!pinned S k) (err "core.check.enter.pinned" s!"the pinned permission {k} is hidden in a trait value")
    need (!permHeld S k false) (err "core.check.hold" s!"the permission {k} is held")
    let .logical B' := anyAt K Cs ts (.logical B)
      | throw (err "core.any.construct" "the body is not a logical type at the witnesses")
    need (O.conv S.logic [] pv.ty B')
      (err "core.any.construct" "the value is not of the body's type at the witnesses")
    need ((binders.zip Cs).all fun e => (boundsAt K Cs ts e.1.1).all fun b => O.implements e.2 b)
      (err "core.any.construct" "a witness does not meet its binder's bound")
    need ((binders.zip Cs).all fun e => e.1.2 || !O.linear e.2)
      (err "core.any.construct" "a linear witness for a binder whose bound is not ?Discard")
    let σ : Inst Tm LT := { terms := ts.mapIdx fun j t => (anyLogical 0 j, t) }
    need ((ls.zip ts).all fun e => O.hasType S.logic e.2 (K.subst σ e.1))
      (err "core.any.construct" "a logical witness does not have its binder's type")
    need (Cs.all (typeWitnessOk K S T)) (err "core.any.witness"
      "a witness mentions a name that is not closed and that the trait value type does not mention")
    need (ts.all (logicWitnessOk K S))
      (err "core.any.witness" "a logical witness mentions a name that is not closed")
    need (decide (x ∉ S.names)) (err "core.any.construct" s!"the name {x} is not fresh")
    let S1 := S.removePerm k
    inRest <| checkStmt sig J
      { S1 with
        logic := S1.logic ++ [(x, K.permSnap A)]
        perms := S1.perms ++ [(x, { ty := A, snap := K.var x })] } s
  | .openAny p T names lnames body => do
    let (rp, T', c) ← place K D O S p
    let .whole t := c | throw (err "core.any.open" "the place is not whole")
    need (O.convTy S.logic [] T' T) (err "core.any.open" "the place is not of the type the open writes")
    let .any binders ls bodyTy := T | throw (err "core.any.open" "the place is not a trait value")
    need ((rp.root matches .loc _) && rp.path.all fun j => j matches .any || j matches .field _)
      (err "core.any.open" "an element, a range, a payload of a variant or a static is not opened; hold it by & first")
    need (names.length == binders.length && lnames.length == ls.length)
      (err "core.any.open" "the names differ in number from the binders")
    let e ← fresh S
    need (decide (e :: names ++ lnames).Nodup && (names ++ lnames).all fun y =>
        decide (y ∉ S.names) && !S.openParams.contains y && !(S.opened.map Prod.fst).contains y)
      (err "core.any.open" "the names an open binds are not fresh")
    let isOwned : Bool := match rp.root with
      | .loc x => (S.lookup x).any fun l => l.access == .owned
      | .stat _ => false
    let m : Mode ←
      if canWrite K S rp then pure (if isOwned then .val else .mut)
      else if canRead K S rp then pure .shr
      else throw (err "core.check.hold" "the place is held by &mut")
    let Cs := names.map CTy.param
    let ts := lnames.map K.var
    need ((names.zip binders).all fun q => (boundsAt K Cs ts q.2.1).all fun b => O.implements (.param q.1) b)
      (err "core.any.open" "the declarations do not give an opened type its binder's bounds")
    let U := anyAt K Cs ts bodyTy
    let S1 ← writes K D O S rp (.anyOpen m t U (.whole (K.var e)))
    inChild 0 <| checkStmt sig J (openedState K (S1.addLogic [(e, K.snap U)]) T binders ls names lnames) body
  | .case o h arms => do
    let (T, t, S1) ← operand K D O S o
    let some vs := D.variants T | throw (err "core.check.case" "not an enum or a bool")
    need (arms.map Prod.fst == vs.map Prod.fst) (err "core.check.case" "the arms are not the variants")
    need (decide (h ∉ S.names)) (err "core.check.case" s!"the name {h} is not fresh")
    let mut i := 0
    for a in arms.attach do
      have : sizeOf a.1.2.2 < 1 + sizeOf o + sizeOf h + sizeOf arms := by
        have h := List.sizeOf_lt_of_mem a.2
        have h2 : sizeOf a.1.2.2 < sizeOf a.1 := by
          rcases a with ⟨⟨a, b, c⟩, _⟩
          simp
          omega
        omega
      let some Us := vs.lookup a.1.1 | throw (err "core.check.case" "no such variant")
      let payload := Us.filter fun U => !U.isLogical
      let binds := a.1.2.1
      need (match binds with
          | none => true
          | some xs => xs.length == payload.length && decide xs.Nodup &&
              !xs.contains h && xs.all fun x => decide (x ∉ S1.names))
        (err "core.check.case" "the names an arm binds are not fresh, or differ in number from the payload")
      need ((payloadNames h Us.length).all fun y => decide (y ∉ S.names) && !(binds.getD []).contains y)
        (err "core.check.case" s!"the payload names of {h} are not fresh")
      inChild i <| checkStmt sig J (armState K S S1 T t h a.1.1 binds Us) a.1.2.2
      i := i + 1
  | .casePlace ex p h arms => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.case" "the place is not whole")
    let some vs := D.variants T | throw (err "core.check.case" "not an enum or a bool")
    need (arms.map Prod.fst == vs.map Prod.fst) (err "core.check.case" "the arms are not the variants")
    need (decide (h ∉ S.names)) (err "core.check.case" s!"the name {h} is not fresh")
    need (if ex then canWrite K S rp else canRead K S rp) (err "core.check.hold" "the place is held")
    let mut i := 0
    for a in arms.attach do
      have : sizeOf a.1.2 < 2 + sizeOf p + sizeOf h + sizeOf arms := by
        have h := List.sizeOf_lt_of_mem a.2
        have h2 : sizeOf a.1.2 < sizeOf a.1 := by
          rcases a with ⟨⟨a, b⟩, _⟩
          simp
          omega
        omega
      let some Us := vs.lookup a.1.1 | throw (err "core.check.case" "no such variant")
      let ys := payloadNames h Us.length
      need (ys.all fun y => decide (y ∉ S.names))
        (err "core.check.case" s!"the payload names of {h} are not fresh")
      let S2 := S.addLogic (armFacts K T t h a.1.1 Us)
      inChild i <| checkStmt sig J
        { S2 with known := (rp, a.1.1) :: S2.known
                  payloads := (rp, a.1.1, K.variant T a.1.1 (ys.map K.var)) :: S2.payloads } a.1.2
      i := i + 1
  | .select p v pr s => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.select" "the place is not whole")
    let some vs := D.union T | throw (err "core.check.select" "not a union")
    need ((vs.map Prod.fst).contains v) (err "core.check.select" s!"no variant {v}")
    need (O.hasType S.logic pr (K.isVariant T t v)) (err "core.check.select" "the proof does not fix the variant")
    inRest <| checkStmt sig J { S with known := (rp, v) :: S.known } s
  | .selectVal o v pr h xs s => do
    let (T, t, S1) ← operand K D O S o
    let some vs := D.union T | throw (err "core.check.select" "not a union")
    let some Us := vs.lookup v | throw (err "core.check.select" s!"no variant {v}")
    need (O.hasType S.logic pr (K.isVariant T t v)) (err "core.check.select" "the proof does not fix the variant")
    need (decide (h ∉ S.names)) (err "core.check.select" s!"the name {h} is not fresh")
    let payload := Us.filter fun U => !U.isLogical
    need (xs.length == payload.length && decide xs.Nodup && !xs.contains h &&
        xs.all fun x => decide (x ∉ S1.names))
      (err "core.check.select" "the names select binds are not fresh, or differ in number from the payload")
    need ((payloadNames h Us.length).all fun y => decide (y ∉ S.names) && !xs.contains y)
      (err "core.check.select" s!"the payload names of {h} are not fresh")
    inRest <| checkStmt sig J (armState K S S1 T t h v (some xs) Us) s
  | .join j listed params body rest => do
    let outer ← takeJumps j
    let params ← paramsHere K O S listed params
    inChild 1 <| checkStmt sig ((j, { listed, params, base := S }) :: J) S rest
    let (U, moved, shaped) ← takeDiffs j
    putJumps j outer
    let Sb ← enters K O S listed params U moved shaped
    inChild 0 <| checkStmt sig J Sb body
  | .jump j as => do
    let some js := J.lookup j | throw (err "core.check.join" s!"no join point {j}")
    arrives K O S j js as
  | .loop l listed params inits exitListed exitParams body rest => do
    let params ← paramsHere K O S listed params
    let exitParams ← paramsHere K O S exitListed exitParams
    let head : JoinSig Tm LT := { listed, params, base := S }
    let exit : JoinSig Tm LT := { listed := exitListed, params := exitParams, base := S }
    let outerHead ← takeJumps l
    let outerExit ← takeJumps (l ++ ".exit")
    arrives K O S l head inits
    let _ ← takeDiffs l
    let saved ← get
    let mut U : List String := []
    let mut stable := false
    for _ in List.range (S.locals.length + 1) do
      if !stable then
        modify fun g => { g with diffs := saved.diffs }
        -- Entering, every local is as at the loop: none is moved-out on
        -- every arrival at the head that is not moved-out before it.
        let Sb ← enters K O S listed params U []
        inChild 0 <| checkStmt sig ((l, head) :: (l ++ ".exit", exit) :: J) Sb body
        -- the head takes no shapes either: a partly moved local merges as
        -- unavailable there (`core.check.loop`)
        let (d0, _, sh) ← takeDiffs l
        let d := d0 ++ sh.map Prod.fst
        if d.all (U.contains ·) then stable := true else U := (U ++ d).eraseDups
    need stable (err "core.check.loop" "the locals unavailable at the loop head do not settle")
    let (Ue0, movedE, shapedE) ← takeDiffs (l ++ ".exit")
    -- a loop's exit takes no shapes: a partly moved local there merges as
    -- the plain rule says (`core.check.loop`)
    let Ue := Ue0 ++ shapedE.map Prod.fst
    putJumps l outerHead
    putJumps (l ++ ".exit") outerExit
    let Sa ← enters K O S exitListed exitParams Ue movedE
    inChild 1 <| checkStmt sig J Sa rest
  | .continue l as => do
    let some js := J.lookup l | throw (err "core.check.loop" s!"no loop {l}")
    arrives K O S l js as
  | .break l as => do
    let some js := J.lookup (l ++ ".exit") | throw (err "core.check.loop" s!"no loop {l}")
    arrives K O S (l ++ ".exit") js as
  | .ret o gs => do
    let .owned R := sig.ret | throw (err "core.check.return" "an accessor returns places")
    let (T, t, S1) ← operand K D O S o
    -- the logical results come first, and the result's type names them
    -- (`core.check.logical-results`)
    need (sig.results ≤ gs.length && sig.results ≤ sig.gives.length)
      (err "core.check.return" "a logical result is not returned")
    let (ρ, gs) ← logicalResults K O S1 (sig.gives.take sig.results) gs {}
    let R := if sig.results == 0 then R else K.substTy ρ R
    need (O.convTy S1.logic [] T R) (err "core.check.return" "the result has another type")
    need (S1.locals.all fun e => !e.2.content.hasAnyOpen)
      (err "core.any.exit" "a trait value is still open at a return; pack it first")
    need (S1.locals.all fun e => e.2.access != .owned || discardable O e.2.ty e.2.content)
      (err "core.check.return" "a local is neither moved-out nor plain")
    need (dropSelf O sig S1) (err "core.check.drop-def" "self is neither whole nor open with droppable fields")
    need S1.holds.isEmpty (err "core.check.hold.exit" "a hold is in force at a return")
    need (closedGives K S1 sig.closed gs sig.gives)
      (err "core.any.witness" "the term returned for a Closed result is not closed")
    leaves K O sig S1 { terms := [(sig.result, t)] } gs
  | .retPlaces ps gs => do
    let .places cs := sig.ret | throw (err "core.check.return" "return places is only for an accessor")
    let (ts, rps, hs) ← yields K D O sig S ps cs
    need (S.holds.all fun h => hs.contains h.name)
      (err "core.check.hold.exit" "a hold is in force that the yielded places are not rooted in")
    need (S.locals.all fun e => e.2.access != .owned || !e.2.content.hasAnyOpen)
      (err "core.any.exit" "an owned trait value is still open at a return; pack it first")
    need (S.locals.all fun e => e.2.access != .owned || discardable O e.2.ty e.2.content)
      (err "core.check.return" "a local is neither moved-out nor plain")
    let fvs ← freshNames K S cs.length
    let S0 := S.addLogic ((fvs.zip cs).map fun e => (e.1, K.snap e.2.2))
    let S1 ← writesAll K D O S0
      ((rps.zip fvs).filterMap fun e => if e.1.2 then some (e.1.1, K.var e.2) else none)
    let S2 ← unwinds K D O S1
    need (S2.locals.all fun e => !e.2.content.hasAnyOpen)
      (err "core.any.exit" "a trait value left open at a return is not whole when the returned holds are released")
    need (closedGives K S2 sig.closed gs sig.gives)
      (err "core.any.witness" "the term returned for a Closed result is not closed")
    leaves K O sig S2
      { terms := [(finalName sig.result,
          resultTerm K (.tuple (cs.map (·.2))) ((rps.zip (ts.zip fvs)).map fun e => if e.1.2 then K.var e.2.2 else e.2.1)),
          (sig.result, resultTerm K (.tuple (cs.map (·.2))) ts)] } gs
  | .abort k => do
    let some pv := S.perms.lookup k | throw (err "core.check.abort" s!"no permission {k} in L")
    need (K.isAbort pv.ty) (err "core.check.abort" s!"the permission {k} is not Abort")
    need (!permHeld S k true) (err "core.check.hold" s!"the permission {k} is held by &mut")
  | .absurd t => do
    let t ← termHere K O S t K.falseProp
    need (O.hasType S.logic t K.falseProp) (err "core.check.absurd" "the term does not prove False")
  | .endE x s => do
    let some l := S.lookup x | throw (err "core.check.end" s!"no local {x}")
    need (l.access == .owned) (err "core.check.end" s!"{x} is not an owned local")
    need (discardable O l.ty l.content) (err "core.check.end" s!"{x} is neither moved-out nor plain")
    need (S.held.all fun e => e.1.root != .loc x) (err "core.check.end" s!"a hold is in force on {x}")
    inRest <| checkStmt sig J (S.removeLocal x) s
  | .clear p s => do
    let (rp, T, c) ← place K D O S p
    need rp.clearable (err "core.check.clear" "the place is not a local or a field of one")
    need (discardable O T c) (err "core.check.clear" "the place is neither moved-out nor plain")
    need (canWrite K S rp) (err "core.check.hold" "the place is held, or is not exclusive")
    let S1 ← writes K D O S rp .moved
    inRest <| checkStmt sig J S1 s
  | .hold x ex p us s => do
    let (rp, T, c) ← place K D O S p
    let .whole t := c | throw (err "core.check.hold" "the place is not whole")
    need (!ex || !(rp.root matches .stat _)) (err "core.check.static" "a static is not held by &mut")
    need (!ex || exclusive S rp) (err "core.check.hold" "a &mut hold of a place that is not exclusive")
    let left ← apartFrom K O S (rp, modeOf ex) S.held us
    need left.isEmpty (err "core.check.apart" "a proof is given for no pair")
    need (decide (x ∉ S.names)) (err "core.check.hold" s!"the name {x} is not fresh")
    inRest <| checkStmt sig J
      { S with
        locals := S.locals ++ [(x, { ty := T, access := .lent ex, content := .whole t })]
        holds := S.holds ++ [{ name := x, held := [(rp, modeOf ex)] }] } s
  | .holdCall x f as ls ys us s => do
    let (fs, σ, S2, ws, used, pu) ← passes K D O S f as ls us
    need (fs.scopeEnter.isNone && !fs.scopeExit) (err "core.check.enter" "a scope function is not called as an accessor")
    let .places cs := fs.ret | throw (err "core.check.accessor" "the function does not yield places")
    need (!cs.isEmpty) (err "core.check.accessor" "the accessor yields no place")
    need (decide (x ∉ S2.names)) (err "core.check.accessor" s!"the name {x} is not fresh")
    let es ← freshNames K (S2.addLogic [(x, K.snap .never)]) cs.length
    let (S3, σ') ← gives K (S2.addLogic ((es.zip cs).map fun e => (e.1, K.snap (K.substTy σ e.2.2))))
      (σ.bind fs.result (resultTerm K (yieldedLocal K σ cs es).ty (es.map K.var))) ys
      (fs.gives.filter fun g => !K.mentionsFinal g.2)
    need (!ys.contains x) (err "core.check.accessor" s!"the name {x} is bound twice")
    inRest <| checkStmt sig J
      { S3 with
        locals := S3.locals ++ [(x, yieldedLocal K σ cs es)]
        holds := S3.holds ++
          [{ name := x
             held := used.filter (·.2 ≠ .val)
             perms := pu.filter (·.2 ≠ .val)
             kind := .accessor σ' (fs.gives.filter fun g => K.mentionsFinal g.2) ws fs.result }] }
      s
  | .release x zs s => do
    let S1 ← releases K D O S x zs
    inRest <| checkStmt sig J S1 s
  | .enter v f x key pin facts s => do
    let some fs := D.sig f.callee | throw (err "core.check.enter" "no such function")
    let some exit := fs.scopeEnter | throw (err "core.check.enter" "the function does not implement Scope::enter")
    need (!fs.scopeExit && fs.results == 1) (err "core.check.enter" "enter returns one logical key")
    let σ0 ← instantiate K O S.logic fs.typeParams fs.generic f
    closedArgs K S fs f
    let some h := S.holds.find? (·.name == x) | throw (err "core.check.enter" s!"{x} is not bound by a hold")
    need (!h.entered) (err "core.check.enter" "the hold was entered before")
    let some l := S.lookup x | throw (err "core.ctx" s!"no local {x}")
    need (l.access == .lent false) (err "core.check.enter" "the hold is not of mode &")
    let .whole t := l.content | throw (err "core.check.enter" "the held place is not whole")
    let [(self, .shr, P)] := fs.params | throw (err "core.check.enter" "enter takes &self alone")
    need (O.convTy S.logic [] l.ty (K.substTy σ0 P)) (err "core.check.enter" "the held place has another type")
    need fs.needs.isEmpty (err "core.check.enter" "enter has a needs block")
    let .owned R := fs.ret | throw (err "core.check.enter" "enter yields places")
    let (S0, σ) ← gives K S (σ0.bind self t) [key] (fs.gives.take 1)
    need (S0.perms.lookup key).isNone (err "core.check.enter" "the key is a logical value")
    need (decide (v ∉ S0.names)) (err "core.check.enter" s!"the name {v} is not fresh")
    let T := K.substTy σ R
    let (S1, _) ← gives K
      { S0 with
        locals := S0.locals ++ [(v, { ty := T, content := .whole (K.var v) })]
        logic := S0.logic ++ [(v, K.snap T)] }
      (σ.bind fs.result (K.var v)) (pin :: facts) (fs.gives.drop 1)
    let target := { f with callee := .fn exit, indices := f.indices ++ [K.var key] }
    need (S1.perms.lookup pin).isSome (err "core.check.enter" "enter does not give a permission")
    inRest <| checkStmt sig J
      { S1 with
        holds := S1.holds.map fun h' =>
          if h'.name = x then { h' with entered := true, pinned := some pin, exitFn := some target }
          else h' } s
termination_by s => sizeOf s

/-- `ErasedSig`. -/
def erasedSig (fs : FnSig Tm LT) : Chk Unit := do
  for q in fs.params do
    need (O.erasable q.2.2) (err "fn.erase.signature" s!"the parameter {q.1} has a runtime type")
  let .owned R := fs.ret | throw (err "fn.erase.signature" "an erased function yields no places")
  need (O.erasable R) (err "fn.erase.signature" "the result has a runtime type")
  for q in fs.needs do
    need (!(q.perm && O.root q.ty) || q.mode == .shr)
      (err "fn.erase.signature" s!"the root {q.name} is taken by value or by &mut")
  for g in fs.gives do
    need (!O.root g.2) (err "fn.erase.signature" s!"the root {g.1} is given")
  need (!fs.cAbi && fs.scopeEnter.isNone && !fs.scopeExit && !fs.dropDef)
    (err "fn.erase.signature" "an erased function has no C ABI and implements no scope or drop")

def noStatic (b : Bool) : Chk Unit :=
  need b (err "fn.erase.body" "a static or a function address in an erased body")

/-- `ErasedRVal`. -/
def erasedRVal : RVal Tm LT → Chk Unit
  | .term _ => pure ()
  | .use o => noStatic o.noStatic
  | .call f as ls _ _ => do
    let some fs := D.sig f.callee | throw (noSig f.callee)
    need fs.erased (err "fn.erase.body" "a call of a function that is not erased")
    noStatic (as.all (·.noStatic) && ls.all (·.noStatic))
  | .callPtr .. => throw (err "fn.erase.body" "a call through a pointer")
  | .struct _ fs _ => noStatic (fs.all (·.2.noStatic))
  | .variant _ _ os _ | .tuple os .. | .array _ os => noStatic (os.all (·.noStatic))
  | .repeated o _ => noStatic o.noStatic
  | .len p => noStatic p.noStatic
  | .replace p o => noStatic (p.noStatic && o.noStatic)
  | .transport o _ _ => noStatic o.noStatic
  | .anyMk .. => throw (err "fn.erase.body" "a trait value is not built in an erased body yet")

/-- `ErasedBody`. -/
partial def erasedBody : Stmt Tm LT → Chk Unit
  | .var x T s => do
    need (O.erasable T) (err "fn.erase.body" s!"the local {x} has a runtime type")
    erasedBody s
  | .assign p r s => do noStatic p.noStatic; erasedRVal D r; erasedBody s
  | .letE _ _ _ s | .endE _ s | .release _ _ s => erasedBody s
  | .clear p s | .bind _ p s => do noStatic p.noStatic; erasedBody s
  | .take _ p s | .put p _ s | .unpack p s | .destruct p s | .pack p _ s | .select p _ _ s
  | .hold _ _ p _ s => do noStatic p.noStatic; erasedBody s
  | .case o _ arms => do noStatic o.noStatic; for a in arms do erasedBody a.2.2
  | .selectVal o _ _ _ _ s => do noStatic o.noStatic; erasedBody s
  | .casePlace _ p _ arms => do noStatic p.noStatic; for a in arms do erasedBody a.2
  | .join _ _ _ b s => do erasedBody b; erasedBody s
  | .jump _ as => noStatic (as.all (·.noStatic))
  | .ret o gs => noStatic (o.noStatic && gs.all (·.noStatic))
  | .loop .. | .continue .. | .break .. => throw (err "fn.erase.body" "a loop in an erased body")
  | .abort _ => throw (err "fn.erase.body" "abort in an erased body")
  | .absurd _ => pure ()
  | .retPlaces .. => throw (err "fn.erase.signature" "an erased function yields no places")
  | .holdCall .. => throw (err "fn.erase.body" "an accessor call in an erased body")
  | .enter .. => throw (err "fn.erase.body" "enter in an erased body")
  | .openAny .. | .anyHold .. => throw (err "fn.erase.body" "a trait value is not opened or built in an erased body yet")

/-- The state a function body is checked from (`FnChecks`). -/
def entryState (sig : FnSig Tm LT) : State Tm LT :=
    { locals := sig.params.map fun q =>
        (q.1, { ty := q.2.2
                access := (match q.2.1 with
                  | .val => .owned
                  | .shr => .lent false
                  | .mut => .lent true)
                content := .whole (K.var q.1) })
      logic := sig.generic ++ sig.params.map (fun q => (q.1, K.snap q.2.2)) ++
        sig.needs.map fun q => (q.name, if q.perm then K.permSnap q.ty else q.ty)
      openParams := (sig.typeParams.map TyParam.name ++ sig.generic.map Prod.fst).filter
        (· ∉ sig.closed)
      closedVars := sig.closed
      module := sig.module
      perms := sig.needs.filterMap fun q =>
        if q.perm then
          some (q.name, { ty := q.ty, snap := K.var q.name
                          lent := (match q.mode with
                            | .val => none
                            | .shr => some false
                            | .mut => some true) })
        else none }

/-- Fill in the holes and current values of a body (`elab.hole`): check
it as `checkFn` does, resolving each where it stands, and list what each
id resolved to. Elaboration writes these in, and the program it then
gives is checked with none left. -/
def fillFn (sig : FnSig Tm LT) (body : Stmt Tm LT) : Chk (List (Nat × Tm)) := do
  let ((), g) ← (checkStmt K D O sig [] (entryState K sig) body).run { filling := true }
    |>.mapError CoreError.here
  pure g.fills

/-- `FnChecks`. -/
def checkFn (sig : FnSig Tm LT) (body : Stmt Tm LT) : Chk Unit := do
  if sig.erased then
    erasedSig O sig
    erasedBody D O body
  (checkStmt K D O sig [] (entryState K sig) body).run' {} |>.mapError CoreError.here

end Proverb.CoreSpec

import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Run

/-!
# The runtime IR, run

An interpreter of the IR that erasure produces (`CoreSpec.Erase`), on the
same heap of blocks of cells as the run of chapter 13 Core
(`CoreSpec.Run`). Running a program's Core and running its erased IR must
end the same way; `core-run` prints both and `cargo xtask diff-run --core`
compares them with each other and with the compiled program.

A value of an IR type is a list of cells: one for a scalar, a pointer or a
function address; two for a slice (its data pointer and its length); the
sum of the fields for a struct; for an enum, one for the tag and then the
largest payload, the cells past the variant's own payload left empty.

A local is a block of its own, except a parameter passed by reference: its
local names the caller's place, whose type the local has. Statics are
blocks stored before the run. An empty cell may be copied as part of an
aggregate, but a step that needs its value (a branch, an index, a tag, a
pointer to follow, a function to call) is stuck on it.
-/
namespace Proverb.CoreSpec.IRRun
open Proverb.CoreSpec Proverb.CoreSpec.Erase
open Proverb.CoreSpec.Run (Cell Loc Stop Heap stuck tick alloc writeCells Outcome)

structure Frame where
  /-- Where each local is stored, by index. -/
  locals : Array Loc
  types : Array IType

/-- How a statement ended. -/
inductive Flow where
  | normal
  | ret (cells : List Cell)
  | brk (l : Nat)
  | cont (l : Nat)
  deriving Inhabited

def structFields (P : IProgram) (n : String) : Run.M (List (String × IType)) :=
  match P.structs.lookup n with
  | some fs => pure fs
  | none => stuck s!"no struct {n}"

def enumVariants (P : IProgram) (n : String) : Run.M (List (String × List IType)) :=
  match P.enums.lookup n with
  | some vs => pure vs
  | none => stuck s!"no enum {n}"

/-- The number of cells of a value of type `t`. -/
partial def size (P : IProgram) : IType → Run.M Nat
  | .u32 | .int .. | .bool | .char | .float _ | .ptr _ | .fnPtr .. => pure 1
  | .unit => pure 0
  | .slice _ => pure 2
  | .array t n => return n * (← size P t)
  | .struct n => do
    (← structFields P n).foldlM (fun k (_, t) => return k + (← size P t)) 0
  | .enum n => do
    let sizes ← (← enumVariants P n).mapM fun (_, ts) =>
      ts.foldlM (fun k t => return k + (← size P t)) 0
    return 1 + sizes.foldl max 0

/-- The cells at a location, empty ones included. -/
def readRaw (l : Loc) (n : Nat) : Run.M (List Cell) := do
  let h ← get
  let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
  if l.off + n > b.size then stuck "a read outside its block"
  pure ((List.range n).map fun i => b[l.off + i]!)

def full : Cell → Run.M Cell
  | .empty => stuck "a read of an empty cell"
  | c => pure c

def asNat : Cell → Run.M Nat
  | .int v => if v < 0 then stuck "a negative index" else pure v.toNat
  | .empty => stuck "a read of an empty cell"
  | _ => stuck "an index that is not an integer"

def asLoc : Cell → Run.M Loc
  | .ptr b o => pure ⟨b, o⟩
  | .empty => stuck "a read of an empty cell"
  | _ => stuck "a dereference of a value that is not a pointer"

def offsetBy (l : Loc) (k : Nat) : Loc := ⟨l.block, l.off + k⟩

/-- The value of an index. -/
def index (fr : Frame) : Index → Run.M Nat
  | .literal n => pure n
  | .local l => do asNat ((← readRaw fr.locals[l]! 1).headD .empty)
  | .deref l => do
    let p ← asLoc ((← readRaw fr.locals[l]! 1).headD .empty)
    asNat ((← readRaw p 1).headD .empty)

/-- The data and length of an array or slice at a location. -/
def sequence (l : Loc) : IType → Run.M (Loc × Nat × IType)
  | .array t n => pure (l, n, t)
  | .slice t => do
    match ← readRaw l 2 with
    | [p, n] => pure (← asLoc p, ← asNat n, t)
    | _ => stuck "a slice of the wrong size"
  | _ => stuck "an element of a value that is neither an array nor a slice"

/-- The location and type of a place. -/
def place (P : IProgram) (fr : Frame) (p : IPlace) : Run.M (Loc × IType) := do
  let mut (l, t) ← match p.root with
    | .local x => pure (fr.locals[x]!, fr.types[x]!)
    | .static x => do
      match (← get).statics.lookup x with
      | some (.at l _ _) => pure (l, (P.statics.find? (·.1 == x)).map (·.2.1) |>.getD .unit)
      | _ => stuck s!"{x} is not a static"
  for proj in p.path do
    match proj, t with
    | .deref, .ptr u => l ← asLoc ((← readRaw l 1).headD .empty); t := u
    | .field i, .struct n => do
      let fs ← structFields P n
      let some (_, u) := fs[i]? | stuck "no such field"
      let off ← (fs.take i).foldlM (fun k (_, t) => return k + (← size P t)) 0
      l := offsetBy l off; t := u
    | .element ix, _ => do
      let (data, n, u) ← sequence l t
      let i ← index fr ix
      if i ≥ n then stuck "an element past the end"
      l := offsetBy data (i * (← size P u)); t := u
    | .payload v f, .enum n => do
      let some (_, ts) := (← enumVariants P n)[v]? | stuck "no such variant"
      let some u := ts[f]? | stuck "no such payload field"
      let off ← (ts.take f).foldlM (fun k t => return k + (← size P t)) 0
      l := offsetBy l (1 + off); t := u
    | _, _ => stuck "a projection the place's type does not have"
  pure (l, t)

def operand (P : IProgram) (fr : Frame) : IOperand → Run.M (List Cell)
  | .read p => do let (l, t) ← place P fr p; readRaw l (← size P t)
  | .function g => pure [.fn g []]
  | .u32 n => pure [.int n]
  | .integer _ _ v => pure [.int v]
  | .bool b => pure [.bool b]
  | .char c => pure [.char c]
  | .unit => pure []

/-- The width and signedness of an integer type. -/
def intType : IType → Option (Nat × Bool)
  | .u32 => some (32, false)
  | .int w s => some (w, s)
  | _ => none

def lookupFn (P : IProgram) (g : String) : Run.M IFunction :=
  match P.functions.find? (·.name == g) with
  | some f => pure f
  | none => stuck s!"no function {g}"

mutual

partial def callFn (P : IProgram) (g : String) (args : List (IArg × Frame)) : Run.M (List Cell) := do
  tick
  let f ← lookupFn P g
  let some body := f.body | stuck s!"a call of {g}, which has no body"
  if f.params.length != args.length then stuck "a call with the wrong number of arguments"
  let types := f.locals.toArray.map (·.2)
  -- Every local gets a block; a by-reference parameter's is replaced by
  -- the caller's place.
  let mut locals : Array Loc := #[]
  let mut owned : List Loc := []
  for t in types do
    let l ← alloc (List.replicate (← size P t) .empty)
    locals := locals.push l
    owned := l :: owned
  for ((x, _), (a, caller)) in f.params.zip args do
    match a with
    | .value o => writeCells locals[x]! (← operand P caller o)
    | .shared p | .mutable p => do
      let (l, _) ← place P caller p
      locals := locals.set! x l
  let fr : Frame := { locals, types }
  let flow ← exec P fr body
  for l in owned do Run.free l
  match flow with
  | .ret cs => pure cs
  | _ => stuck s!"{g} ended without returning"

partial def value (P : IProgram) (fr : Frame) (dest : IType) : IValue → Run.M (List Cell)
  | .use o => operand P fr o
  | .prim op mode a b => do
    let a ← operand P fr a
    let b ← operand P fr b
    let compare (c : CmpOp) : Run.M (List Cell) :=
      match a, b with
      | [.int x], [.int y] | [.char x], [.char y] => pure [.bool (Prim.cmp c x y)]
      | [.bool x], [.bool y] => pure [.bool (Prim.cmp c x.toNat y.toNat)]
      | _, _ => stuck "a comparison of operands of another type"
    let arith (o : ArithOp) : Run.M (List Cell) :=
      match intType dest, a, b with
      | some (w, s), [.int x], [.int y] => Run.ofPrim (Prim.arith o mode w s x y)
      | _, [.bool x], [.bool y] =>
        match o with
        | .and => pure [.bool (x && y)]
        | .or => pure [.bool (x || y)]
        | .xor => pure [.bool (x != y)]
        | _ => stuck "arithmetic on booleans"
      | _, _, _ => stuck "arithmetic on operands of another type"
    match op with
    | .add => arith .add | .sub => arith .sub | .mul => arith .mul
    | .div => arith .div | .mod => arith .rem
    | .shl => arith .shl | .shr => arith .shr
    | .and => arith .and | .or => arith .or | .xor => arith .xor
    | .eq => compare .eq | .ne => compare .ne | .lt => compare .lt
    | .le => compare .le | .gt => compare .gt | .ge => compare .ge
  | .not o => do
    match intType dest, ← operand P fr o with
    | some (w, s), [.int x] => pure [.int (Prim.not w s x)]
    | _, [.bool x] => pure [.bool !x]
    | _, _ => stuck "a complement of an operand of another type"
  | .neg mode o => do
    match intType dest, ← operand P fr o with
    | some (w, s), [.int x] => Run.ofPrim (Prim.neg mode w s x)
    | _, _ => stuck "a negation of an operand of another type"
  | .convert mode o t => do
    match intType t, ← operand P fr o with
    | some (w, s), [.int x] => Run.ofPrim (Prim.convert mode w s x)
    | _, _ => stuck "a conversion of an operand of another type"
  | .call g as => callFn P g (as.map (·, fr))
  | .callPtr o as => do
    match ← operand P fr o with
    | [.fn g _] => callFn P g (as.map (·, fr))
    | _ => stuck "a call through a value that is not a function address"
  | .struct _ os => do return (← os.mapM (operand P fr)).flatten
  | .enum _ v os => do
    let cs := .tag v :: (← os.mapM (operand P fr)).flatten
    let n ← size P dest
    return cs ++ List.replicate (n - cs.length) .empty
  | .address p => do let (l, _) ← place P fr p; pure [.ptr l.block l.off]
  | .array os => do return (← os.mapM (operand P fr)).flatten
  | .arrayRepeat o => do
    let .array _ n := dest | stuck "a repeated array assigned to a non-array"
    let cs ← operand P fr o
    return (List.replicate n cs).flatten
  | .range p lo hi => do
    let (l, t) ← place P fr p
    let (data, n, u) ← sequence l t
    let lo ← index fr lo
    let hi ← index fr hi
    if lo > hi || hi > n then stuck "a range outside its sequence"
    let start := offsetBy data (lo * (← size P u))
    pure [.ptr start.block start.off, .int (hi - lo : Nat)]
  | .len p _ => do
    let (l, t) ← place P fr p
    let (_, n, _) ← sequence l t
    pure [.int n]

partial def exec (P : IProgram) (fr : Frame) : IStmt → Run.M Flow
  | .block ss => do
    for s in ss do
      match ← exec P fr s with
      | .normal => pure ()
      | flow => return flow
    pure .normal
  | .assign p v => do
    let (l, t) ← place P fr p
    writeCells l (← value P fr t v)
    pure .normal
  | .ite o a b => do
    match ← operand P fr o with
    | [.bool true] => exec P fr a
    | [.bool false] => exec P fr b
    | _ => stuck "a branch on a value that is not a boolean"
  | .case o arms => do
    let cs ← operand P fr o
    let .tag v ← full (cs.headD .empty) | stuck "a case on a value with no tag"
    let some (_, binds, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
    let mut off := 1
    for x in binds do
      let n ← size P fr.types[x]!
      writeCells fr.locals[x]! ((cs.drop off).take n)
      off := off + n
    exec P fr body
  | .casePlace p arms => do
    let (l, _) ← place P fr p
    let .tag v ← full ((← readRaw l 1).headD .empty) | stuck "a case on a value with no tag"
    let some (_, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
    exec P fr body
  | .loop l body => do
    let mut out := Flow.normal
    for _ in [0:100000] do
      tick
      match ← exec P fr body with
      | .normal => continue
      | .cont k => if k == l then continue else out := .cont k
      | .brk k => out := if k == l then .normal else .brk k
      | flow => out := flow
      break
    pure out
  | .brk l => pure (.brk l)
  | .cont l => pure (.cont l)
  | .ret o => do pure (.ret (← operand P fr o))
  | .abort => throw .abort
  | .endE _ => pure .normal

end

/-- Store every static before the run starts. -/
def allocStatics (P : IProgram) : Run.M Unit :=
  P.statics.forM fun (name, t, init) => do
    let cs := init.flatMap fun
      | .integer _ _ v => [Cell.int v]
      | .u32 n => [.int n]
      | .bool b => [.bool b]
      | .char c => [.char c]
      | _ => []
    let l ← alloc cs
    modify fun h => { h with statics := h.statics ++ [(name, .at l (.tuple []) none)] }

/-- Run `main` with no arguments. -/
def run (P : IProgram) (fuel : Nat := 100000) : Outcome :=
  match (do allocStatics P; callFn P "main" []).run { fuel := fuel } with
  | .ok (cs, _) => .returned cs
  | .error .abort => .aborted
  | .error (.stuck why) => .stuck why
  | .error .outOfFuel => .outOfFuel

end Proverb.CoreSpec.IRRun

import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.Prim

/-!
# Running erased code on values that are trees

The run of an erased program (`CoreSpec.Erase`) that the compiler performs
itself, to evaluate code when a program is compiled. It is the
reference for the compiler's evaluator (`compiler/crates/eval`).

`CoreSpec.IRRun` runs the same programs on bytes at addresses, as a
compiled program does. This run knows no bytes. A value is a tree: a
scalar, or a struct, an enum or an array of values. Every local of a call
is a cell holding one value, and a pointer is the name of a cell and a
path into its value. So what a pointer may reach is decided by the shape
of values alone, and nothing here depends on a layout except
the constants `sizeOf`, `offsetOf`, `alignOf`, `spareOf` and `enumOf`. The local storage charge
is independent of the target layout.

It runs only code erased for its exact types
(`Policy.alwaysSpecialize`). The forms a shared generic body uses to move
values whose size it does not know (`offset`, `slot`, `slotMark`,
`slotRelease`) and representation copies (`copyBytes`) are refused. A cast to the same pointer type
preserves its address. A change of referent is refused.

## The bounds

A run has three bounds, each counted here:

* *steps*: calls, loop turns, reached statics and copied aggregate nodes;
* *bytes*: 64 per tree node reserved for statics and live locals, independent of target;
* *depth*: live calls. A separate ceiling bounds live statements across all calls.
-/

namespace Proverb.CoreSpec.TreeRun
open Proverb.CoreSpec Proverb.CoreSpec.Erase Proverb.CoreSpec.Layout

/-- One step of a path into a value. -/
inductive Step where
  /-- Field `i` of a struct of `of` fields. -/
  | field (i of : Nat)
  | element (i : Nat)
  | payload (variant field : Nat)
  deriving BEq, Inhabited

inductive Val where
  /-- Storage nothing was written to. -/
  | empty
  | int (v : Int)
  | bool (b : Bool)
  | char (c : Nat)
  | unit
  /-- The address of a function. -/
  | fn (g : String)
  /-- A pointer: a cell and a path into its value. -/
  | ref (cell : Nat) (path : List Step)
  /-- A slice: `len` elements from `lo` of the array at a cell and path. -/
  | slice (cell : Nat) (path : List Step) (lo len : Nat)
  | struct (fields : Array Val)
  | enum (variant : Nat) (fields : Array Val)
  | array (elements : Array Val)
  /-- A value the compiler made for the run (`Mem.host`): code a macro
  builds, by the number of what it is and its parts. The run can move and
  copy it and cannot look inside. -/
  | made (what : Nat) (parts : Array Val)
  /-- A name is a scalar. Creating a binder from a name gives it a
  distinct identity which is retained across copies. -/
  | label (text : String)
  | binder (id : Nat) (text : String)
  /-- An opaque cursor over an immutable range of compiler inputs.
  Copying it is charged for the entire logical range. -/
  | pack (first len : Nat) (reversed : Bool)
  deriving Inhabited

structure Ref where
  cell : Nat
  path : List Step := []
  deriving Inhabited

inductive Bound where
  | steps | bytes | depth
  deriving BEq, Inhabited

inductive Stop where
  | abort
  /-- Undefined behaviour, or a form this run refuses. -/
  | stuck (why : String)
  | over (b : Bound)
  deriving Inhabited

structure Budget where
  steps : Nat := 10000000
  bytes : Nat := 256 * 2 ^ 20
  depth : Nat := 512

structure Mem where
  /-- Release ended frames without reusing their identities. -/
  cells : Std.HashMap Nat Val := {}
  next : Nat := 0
  allowed : Option (Std.HashSet String) := none
  /-- The cell of each static. -/
  statics : List (String × Nat) := []
  /-- Size and depth of named types. Sharing a field type many times must
  not expand an exponential tree just to decide whether it fits. -/
  shapes : Std.HashMap String (Nat × Nat) := {}
  nesting : Nat := 16384
  left : Budget
  /-- The functions the compiler supplies: what a call of a function with
  no body gives, by its name and the values of its arguments, if the
  compiler supplies it. -/
  host : Nat → String → List Val → Option (Except String Val) := fun _ _ _ => none
  /-- Invocation-local supply of identities for host results. -/
  serial : Nat := 0
  /-- The caller can retain selected host results even if the program
  discards them. The guest cannot read the log. -/
  observe : String → Bool := fun _ => false
  observed : Array Val := #[]
  /-- The least that was ever left of the bytes and of the depth. -/
  low : Budget := left

abbrev M := StateT Mem (Except Stop)

def stuck {α : Type} (why : String) : M α := throw (.stuck why)

def refused {α : Type} (form : String) : M α :=
  stuck s!"{form}: a form of code shared between types, which this run refuses"

/-- Spend `n` steps. -/
def spend (n : Nat) : M Unit := do
  let h ← get
  if h.left.steps < n then throw (.over .steps)
  set { h with left := { h.left with steps := h.left.steps - n } }

def lay (P : IProgram) (t : IType) : M Layout :=
  match layout P t with
  | .ok l => pure l
  | .error e => stuck e

/-- Count the root even for an empty array, struct or variant. -/
partial def nodes : Val → Nat
  | .pack _ n _ => n
  | .struct vs | .enum _ vs | .array vs | .made _ vs => vs.foldl (fun n v => n + nodes v) 1
  | _ => 1

/-- A value of a type before anything is written to it. Nothing is made
for the parts of a struct or an array: a call costs its locals, not their
sizes. -/
def blank : IType → Val
  | .unit => .unit
  | _ => .empty

def alloc (v : Val) : M Nat := do
  let h ← get
  set { h with cells := h.cells.insert h.next v, next := h.next + 1 }
  pure h.next

def free (c : Nat) : M Unit :=
  modify fun h => { h with cells := h.cells.erase c }

/-- The part of a value at a path. -/
def part (v : Val) : List Step → M Val
  | [] => pure v
  | .field i _ :: rest =>
    match v with
    | .struct vs =>
      match vs[i]? with
      | some u => part u rest
      | none => stuck "no such field"
    -- A field of a struct nothing was written to.
    | .empty => pure .empty
    | _ => stuck "a field of a value that is not a struct"
  | .element i :: rest =>
    match v with
    | .array vs =>
      match vs[i]? with
      | some u => part u rest
      | none => stuck "an element past the end"
    | .empty => stuck "an element of an array that was not written"
    | _ => stuck "an element of a value that is not an array"
  | .payload w f :: rest =>
    match v with
    | .enum x vs =>
      if x != w then stuck "a payload of a variant the value does not hold" else
      match vs[f]? with
      | some u => part u rest
      | none => stuck "no such payload field"
    | _ => stuck "a payload of a value that is not an enum"

/-- A value with the part at a path replaced. -/
def withPart (v : Val) (new : Val) : List Step → M Val
  | [] => pure new
  | .field i n :: rest => do
    -- The first write to a field of a struct makes its fields.
    let vs ← match v with
      | .struct vs => pure vs
      | .empty => pure (Array.replicate n .empty)
      | _ => stuck "a field of a value that is not a struct"
    match vs[i]? with
    | some u => do return .struct (vs.set! i (← withPart u new rest))
    | none => stuck "no such field"
  | .element i :: rest =>
    match v with
    | .array vs =>
      match vs[i]? with
      | some u => do return .array (vs.set! i (← withPart u new rest))
      | none => stuck "an element past the end"
    | _ => stuck "an element of a value that is not an array"
  | .payload w f :: rest =>
    match v with
    | .enum x vs =>
      if x != w then stuck "a payload of a variant the value does not hold" else
      match vs[f]? with
      | some u => do return .enum x (vs.set! f (← withPart u new rest))
      | none => stuck "no such payload field"
    | _ => stuck "a payload of a value that is not an enum"

def cellOf (c : Nat) : M Val := do
  match (← get).cells[c]? with
  | some v => pure v
  | _ => stuck "a pointer to a local whose call has ended"

def read (r : Ref) : M Val := do part (← cellOf r.cell) r.path

def write (r : Ref) (v : Val) : M Unit := do
  -- Relinquish the old root before updating so an unshared array can
  -- be modified in place, even in a long loop.
  let old ← cellOf r.cell
  modify fun h => { h with cells := h.cells.erase r.cell }
  let new ← withPart old v r.path
  modify fun h => { h with cells := h.cells.insert r.cell new }

def asNat : Val → M Nat
  | .int v => if v < 0 then stuck "a negative count" else pure v.toNat
  | _ => stuck "a count that is not an integer"

structure Frame where
  /-- Where each local is, by index: its own cell, or for a parameter
  passed by reference the caller's place. -/
  locals : Array Ref
  types : Array IType

/-- How a statement ended. -/
inductive Flow where
  | normal
  | ret (v : Val)
  | brk (l : Nat)
  | cont (l : Nat)
  deriving Inhabited

def index (fr : Frame) : Index → M Nat
  | .literal n => pure n
  | .local l => do asNat (← read fr.locals[l]!)
  | .deref l => do
    match ← read fr.locals[l]! with
    | .ref c p => asNat (← read { cell := c, path := p })
    | _ => stuck "an index through a value that is not a pointer"

/-- The array an array or slice place names, the first of its elements the
place reaches, how many it reaches, and their type. -/
def sequence (r : Ref) : IType → M (Ref × Nat × Nat × IType)
  | .array t n => pure (r, 0, n, t)
  | .slice t => do
    match ← read r with
    | .slice c p lo n => pure ({ cell := c, path := p }, lo, n, t)
    | _ => stuck "a slice that was not written"
  | _ => stuck "an element of a value that is neither an array nor a slice"

/-- Where a place is, and its type. -/
def placeOf (P : IProgram) (fr : Frame) (p : IPlace) : M (Ref × IType) := do
  let mut (r, t) ← match p.root with
    | .local x => pure (fr.locals[x]!, fr.types[x]!)
    | .static x => do
      match (← get).statics.lookup x, (P.statics.find? (·.1 == x)) with
      | some c, some (_, t, _) => pure (({ cell := c } : Ref), t)
      | _, _ => stuck s!"{x} is not a static"
  for proj in p.path do
    if r.path.length ≥ 256 then throw (.over .depth)
    match proj, t with
    | .deref, .ptr u => do
      match ← read r with
      | .ref c path => r := { cell := c, path }; t := u
      | _ => stuck "the pointee of a value that is not a pointer"
    | .field i, .struct n => do
      let some fs := P.structs.lookup n | stuck s!"no struct {n}"
      let some (_, u) := fs[i]? | stuck "no such field"
      r := { r with path := r.path ++ [.field i fs.length] }; t := u
    | .element ix, _ => do
      let (base, lo, n, u) ← sequence r t
      let i ← index fr ix
      if i ≥ n then stuck "an element past the end"
      r := { base with path := base.path ++ [.element (lo + i)] }; t := u
    | .payload v f, .enum n => do
      let some vs := P.enums.lookup n | stuck s!"no enum {n}"
      let some (_, ts) := vs[v]? | stuck "no such variant"
      let some u := ts[f]? | stuck "no such payload field"
      r := { r with path := r.path ++ [.payload v f] }; t := u
    | _, _ => stuck "a projection the place's type does not have"
  pure (r, t)

/-- Space for a tree, including each container and the largest variant. -/
partial def shape (P : IProgram) (t : IType) (level : Nat := 0) : M (Nat × Nat) := do
  if level ≥ 256 then throw (.over .depth)
  let key ← match t with
    | .struct n => pure ("s" ++ n)
    | .enum n => pure ("e" ++ n)
    | .array u n =>
      let (size, depth) ← shape P u (level + 1)
      return (1 + n * size, 1 + depth)
    | _ => return (1, 1)
  if let some pair := (← get).shapes[key]? then
    if level + pair.2 > 256 then throw (.over .depth)
    return pair
  let variants : List (List IType) := match t with
    | .struct n => [((P.structs.lookup n).getD []).map Prod.snd]
    | .enum n => ((P.enums.lookup n).getD []).map Prod.snd
    | _ => []
  let mut depth := 1
  let mut size := 1
  for fields in variants do
    let mut count := 1
    for u in fields do
      let (c, d) ← shape P u (level + 1)
      depth := max depth (d + 1)
      count := count + c
    size := max size count
  modify fun h => { h with shapes := h.shapes.insert key (size, depth) }
  return (size, depth)

/-- The target's `usize`: `u32` on a 32-bit target. -/
def usize (P : IProgram) : IType := Erase.wordIType P.word

def constant (P : IProgram) : IOperand → M (Val × IType)
  | .read _ => stuck "not a constant"
  | .foreignFn _ => stuck "foreign function"
  | .address x => do
    -- Static cells are allocated in declaration order, including forward references.
    let some i := P.statics.findIdx? (·.1 == x) | stuck s!"{x} is not a static"
    pure (.ref i [], .ptr P.statics[i]!.2.1)
  | .function g => pure (.fn g, .ptr .unit)
  | .u32 n => pure (.int n, .u32)
  | .integer w s v => pure (.int v, .int w s)
  | .bool b => pure (.bool b, .bool)
  | .char c => pure (.char c, .char)
  | .unit => pure (.unit, .unit)
  | .sizeOf t => do pure (.int (← lay P t).size, usize P)
  | .offsetOf t i => do
    let some off := (← lay P t).fields[i]? | stuck "no such record field"
    pure (.int off, usize P)
  | .alignOf t => do pure (.int (← lay P t).align, usize P)
  | .enumOf t i => do
    let some n := ((← lay P t).enumWords P.bigEndian)[i]? | stuck "no such word of an enum"
    pure (.int n, .int 64 false)
  | .spareOf t i => do pure (.int ((← lay P t).spares[i]?.getD 0), .int 64 false)

/-- An operand's value, and its type. A read copies: it costs the weight
of what it copies. -/
def operand (P : IProgram) (fr : Frame) : IOperand → M (Val × IType)
  | .read p => do
    let (r, t) ← placeOf P fr p
    let v ← read r
    match v with
    | .struct _ | .array _ | .enum .. | .pack .. | .made .. | .binder .. => spend (nodes v)
    | _ => pure ()
    pure (v, t)
  | o => constant P o

def intType : IType → Option (Nat × Bool)
  | .u32 => some (32, false)
  | .int w s => some (w, s)
  | _ => none

def ofPrim : Prim.Result → M Val
  | .int v => pure (.int v)
  | .bool b => pure (.bool b)
  | .abort => throw .abort
  | .undefined why => stuck why

def lookupFn (P : IProgram) (g : String) : M IFunction :=
  match P.functions.find? (·.name == g) with
  | some f => pure f
  | none => stuck s!"no function {g}"

/-- An ordinary call evaluates operands in its caller. The compiler
enters a checked function with values it already owns. Passing those
values into the first frame performs no extra reads or calls. -/
inductive Given where
  | operands (args : List IArg) (caller : Frame)
  | values (args : List Val)

mutual

partial def callFn (P : IProgram) (g : String) (actuals : Given) : M Val := do
  spend 1
  if let some allowed := (← get).allowed then
    unless allowed.contains g do stuck "call outside the admitted code"
  let f ← lookupFn P g
  let count := match actuals with
    | .operands args _ => args.length
    | .values args => args.length
  if f.params.length != count then stuck "a call with the wrong number of arguments"
  if let .values _ := actuals then
    unless f.params.all (·.2 == .value) do stuck "expected value parameters at entry"
  let some body := f.body | do
    let vs ← match actuals with
      | .values vs => pure vs
      | .operands args caller => args.mapM fun
        | .moved p => return (← operand P caller (.read p)).1
        | .shared p => return (← operand P caller (.read p)).1
        | .value o => return (← operand P caller o).1
        | _ => stuck s!"a call of {g}, which has no body, with an argument by reference"
    let h ← get
    match h.host h.serial g vs with
    | some (.ok v) =>
      set { h with serial := h.serial + 1
                   observed := if h.observe g then h.observed.push v else h.observed }
      return v
    | some (.error why) => stuck why
    | none => stuck s!"a call of {g}, which has no body"
  let types := f.locals.toArray.map (·.2)
  let mut bytes := 0
  for t in types do bytes := bytes + 64 * (← shape P t).1
  let before ← get
  if before.left.depth == 0 then throw (.over .depth)
  if before.left.bytes < bytes then throw (.over .bytes)
  let left := { before.left with depth := before.left.depth - 1, bytes := before.left.bytes - bytes }
  set { before with
    left
    low := { before.low with depth := min before.low.depth left.depth, bytes := min before.low.bytes left.bytes } }
  let mut locals : Array Ref := #[]
  let mut owned : List Nat := []
  for t in types do
    let c ← alloc (blank t)
    locals := locals.push { cell := c }
    owned := c :: owned
  match actuals with
  | .values vs =>
    for ((x, _), v) in f.params.zip vs do
      write locals[x]! v
  | .operands args caller =>
    for ((x, _), a) in f.params.zip args do
      match a with
      | .moved p => write locals[x]! (← operand P caller (.read p)).1
      | .value o => write locals[x]! (← operand P caller o).1
      | .shared p | .mutable p => do
        locals := locals.set! x (← placeOf P caller p).1
  let flow ← exec P { locals, types } body
  for c in owned do free c
  modify fun h => { h with left :=
    { h.left with depth := h.left.depth + 1, bytes := h.left.bytes + bytes } }
  match flow with
  | .ret v => pure v
  | _ => stuck s!"{g} ended without returning"

partial def value (P : IProgram) (fr : Frame) (dest : IType) : IValue → M Val
  | .use o | .floatBits o => return (← operand P fr o).1
  | .charConversion o => do
    match dest, (← operand P fr o).1 with
    | .char, .int n => pure (.char n.toNat)
    | .u32, .char n => pure (.int n)
    | _, _ => stuck "a character conversion of another type"
  | .prim op mode a b => do
    -- An operation's width is its operands'; a flag's result is a `bool`.
    let (a, t) ← operand P fr a
    let width := if mode == .flag then t else dest
    let b := (← operand P fr b).1
    let compare (c : CmpOp) : M Val :=
      match a, b with
      | .int x, .int y | .char x, .char y => pure (.bool (Prim.cmp c x y))
      | .bool x, .bool y => pure (.bool (Prim.cmp c x.toNat y.toNat))
      | _, _ => stuck "a comparison of operands of another type"
    let arith (o : ArithOp) : M Val :=
      match intType width, a, b with
      | some (w, s), .int x, .int y => ofPrim (Prim.arith o mode w s x y)
      | _, .bool x, .bool y =>
        match o with
        | .and => pure (.bool (x && y))
        | .or => pure (.bool (x || y))
        | .xor => pure (.bool (x != y))
        | _ => stuck "arithmetic on booleans"
      | _, _, _ => stuck "arithmetic on operands of another type"
    match op with
    | .add => arith .add | .sub => arith .sub | .mul => arith .mul
    | .div => arith .div | .mod => arith .rem
    | .shl => arith .shl | .shr => arith .shr
    | .and => arith .and | .or => arith .or | .xor => arith .xor
    | .eq => compare .eq | .ne => compare .ne | .lt => compare .lt
    | .le => compare .le | .gt => compare .gt | .ge => compare .ge
  | .count op o => do
    let (v, t) ← operand P fr o
    match intType t, v with
    | some (w, _), .int x =>
      let u := Prim.bits w x
      let n := match op with
        | .ones => Prim.popcount w u
        | .leadingZeros => Prim.leadingZeros w u
        | .trailingZeros => Prim.trailingZeros w u
      pure (.int n)
    | _, _ => stuck "a bit count of an operand of another type"
  | .not o => do
    match intType dest, (← operand P fr o).1 with
    | some (w, s), .int x => pure (.int (Prim.not w s x))
    | _, .bool x => pure (.bool !x)
    | _, _ => stuck "a complement of an operand of another type"
  | .neg mode o => do
    let (v, t) ← operand P fr o
    let width := if mode == .flag then t else dest
    match intType width, v with
    | some (w, s), .int x => ofPrim (Prim.neg mode w s x)
    | _, _ => stuck "a negation of an operand of another type"
  | .convert mode o t => do
    match intType t, (← operand P fr o).1 with
    | some (w, s), .int x => ofPrim (Prim.convert mode w s x)
    | _, _ => stuck "a conversion of an operand of another type"
  | .call g as => callFn P g (.operands as fr)
  | .callPtr o as => do
    match (← operand P fr o).1 with
    | .fn g => callFn P g (.operands as fr)
    | _ => stuck "a call through a value that is not a function address"
  | .struct _ os => do
    return .struct (← os.toArray.mapM fun o => return (← operand P fr o).1)
  | .enum _ v os => do
    return .enum v (← os.toArray.mapM fun o => return (← operand P fr o).1)
  | .address p => do
    let (r, _) ← placeOf P fr p
    pure (.ref r.cell r.path)
  | .array os => do
    return .array (← os.toArray.mapM fun o => return (← operand P fr o).1)
  | .arrayRepeat o => do
    let .array _ n := dest | stuck "a repeated array assigned to a non-array"
    let v := (← operand P fr o).1
    spend (n * nodes v)
    pure (.array (Array.replicate n v))
  | .range p lo hi => do
    let (r, t) ← placeOf P fr p
    let (base, first, n, _) ← sequence r t
    let lo ← index fr lo
    let hi ← index fr hi
    if lo > hi || hi > n then stuck "a range outside its sequence"
    pure (.slice base.cell base.path (first + lo) (hi - lo))
  | .sliceData p => do
    let (r, t) ← placeOf P fr p
    let (base, first, _, elem) ← sequence r t
    if dest != .ptr elem then stuck "pointerCast"
    if base.path.length >= 256 then throw (.over .depth)
    pure (.ref base.cell (base.path ++ [.element first]))
  | .pointerAddress _ => stuck "pointerAddress"
  | .pointerTag .. => stuck "pointerTag"
  | .pointerClear .. => stuck "pointerClear"
  | .len p _ => do
    let (r, t) ← placeOf P fr p
    let (_, _, n, _) ← sequence r t
    pure (.int n)
  | .slot _ _ => refused "slot"
  | .slotMark => refused "slotMark"
  | .offset _ _ => refused "offset"
  | .pointerCast (.read p) t => do
    let .ptr _ := t | stuck "pointerCast"
    let (r, fromTy) ← placeOf P fr p
    if fromTy != t then stuck "pointerCast"
    let v ← read r
    pure v
  | .pointerCast _ _ => stuck "pointerCast"
  | .emptyPtr => stuck "emptyPtr"
  | .tryAlloc _ _ => stuck "tryAlloc"
  | .isNull _ => stuck "isNull"
  | .nullPtr => stuck "nullPtr"

partial def exec (P : IProgram) (fr : Frame) (s : IStmt) : M Flow := do
  if (← get).nesting == 0 then throw (.over .depth)
  modify fun h => { h with nesting := h.nesting - 1 }
  let flow ← execStmt P fr s
  modify fun h => { h with nesting := h.nesting + 1 }
  return flow

partial def execStmt (P : IProgram) (fr : Frame) : IStmt → M Flow
  | .block ss => do
    for s in ss do
      match ← exec P fr s with
      | .normal => pure ()
      | flow => return flow
    pure .normal
  | .assign p v => do
    let (r, t) ← placeOf P fr p
    write r (← value P fr t v)
    pure .normal
  | .ite o a b => do
    match (← operand P fr o).1 with
    | .bool true => exec P fr a
    | .bool false => exec P fr b
    | _ => stuck "a branch on a value that is not a boolean"
  | .case o arms => do
    match (← operand P fr o).1 with
    | .enum v fields =>
      let some (_, binds, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
      for (x, u) in binds.zip fields.toList do
        write fr.locals[x]! u
      exec P fr body
    | _ => stuck "a case on a value with no tag"
  | .casePlace p arms => do
    -- Only the tag is read: nothing is copied.
    match ← read (← placeOf P fr p).1 with
    | .enum v _ =>
      let some (_, body) := arms.find? (·.1 == v) | stuck "no arm for the variant"
      exec P fr body
    | _ => stuck "a case on a value with no tag"
  | .loop l body => loop P fr l body
  | .brk l => pure (.brk l)
  | .cont l => pure (.cont l)
  | .ret o => do pure (.ret (← operand P fr o).1)
  | .abort => throw .abort
  | .startE _ | .endE _ => pure .normal
  | .atomic .. | .compareExchange .. | .fence .. => stuck "atomic"
  | .unreachable => stuck "unreachable"
  | .moveBytes _ _ _ => stuck "moveBytes"
  | .setBytes _ _ _ => stuck "setBytes"
  | .free _ => stuck "free"
  | .copyBytes _ _ _ => stuck "copyBytes"
  | .slotRelease _ => refused "slotRelease"

partial def loop (P : IProgram) (fr : Frame) (l : Nat) (body : IStmt) : M Flow := do
  spend 1
  match ← exec P fr body with
  | .normal => loop P fr l body
  | .cont k => if k == l then loop P fr l body else pure (.cont k)
  | .brk k => pure (if k == l then .normal else .brk k)
  | flow => pure flow

end

/-- Static values preserve the nested shape of the initializer. -/
partial def initial (P : IProgram) (t : IType) : IInit → M Val
  | .value (.read _) => stuck "a static initialized by a read"
  | .value o => return (← constant P o).1
  | .parts xs => do
    match t with
    | .struct n => do
      let some fs := P.structs.lookup n | stuck s!"no struct {n}"
      if fs.length != xs.length then stuck "a static with other than its struct's fields"
      return .struct (← (xs.zip fs).mapM fun (x, f) => initial P f.2 x).toArray
    | .array e n => do
      if n != xs.length then stuck "a static with other than its array's elements"
      return .array (← xs.mapM (initial P e)).toArray
    | .slice _ => do
      -- A handle to a slice is an address and a length.
      let [.value at_, .value n] := xs | stuck "a static slice other than an address and a length"
      let (.ref c p, .int len) := ((← constant P at_).1, (← constant P n).1)
        | stuck "a static slice other than an address and a length"
      return .slice c p 0 len.toNat
    | _ => stuck "a static with parts its type does not have"
  | .variant v xs => do
    let .enum n := t | stuck "a static with a variant its type does not have"
    let some vs := P.enums.lookup n | stuck s!"no enum {n}"
    let some (_, ts) := vs[v]? | stuck "no such static variant"
    if ts.length != xs.length then stuck "a static with other than its variant's payload"
    return .enum v (← (xs.zip ts).mapM fun (x, u) => initial P u x).toArray

/-- Direct calls and static dependencies of the entry. Keep function
addresses separate: they are data, even in a static initializer. -/
structure Reach where
  functions : Std.HashSet String := {}
  statics : Std.HashSet String := {}
  indirect : Bool := false
  deriving Inhabited

inductive Work where
  | call (name : String)
  | storage (name : String)
  | stmt (s : IStmt)
  | init (v : IInit)
  | op (o : IOperand)
  | indirect

def placeWork (p : IPlace) : List Work :=
  match p.root with
  | .local _ => []
  | .static n => [.storage n]

def argWork : IArg → List Work
  | .value o => [.op o]
  | .moved p | .shared p | .mutable p => placeWork p

def valueWork : IValue → List Work
  | .call n args => .call n :: args.flatMap argWork
  | .callPtr o args => .indirect :: .op o :: args.flatMap argWork
  | .address p | .sliceData p | .range p .. | .len p _ => placeWork p
  | .struct _ os | .enum _ _ os | .array os => os.map Work.op
  | .pointerTag a b | .pointerClear a b
  | .prim _ _ a b | .offset a b | .slot a b | .tryAlloc a b => [.op a, .op b]
  | .use o | .count _ o | .not o | .neg _ o | .floatBits o | .charConversion o
  | .pointerAddress o | .convert _ o _ | .arrayRepeat o | .isNull o | .pointerCast o _ => [.op o]
  | .slotMark | .emptyPtr | .nullPtr => []

def stmtWork : IStmt → List Work
  | .block ss => ss.map Work.stmt
  | .assign p v => placeWork p ++ valueWork v
  | .ite o a b => [.op o, .stmt a, .stmt b]
  | .case o arms => .op o :: arms.map fun a => .stmt a.2.2
  | .casePlace p arms => placeWork p ++ arms.map fun a => .stmt a.2
  | .loop _ b => [.stmt b]
  | .ret o | .slotRelease o | .free o => [.op o]
  | .copyBytes a b c | .moveBytes a b c | .setBytes a b c => [.op a, .op b, .op c]
  | .atomic _ _ old p v => placeWork p ++ old.toList.flatMap placeWork ++ v.toList.map Work.op
  | .compareExchange _ _ a b c x y => [a,b,c].flatMap placeWork ++ [.op x, .op y]
  | .brk _ | .cont _ | .startE _ | .endE _ | .unreachable | .abort | .fence _ => []

partial def reachable (P : IProgram) (follow : Bool) (r : Reach) : List Work → Reach
  | [] => r
  | w :: rest =>
    let more := match w with
      | .call n =>
        if r.functions.contains n then [] else
          ((P.functions.find? (·.name == n)).bind (·.body)).toList.map Work.stmt
      | .storage n =>
        if r.statics.contains n then [] else
          (P.statics.find? (·.1 == n)).toList.map fun s => Work.init s.2.2
      | .stmt s => stmtWork s
      | .init (.value o) => [.op o]
      | .init (.parts xs) | .init (.variant _ xs) => xs.map Work.init
      | .op (.read p) => placeWork p
      | .op (.address n) => [.storage n]
      | .op (.function n) => if follow then [.call n] else []
      | .op (.foreignFn _) | .op (.u32 _) | .op (.integer ..) | .op (.bool _) | .op (.char _)
      | .op .unit | .op (.sizeOf _) | .op (.alignOf _) | .op (.offsetOf ..)
      | .op (.spareOf ..) | .op (.enumOf ..) | .indirect => []
    let next := match w with
      | .call n => { r with functions := r.functions.insert n }
      | .storage n => { r with statics := r.statics.insert n }
      | .indirect => { r with indirect := true }
      | _ => r
    reachable P follow next (more ++ rest)

def allocStatics (P : IProgram) (reach : Reach) : M Unit := do
  -- Keep the original identities even when earlier statics are skipped.
  let mut count := 0
  for (name, t, _) in P.statics do
    if reach.statics.contains name then count := count + (← shape P t).1
  let bytes := 64 * count
  if (← get).left.bytes < bytes then throw (.over .bytes)
  spend count
  modify fun h => { h with
    next := P.statics.length
    left := { h.left with bytes := h.left.bytes - bytes }
    low := { h.low with bytes := h.left.bytes - bytes } }
  for (name, t, init) in P.statics, c in [:P.statics.length] do
    if reach.statics.contains name then
      let v ← initial P t init
      modify fun h => { h with
        cells := h.cells.insert c v
        statics := (name, c) :: h.statics }


inductive Outcome where
  | returned (v : Val)
  | aborted
  | stuck (why : String)
  | over (b : Bound)
  deriving Inhabited

/-- What a run that returned used: its steps, and the most bytes and the
most nested calls it had in progress at once. -/
structure Used where
  steps : Nat := 0
  bytes : Nat := 0
  depth : Nat := 0

/-- Run an entry in a fresh store, charging exactly the calls made by
the erased program, including entry. -/
def runObserved (observe : String → Bool) (P : IProgram) (entry : String) (args : List Val) (budget : Budget := {})
    (host : Nat → String → List Val → Option (Except String Val) := fun _ _ _ => none)
    (prepared : Bool := false) : (Outcome × Used) × Array Val :=
  let direct := reachable P false {} [.call entry]
  let reach := if !prepared && direct.indirect then reachable P true {} [.call entry] else direct
  let go : M Val := do
    allocStatics P reach
    callFn P entry (.values args)
  match go.run { left := budget, host, observe, allowed := if prepared then some direct.functions else none } with
  | .ok (v, h) => ((.returned v, {
      steps := budget.steps - h.left.steps
      bytes := budget.bytes - h.low.bytes
      depth := budget.depth - h.low.depth }), h.observed)
  | .error .abort => ((.aborted, {}), #[])
  | .error (.stuck why) => ((.stuck why, {}), #[])
  | .error (.over b) => ((.over b, {}), #[])

def runEntry (P : IProgram) (entry : String) (args : List Val) (budget : Budget := {})
    (host : String → List Val → Option (Except String Val) := fun _ _ => none)
    (prepared : Bool := false) : Outcome × Used :=
  (runObserved (fun _ => false) P entry args budget (fun _ => host) prepared).1

def runCounted (P : IProgram) (budget : Budget := {})
    (host : String → List Val → Option (Except String Val) := fun _ _ => none) : Outcome × Used :=
  runEntry P "main" [] budget host

def run (P : IProgram) (budget : Budget := {}) : Outcome := (runCounted P budget).1

/-- Bounds small enough that the programs of a test corpus meet them: one
tight bound each, the others as `Budget` gives them. -/
def tight : List Budget := [{ steps := 12 }, { bytes := 24 }, { depth := 2 }]

/-- The scalars of a result, in order. -/
partial def leaves : Val → List Val
  | .struct vs => vs.toList.flatMap leaves
  | .unit => []
  | v => [v]

/-- How a run ends, as the compiled program's test harness prints it. -/
def render : Outcome → String
  | .returned v =>
    match leaves v with
    | [.int n] => s!"returns {n}"
    | [.bool b] => s!"returns {b}"
    | [] => "returns ()"
    | _ => "stuck: a result the harness cannot observe"
  | .aborted => "aborts"
  | .stuck why => s!"stuck: {why}"
  | .over .steps => "over the bound on steps"
  | .over .bytes => "over the bound on bytes"
  | .over .depth => "over the bound on nested calls"

/-- A lossless comparison alongside the scalar backend harness. Use the
128-bit representation of integers and symbolic addresses. -/
def pathText (path : List Step) : String := String.join (path.map fun
  | .field i n => s!".{i}/{n}"
  | .element i => s!"[{i}]"
  | .payload v i => s!"@{v}.{i}")

partial def whole : Val → String
  | .label text => s!"label{text.length}:{text}"
  | .binder id text => s!"binder{id}:{text.length}:{text}"
  | .made index vs => s!"made{index}" ++ whole (.struct vs)
  | .pack first len rev => s!"pack{first}:{len}:{rev}"
  | .empty => "_"
  | .unit => "unit"
  | .int n => toString (n % (2 ^ 128))
  | .bool b => toString b
  | .char c => s!"c{c}"
  | .fn g => s!"fn{g.length}:{g}"
  | .ref c p => s!"&{c}{pathText p}"
  | .slice c p lo n => s!"&{c}{pathText p}:{lo}+{n}"
  | .struct vs => "(" ++ String.intercalate "," (vs.toList.map whole) ++ ")"
  | .enum v vs => s!"#{v}" ++ whole (.struct vs)
  | .array vs => "[" ++ String.intercalate "," (vs.toList.map whole) ++ "]"

def result : Outcome → Option String
  | .returned v => some (whole v)
  | _ => none

/-! ## Forms no program of the corpus reaches -/

/-- A slice of a slice starts where the outer slice starts, not at the
array's first element. -/
private def sliceOfSlice : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("a", .array .u32 5), ("outer", .slice .u32), ("inner", .slice .u32)],
    body := some (.block [
      .assign ⟨.local 0, []⟩ (.array [.u32 1, .u32 2, .u32 42, .u32 3, .u32 5]),
      .assign ⟨.local 1, []⟩ (.range ⟨.local 0, []⟩ (.literal 1) (.literal 5)),
      .assign ⟨.local 2, []⟩ (.range ⟨.local 1, []⟩ (.literal 1) (.literal 3)),
      .ret (.read ⟨.local 2, [.element (.literal 0)]⟩)]) }] }

#guard render (run sliceOfSlice) == "returns 42"

private def sliceStart : IProgram := {
  sliceOfSlice with functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("a", .array .u32 2), ("s", .slice .u32), ("p", .ptr .u32)],
    body := some (.block [
      .assign ⟨.local 0, []⟩ (.array [.u32 1, .u32 42]),
      .assign ⟨.local 1, []⟩ (.range ⟨.local 0, []⟩ (.literal 1) (.literal 2)),
      .assign ⟨.local 2, []⟩ (.sliceData ⟨.local 1, []⟩),
      .ret (.read ⟨.local 2, [.deref]⟩)]) }] }

#guard render (run sliceStart) == "returns 42"

/-- A function that calls itself without end meets the bound on nested
calls before any other. -/
private def endless : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("r", .u32)],
    body := some (.block [.assign ⟨.local 0, []⟩ (.call "main" []), .ret (.read ⟨.local 0, []⟩)]) }] }

#guard render (run endless) == "over the bound on nested calls"
#guard render (run endless { steps := 100 }) == "over the bound on steps"
#guard render (run endless { bytes := 400 }) == "over the bound on bytes"

/-- A function with no body is the compiler's: here one that makes a
struct of two numbers, which `main` copies twice (three nodes each) after
two calls. -/
private def supplied : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [
    { name := "make", cAbi := false, params := [(0, .value)], result := .unit,
      locals := [("x", .u32)], body := none },
    { name := "main", cAbi := false, params := [], result := .u32,
      locals := [("a", .unit), ("b", .unit)],
      body := some (.block [
        .assign ⟨.local 0, []⟩ (.call "make" [.value (.u32 7)]),
        .assign ⟨.local 1, []⟩ (.use (.read ⟨.local 0, []⟩)),
        .assign ⟨.local 0, []⟩ (.use (.read ⟨.local 1, []⟩)),
        .ret (.u32 0)]) }] }

private def make : String → List Val → Option (Except String Val)
  | "make", vs => some (.ok (.struct (#[.int 3] ++ vs.toArray)))
  | _, _ => none

#guard render (run supplied) == "stuck: a call of make, which has no body"
#guard (runCounted supplied {} make).2.steps == 8

/-- A loop that never ends meets the bound on steps. -/
private def spin : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [],
    body := some (.block [.loop 0 (.block []), .ret (.u32 0)]) }] }

#guard render (run spin) == "over the bound on steps"

/-- Even unit elements occupy tree nodes. -/
private def units : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("a", .array .unit 1073741824)],
    body := some (.block [.assign ⟨.local 0, []⟩ (.arrayRepeat .unit), .ret (.u32 0)]) }] }

#guard render (run units) == "over the bound on bytes"

/-- A size is the target's `usize`: a pointer takes 8 bytes on a 64-bit
target and 4 on a 32-bit one. -/
private def pointerSize : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [],
    body := some (.block [.ret (.sizeOf (.ptr .u32))]) }] }

#guard render (run pointerSize) == "returns 8"
#guard render (run { pointerSize with word := 32 }) == "returns 4"

/-- The bound on bytes is the same on every target: a local of three
pointers holds four nodes, 256 bytes on any target. -/
private def threePointers : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("a", .array (.ptr .u32) 3)],
    body := some (.block [.ret (.u32 0)]) }] }

#guard render (run threePointers { bytes := 256 }) == "returns 0"
#guard render (run threePointers { bytes := 255 }) == "over the bound on bytes"
#guard render (run { threePointers with word := 32 } { bytes := 255 }) == "over the bound on bytes"

/-- Two calls and three copied array nodes. -/
private def copyAndCall : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [
    { name := "main", cAbi := false, params := [], result := .u32,
      locals := [("answer", .u32)],
      body := some (.block [
        .assign ⟨.local 0, []⟩ (.call "helper" []),
        .ret (.read ⟨.local 0, []⟩)]) },
    { name := "helper", cAbi := false, params := [], result := .u32,
      locals := [("a", .array .u32 2)],
      body := some (.block [
        .assign ⟨.local 0, []⟩ (.array [.u32 7, .u32 9]),
        .assign ⟨.local 0, []⟩ (.use (.read ⟨.local 0, []⟩)),
        .ret (.read ⟨.local 0, [.element (.literal 1)]⟩)]) }] }

private def exact : Budget := { steps := 5, bytes := 256, depth := 2 }
#guard render (run copyAndCall exact) == "returns 9"
#guard render (run copyAndCall { exact with steps := 4 }) == "over the bound on steps"
#guard render (run copyAndCall { exact with bytes := 255 }) == "over the bound on bytes"
#guard render (run copyAndCall { exact with depth := 1 }) == "over the bound on nested calls"
#guard render (run copyAndCall { steps := 6, bytes := 257, depth := 3 }) == "returns 9"

private def nestedStatic : IProgram := {
  statics := [("a", .enum "E", .variant 0 [.parts [.value (.u32 23), .value (.u32 42)]])],
  structs := [], enums := [("E", [("Pair", [.array .u32 2])])],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32, locals := [],
    body := some (.ret (.read ⟨.static "a", [.payload 0 0, .element (.literal 1)]⟩)) }] }

#guard render (run nestedStatic) == "returns 42"

private def stopAt (body : IStmt) : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32, locals := [("p", .u32)],
    body := some body }] }

#guard render (run { stopAt (.ret (.offsetOf (.struct "S") 1)) with
  structs := [("S", [("b", .bool), ("x", .u32)])] }) == "returns 4"

#guard render (run (stopAt .abort)) == "aborts"
#guard render (run (stopAt .abort) { steps := 0 }) == "over the bound on steps"
#guard render (run (stopAt (.free (.u32 0)))) == "stuck: free"
#guard render (run (stopAt (.assign ⟨.local 0, []⟩ (.tryAlloc (.u32 1) (.u32 1))))) ==
  "stuck: tryAlloc"
#guard render (run { nestedStatic with statics := [("a", .enum "E", .variant 1 [])] }) ==
  "stuck: no such static variant"

private def cast (t : IType) : IProgram := {
  statics := [], structs := [], enums := [],
  functions := [{
    name := "main", cAbi := false, params := [], result := .u32,
    locals := [("x", .u32), ("p", .ptr .u32), ("q", t)],
    body := some (.block [
      .assign ⟨.local 0, []⟩ (.use (.u32 42)),
      .assign ⟨.local 1, []⟩ (.address ⟨.local 0, []⟩),
      .assign ⟨.local 2, []⟩ (.pointerCast (.read ⟨.local 1, []⟩) t),
      .ret (.read ⟨.local 2, [.deref]⟩)]) }] }

#guard render (run (cast (.ptr .u32))) == "returns 42"
#guard render (run (cast (.ptr .bool))) == "stuck: pointerCast"


/-- A result outside the scalar ABI of the backend harness. Compare this
entry with the prepared evaluator in xtask alongside the corpus. -/
def aggregate : IProgram := {
  statics := [("a", .array .u32 2, .parts [.value (.u32 23), .value (.u32 42)])]
  structs := [("S", [("v", .enum "E"), ("p", .ptr .u32), ("s", .slice .u32),
    ("u", .unit), ("empty", .u32), ("c", .char)])]
  enums := [("E", [("A", [.array .u32 2])])]
  functions := [{
    name := "main", cAbi := false, params := [], result := .struct "S",
    locals := [("v", .enum "E"), ("p", .ptr .u32), ("s", .slice .u32), ("empty", .u32), ("out", .struct "S")],
    body := some (.block [
      .assign ⟨.local 0, []⟩ (.enum "E" 0 [.read ⟨.static "a", []⟩]),
      .assign ⟨.local 1, []⟩ (.address ⟨.static "a", [.element (.literal 1)]⟩),
      .assign ⟨.local 2, []⟩ (.range ⟨.static "a", []⟩ (.literal 1) (.literal 2)),
      .assign ⟨.local 4, []⟩ (.struct "S" [.read ⟨.local 0, []⟩, .read ⟨.local 1, []⟩,
        .read ⟨.local 2, []⟩, .unit, .read ⟨.local 3, []⟩, .char 97]),
      .ret (.read ⟨.local 4, []⟩)]) }] }

#guard result (run aggregate) == some "(#0([23,42]),&0[1],&0:1+1,unit,_,c97)"
#guard nodes (.array (Array.replicate 5 (.enum 0 #[]))) == 6
#guard nodes (.array (Array.replicate 4 (.array (Array.replicate 3 (.struct #[]))))) == 17
#guard render (run aggregate { bytes := 128 }) == "over the bound on bytes"

private def callback : IProgram := {
  statics := [("cb", .ptr .unit, .value (.function "table")),
    ("other", .array .unit 5000000, .parts [])]
  structs := [], enums := []
  functions := [
    { name := "table", cAbi := false, params := [], result := .u32, locals := [],
      body := some (.ret (.u32 7)) },
    { name := "main", cAbi := false, params := [], result := .u32, locals := [("r", .u32)],
      body := some (.block [.assign ⟨.local 0, []⟩ (.callPtr (.read ⟨.static "cb", []⟩) []),
        .ret (.read ⟨.local 0, []⟩)]) }] }

#guard render (run callback) == "returns 7"
#guard render (runEntry callback "main" [] (prepared := true)).1 == "stuck: call outside the admitted code"
#guard (runCounted callback).2.bytes == 128

end Proverb.CoreSpec.TreeRun

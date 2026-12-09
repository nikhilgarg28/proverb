import Proverb.CoreSpec.Run
import Lean.Data.Json

/-!
# Chapter 13 core, erased

The model of the compiler's erasure (`compiler/crates/erase/src/chapter13`):
a checked chapter 13 program to the runtime IR the backends read
(`core.dyn.erasure`). `cargo xtask lean-compare erase` compares the two on
every accepted program of `litmus-chapter13/`, in the canonical form below.

## The canonical form

The IR here is the compiler's (`erase/src/ir.rs`) written as trees: a type
names a struct or an enum by its name, an operand names a function by its
name, a statement holds its parts, and a place is a local and a path of
steps (deref, field, element, payload). The compiler's form, with its
arenas and indices, is put in this form before the comparison, so the two
agree when they mean the same program, not only when they number it
alike. Locals are compared by their index and name, functions sorted by
name.

## The translation

Each form maps as `erase/src/chapter13/mod.rs` lists. Generic functions are
specialized: the roots are the runtime functions with no type parameters,
and an instance is lowered for each function at the type arguments a call,
a function address or a trait member call asks for. A borrowed tuple is a
pointer per runtime component (RFC 0024), and a call of an erased function
(RFC 0023) gives its result type's one value. Nothing is proved about this
translation: `diff-run --core` compares the compiled program with
`CoreSpec.Run`.
-/
namespace Proverb.CoreSpec.Erase
open Lean (Json ToJson toJson)
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Run

/-- The mode of a runtime parameter. -/
inductive IMode where
  | value
  | shared
  | mutable
  deriving BEq, Inhabited

def IMode.ofMode : Mode → IMode
  | .val => .value
  | .shr => .shared
  | .mut => .mutable

def IMode.name : IMode → String
  | .value => "value"
  | .shared => "shared"
  | .mutable => "mutable"

/-- A closed core type with what erasure ignores taken out: the key under
which types and instances are identified (`RTy` of the compiler). -/
inductive RTy where
  | int (bits : Nat) (signed : Bool)
  | bool
  | char
  | float (w : Nat)
  | ptr (t : RTy)
  | array (t : RTy) (n : Nat)
  | slice (t : RTy)
  | str
  | tuple (ts : List RTy)
  | named (name : String) (args : List RTy)
  | fnPtr (ps : List (IMode × RTy)) (r : RTy)
  | never
  | erased
  deriving BEq, Inhabited

def RTy.isRuntime : RTy → Bool
  | .erased => false
  | _ => true

partial def RTy.show : RTy → String
  | .int b s => (if s then "i" else "u") ++ toString b
  | .bool => "bool"
  | .char => "char"
  | .float w => s!"f{w}"
  | .ptr t => s!"Ptr<{t.show}>"
  | .array t n => s!"[{t.show}; {n}]"
  | .slice t => s!"[{t.show}]"
  | .str => "str"
  | .tuple ts =>
    "(" ++ ", ".intercalate (ts.map RTy.show) ++ (if ts.length == 1 then "," else "") ++ ")"
  | .named n [] => n
  | .named n as => n ++ "<" ++ ", ".intercalate (as.map RTy.show) ++ ">"
  | .fnPtr ps r =>
    let p := fun (m, t) => (match m with
      | .value => "" | .shared => "&" | .mutable => "&mut ") ++ RTy.show t
    "fn(" ++ ", ".intercalate (ps.map p) ++ ") -> " ++ r.show
  | .never => "!"
  | .erased => "_"

def unsupported (what : String) : String := s!"erasure does not handle {what} yet"

/-- The runtime type of a closed, normalized core type. -/
partial def rty (P : Kernel.Program) : Kernel.Ty → Except String RTy
  | .int w s => pure (.int w s)
  | .bool => pure .bool
  | .char => pure .char
  | .float w => pure (.float w)
  | .ptr t => return .ptr (← rty P t)
  | .array t (.lit n) => return .array (← rty P t) n
  | .array _ (.param _) => throw (unsupported "an array whose length is a parameter")
  | .slice t => return .slice (← rty P t)
  | .str => pure .str
  | .tuple ts => return .tuple (← ts.mapM (rty P))
  | .named n as _ =>
    if (P.structs.any (·.name == n)) || (P.enums.any (·.name == n)) then
      return .named n (← as.mapM (rty P))
    else throw (unsupported "a named type that is not a struct or an enum")
  | .fnPtr ms ps r => return .fnPtr ((ms.map IMode.ofMode).zip (← ps.mapM (rty P))) (← rty P r)
  | .externFn .. => throw (unsupported "a C function pointer")
  | .assoc .. => throw (unsupported "an associated type with no implementation")
  | .never => pure .never
  | .param _ => throw (unsupported "an unsubstituted type parameter")
  | .logical _ => pure .erased

/-- The core type of a runtime type: what is needed to lay it out. -/
partial def RTy.toTy : RTy → Kernel.Ty
  | .int b s => .int b s
  | .bool => .bool
  | .char => .char
  | .float w => .float w
  | .ptr t => .ptr t.toTy
  | .array t n => .array t.toTy (.lit n)
  | .slice t => .slice t.toTy
  | .str => .str
  | .tuple ts => .tuple (ts.map RTy.toTy)
  | .named n as => .named n (as.map RTy.toTy) []
  | .fnPtr ps r => .fnPtr (ps.map fun p => match p.1 with
      | .value => .val | .shared => .shr | .mutable => .mut) (ps.map (·.2.toTy)) r.toTy
  | .never => .never
  | .erased => .logical .none

/-! ## The IR, as trees -/

inductive IType where
  | u32
  | int (bits : Nat) (signed : Bool)
  | bool
  | char
  | float (w : Nat)
  | unit
  | ptr (t : IType)
  | struct (name : String)
  | enum (name : String)
  | array (t : IType) (n : Nat)
  | slice (t : IType)
  | fnPtr (ps : List (IMode × IType)) (r : IType)
  deriving BEq, Inhabited

inductive Index where
  | local (l : Nat)
  | deref (l : Nat)
  | literal (n : Nat)
  deriving BEq, Inhabited

inductive Proj where
  | deref
  | field (i : Nat)
  | element (i : Index)
  | payload (variant field : Nat)
  deriving BEq, Inhabited

/-- What a place starts from: a local, or a static by name. -/
inductive Root where
  | local (l : Nat)
  | static (name : String)
  deriving BEq, Inhabited

instance : Coe Nat Root := ⟨Root.local⟩

structure IPlace where
  root : Root
  path : List Proj := []
  deriving BEq, Inhabited

inductive IOperand where
  | read (p : IPlace)
  | function (name : String)
  | u32 (n : Nat)
  | integer (bits : Nat) (signed : Bool) (value : Int)
  | bool (b : Bool)
  | char (c : Nat)
  | unit
  /-- The size in bytes of a concrete type, a `u64`, by the backends'
  layout rule (`CoreSpec.Layout`). -/
  | sizeOf (t : IType)
  /-- The alignment in bytes of a concrete type, a `u64`. -/
  | alignOf (t : IType)
  deriving Inhabited

inductive IArg where
  | value (o : IOperand)
  | shared (p : IPlace)
  | mutable (p : IPlace)
  deriving Inhabited

/-- A machine operation on two operands of one type. -/
inductive IOp where
  | add | sub | mul | div | mod | shl | shr | and | or | xor
  | eq | ne | lt | le | gt | ge
  deriving BEq, Inhabited

def IOp.name : IOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .shl => "shl" | .shr => "shr" | .and => "and" | .or => "or" | .xor => "xor"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

/-- A primitive operation's mode is chapter 13's (`OpMode`); a comparison
and a bitwise operation are always `checked`. -/
def _root_.Proverb.CoreSpec.OpMode.name : OpMode → String
  | .checked => "checked" | .proved => "proved" | .wrapping => "wrapping"

inductive IValue where
  | use (o : IOperand)
  | prim (op : IOp) (mode : OpMode) (a b : IOperand)
  | not (o : IOperand)
  | neg (mode : OpMode) (o : IOperand)
  /-- A conversion to an integer type. -/
  | convert (mode : OpMode) (o : IOperand) (t : IType)
  | call (f : String) (args : List IArg)
  | callPtr (o : IOperand) (args : List IArg)
  | struct (name : String) (os : List IOperand)
  | enum (name : String) (v : Nat) (os : List IOperand)
  | address (p : IPlace)
  | array (os : List IOperand)
  | arrayRepeat (o : IOperand)
  | range (p : IPlace) (lo hi : Index)
  | len (p : IPlace) (bits : Nat)
  /-- A pointer plus a number of bytes (a `u64`), as a pointer of the
  destination's type. -/
  | offset (base bytes : IOperand)
  /-- A slot of the slot stack of a size and an alignment (both `u64`), as
  a pointer of the destination's type; aborts when the stack is full. -/
  | slot (size align : IOperand)
  /-- The slot stack's top, a `u64`. -/
  | slotMark
  deriving Inhabited

inductive IStmt where
  | block (ss : List IStmt)
  | assign (p : IPlace) (v : IValue)
  | ite (o : IOperand) (a b : IStmt)
  | case (o : IOperand) (arms : List (Nat × List Nat × IStmt))
  | casePlace (p : IPlace) (arms : List (Nat × IStmt))
  | loop (l : Nat) (body : IStmt)
  | brk (l : Nat)
  | cont (l : Nat)
  | ret (o : IOperand)
  | abort
  | endE (l : Nat)
  /-- Copy a number of bytes (a `u64`) from the second pointer to the
  first; the ranges do not overlap. -/
  | copyBytes (dst src n : IOperand)
  /-- Free every slot made since the mark was taken. -/
  | slotRelease (mark : IOperand)
  deriving Inhabited

structure IFunction where
  name : String
  cAbi : Bool
  params : List (Nat × IMode)
  result : IType
  locals : List (String × IType)
  body : Option IStmt

structure IProgram where
  /-- The runtime statics in declaration order: name, storage, initializer. -/
  statics : List (String × IType × List IOperand)
  structs : List (String × List (String × IType))
  enums : List (String × List (String × List IType))
  functions : List IFunction

/-! ## One function -/

/-- A place before it is written as the IR's. -/
structure Path where
  root : Root
  proj : List Proj := []
  deriving Inhabited

def Path.then (p : Path) (s : Proj) : Path := { p with proj := p.proj ++ [s] }

inductive Bind where
  | place (p : Path) (t : Kernel.Ty)
  | split (parts : List (Option Path)) (t : Kernel.Ty)
  | erased (t : Kernel.Ty)
  deriving Inhabited

inductive PlaceL where
  | whole (p : Path) (t : Kernel.Ty)
  | split (parts : List (Option Path)) (t : Kernel.Ty)
  | payload (p : Path) (v : Nat) (ts : List Kernel.Ty)
  | erased (t : Kernel.Ty)

/-- A runtime function at closed type arguments. -/
structure Instance where
  name : String
  types : List Kernel.Ty
  key : String

structure Fx where
  types : List (String × Kernel.Ty)
  locals : Array (String × RTy) := #[]
  callees : Array Instance := #[]
  names : List (String × Bind) := []
  labels : List (String × Nat) := []
  nextLabel : Nat := 0

abbrev FxM := StateT Fx (Except String)

def bindTypes' (params : List TyParam) (args : List Kernel.Ty) :
    Except String (List (String × Kernel.Ty)) :=
  if params.length != args.length then .error (unsupported "a type argument list of the wrong length")
  else pure ((params.map TyParam.name).zip args)

section
variable (P : Kernel.Program)

def closeTy (t : Kernel.Ty) : FxM Kernel.Ty := do
  return normTy P (t.subst (← get).types id id)

def rtyM (t : Kernel.Ty) : FxM RTy := liftM (rty P t)

def newLocal (name : String) (t : RTy) : FxM Nat := do
  let fx ← get
  set { fx with locals := fx.locals.push (name, t) }
  pure fx.locals.size

def temp (t : RTy) : FxM Nat := do
  newLocal s!"$t{(← get).locals.size}" t

def instanceName (g : String) (keys : List RTy) : String :=
  if keys.isEmpty then g else g ++ "<" ++ ", ".intercalate (keys.map RTy.show) ++ ">"

/-- The instance of a function at type arguments. A primitive operation has
none: its calls are machine operations (`intrinsic`). -/
def callee (g : String) (types : List Kernel.Ty) : FxM String := do
  if (P.fns.lookup g).any (·.intrinsic.isSome) then
    throw (unsupported "a primitive operation used as a function value")
  let keys ← types.mapM (rtyM P)
  let key := instanceName g keys
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    set { fx with callees := fx.callees.push { name := g, types, key } }
  pure key

/-- The fields of a struct type as closed core types, in declaration order
(the compiler's `Cx::struct_fields`): its type parameters replaced, its
indices left as written, since they do not change a runtime type. -/
def structFields (t : Kernel.Ty) : Except String (List (String × Kernel.Ty)) :=
  match t with
  | .named n args _ => match P.structs.find? (·.name == n) with
    | some d => do
      let s ← bindTypes' d.typeParams args
      pure (d.fields.map fun (f, ft) => (f, normTy P (ft.subst s id id)))
    | none => .error (unsupported "a field of a value that is not a struct")
  | _ => .error (unsupported "a field of a value that is not a struct")

/-- The variants of an enum type, each with its payload as closed types. -/
def enumVariants (t : Kernel.Ty) : Except String (List (String × List Kernel.Ty)) :=
  match t with
  | .named n args _ => match P.enums.find? (·.name == n) with
    | some d => do
      let s ← bindTypes' d.typeParams args
      pure (d.variants.map fun (v, ts) => (v, ts.map fun t => normTy P (t.subst s id id)))
    | none => .error (unsupported "a variant of a value that is not an enum")
  | _ => .error (unsupported "a variant of a value that is not an enum")

def runtimePosition (rts : List RTy) (i : Nat) : Nat :=
  (rts.take i).countP RTy.isRuntime

def tupleIndex (f : String) : Except String Nat :=
  match f.toNat? with
  | some i => pure i
  | none => throw (unsupported "a tuple component that is not a number")

end

/-- The statements a lowering step emits before the statement it lowers
(temporaries of places and values). -/
abbrev Emit := Array IStmt

abbrev LM := StateT Emit FxM

def liftE {α : Type} (e : Except String α) : LM α := liftM (liftM e : FxM α)
def throwE {α : Type} (msg : String) : LM α := liftE (.error msg)

section
variable (P : Kernel.Program)

def emit (s : IStmt) : LM Unit := modify (·.push s)

def Path.ir (p : Path) : IPlace := { root := p.root, path := p.proj }

/-- The storage of a static: for a `str`, its text's bytes as `[u8; n]`. -/
def staticStorage (P : Kernel.Program) (d : Kernel.StaticDecl) : Except String RTy :=
  match d.init with
  | Const.str text => pure (.array (.int 8 false) text.utf8ByteSize)
  | _ => rty P d.ty

def constant : Const → Except String IOperand
  | .int v 32 false => if v < 0 || v ≥ 2 ^ 32 then .error (unsupported "a u32 constant out of range")
      else pure (.u32 v.toNat)
  | .int v w s => if !s && v < 0 then .error (unsupported "a negative unsigned constant")
      else pure (.integer w s v)
  | .bool b => pure (.bool b)
  | .char c => pure (.char c)
  | .unit => pure .unit
  -- Checked Core holds text only as a static's initializer.
  | .str _ => .error (unsupported "a string constant as an operand")

mutual

partial def place : Place KTm KTy → LM PlaceL
  | .loc x => do
    match (← getThe Fx).names.lookup x with
    | some (.place p t) => pure (.whole p t)
    | some (.split ps t) => pure (.split ps t)
    | some (.erased t) => pure (.erased t)
    | none => throwE (unsupported "a name bound by no statement")
  | .stat x => do
    let some d := P.statics.find? (·.name == x)
      | throwE (unsupported "a static with no runtime value")
    if !(← liftE (staticStorage P d)).isRuntime then
      throwE (unsupported "a static with no runtime value")
    if d.mutable then throwE (unsupported "a mutable static")
    match d.init with
    | .str text =>
      -- A `str` place is its bytes as a slice; the static stores them as
      -- an array.
      let tmp ← liftM (temp RTy.str)
      emit (.assign ⟨tmp, []⟩ (.range ⟨.static x, []⟩ (.literal 0) (.literal text.utf8ByteSize)))
      pure (.whole ⟨tmp, []⟩ .str)
    | _ => pure (.whole ⟨.static x, []⟩ d.ty)
  | .field p f => do
    match ← place p with
    | .whole path t => field path t f
    | .split parts t => do
      let i ← liftE (tupleIndex f)
      let .tuple elems := t | throwE (unsupported "a split place that is not a tuple")
      let some ti := elems[i]? | throwE (unsupported "a tuple component out of range")
      match parts[i]? with
      | some (some path) => pure (.whole path ti)
      | _ => pure (.erased ti)
    | .payload path v tys => do
      let i ← liftE (tupleIndex f)
      let some ti := tys[i]? | throwE (unsupported "a payload field out of range")
      let rts ← tys.mapM fun t => liftE (rty P t)
      if rts[i]!.isRuntime then
        pure (.whole (path.then (.payload v (runtimePosition rts i))) ti)
      else pure (.erased ti)
    | .erased _ => pure (.erased (.logical .none))
  | .elem p index _ => do
    let .whole path t ← place p | throwE (unsupported "an element of a place that is not whole")
    let elem ← match t with
      | .array e _ | .slice e => pure e
      | .str => pure (.int 8 false)
      | _ => throwE (unsupported "an element of a value that is not an array")
    let ix ← indexOf index
    pure (.whole (path.then (.element ix)) elem)
  | .range p lo hi _ => do
    let .whole path t ← place p | throwE (unsupported "a range of a place that is not whole")
    let (slice, rt) ← match t with
      | .array e _ | .slice e => do pure (CTy.slice e, RTy.slice (← liftE (rty P e)))
      | .str => pure (CTy.str, RTy.str)
      | _ => throwE (unsupported "a range of a value that is not an array")
    let lo ← indexOf lo
    let hi ← indexOf hi
    let tmp ← liftM (temp rt)
    emit (.assign ⟨tmp, []⟩ (.range path.ir lo hi))
    pure (.whole ⟨tmp, []⟩ slice)
  | .payload p variant => do
    let .whole path t ← place p | throwE (unsupported "a payload of a place that is not whole")
    let vs ← liftE (enumVariants P t)
    let some v := vs.findIdx? (·.1 == variant)
      | throwE (unsupported "a variant its enum does not declare")
    pure (.payload path v vs[v]!.2)

partial def field (path : Path) (t : Kernel.Ty) (f : String) : LM PlaceL := do
  let (tys, i) ← match t with
    | .tuple elems => do pure (elems, ← liftE (tupleIndex f))
    | _ => do
      let fs ← liftE (structFields P t)
      let some i := fs.findIdx? (·.1 == f)
        | throwE (unsupported "a field its struct does not declare")
      pure (fs.map (·.2), i)
  let rts ← tys.mapM fun t => liftE (rty P t)
  let some ti := tys[i]? | throwE (unsupported "a tuple component out of range")
  if rts[i]!.isRuntime then
    pure (.whole (path.then (.field (runtimePosition rts i))) ti)
  else pure (.erased ti)

partial def indexOf : Operand KTm KTy → LM Index
  | .const (.int v _ _) =>
    if v < 0 then throwE (unsupported "a negative index") else pure (.literal v.toNat)
  | .copy p | .move p => do
    let .whole path t ← place p | throwE (unsupported "an index that is not a whole place")
    match path.root, path.proj with
    | .local l, [] => pure (.local l)
    | .local l, [.deref] => pure (.deref l)
    | _, _ => do
      let rt ← liftE (rty P t)
      let tmp ← liftM (temp rt)
      emit (.assign ⟨tmp, []⟩ (.use (.read path.ir)))
      pure (.local tmp)
  | _ => throwE (unsupported "an index that is not an integer")

partial def operand : Operand KTm KTy → LM (Option IOperand)
  | .copy p | .move p => do
    match ← place p with
    | .whole path t =>
      if (← liftE (rty P t)).isRuntime then pure (some (.read path.ir)) else pure none
    | .split parts t => do
      let rt ← liftE (rty P t)
      let ops := parts.filterMap id |>.map fun p => IOperand.read p.ir
      let tmp ← liftM (temp rt)
      emit (.assign ⟨tmp, []⟩ (.struct rt.show ops))
      pure (some (.read ⟨tmp, []⟩))
    | .payload .. => throwE (unsupported "a whole payload as a value")
    | .erased _ => pure none
  | .const c => do pure (some (← liftE (constant c)))
  | .fnAddr g types _ => do
    let types ← types.mapM fun t => liftM (closeTy P t)
    pure (some (.function (← liftM (callee P g types))))

partial def operands (os : List (Operand KTm KTy)) : LM (List IOperand) := do
  let mut out := []
  for o in os do
    if let some o ← operand o then out := out ++ [o]
  pure out

end

/-- A signature's parameters and result at closed type arguments. -/
def closeSig (sig : FnSig KTm KTy) (types : List (String × Kernel.Ty)) :
    List (String × Mode × Kernel.Ty) × Result KTm KTy :=
  let c := fun (t : Kernel.Ty) => normTy P (t.subst types id id)
  (sig.params.map fun (x, m, t) => (x, m, c t),
   match sig.ret with
   | .owned t => .owned (c t)
   | .places cs => .places (cs.map fun (m, t) => (m, c t)))

def bindTypes (params : List TyParam) (args : List Kernel.Ty) :
    Except String (List (String × Kernel.Ty)) :=
  if params.length != args.length then .error (unsupported "a type argument list of the wrong length")
  else pure ((params.map TyParam.name).zip args)

/-- The runtime result of a function: its value, or a pointer per yielded
place (a tuple of them for more than one). -/
def resultRty : Result KTm KTy → Except String RTy
  | .owned t => do
    match ← rty P t with
    | .erased => pure (.tuple [])
    | r => pure r
  | .places cs => do
    let mut ptrs := []
    for (_, t) in cs do
      let r ← rty P t
      if r.isRuntime then ptrs := ptrs ++ [RTy.ptr r]
    match ptrs with
    | [one] => pure one
    | _ => pure (.tuple ptrs)

/-- The function a call target names, its type arguments, and its
parameters, result and primitive operation at them; none for an erased
function. -/
def target (f : Target KTm KTy) :
    LM (Option (String × List Kernel.Ty × List (String × Mode × Kernel.Ty) × Result KTm KTy × Option Intrinsic)) := do
  let types ← f.types.mapM fun t => liftM (closeTy P t)
  let g ← match f.callee with
    | .fn g => pure g
    | .member I args m => do
      let args ← args.mapM fun t => liftM (closeTy P t)
      let recv :: rest := args | throwE (unsupported "a member call with no receiver")
      let some i := implOf P recv I rest | throwE (unsupported "a member call with no implementation")
      let some g := i.members.lookup m
        | throwE (unsupported "a member its implementation does not name")
      pure g
  let some sig := runtimeSig P g | pure none
  let s ← liftE (bindTypes sig.typeParams types)
  let (params, ret) := closeSig P sig s
  pure (some (g, types, params, ret, sig.intrinsic))

/-- The instance a call target names, its parameters and result; none for
an erased function. -/
def resolve (f : Target KTm KTy) :
    LM (Option (String × List (String × Mode × Kernel.Ty) × Result KTm KTy)) := do
  let some (g, types, params, ret, _) ← target P f | pure none
  pure (some (← liftM (callee P g types), params, ret))

def arg (mode : Mode) (t : Kernel.Ty) : Arg KTm KTy → LM (List IArg)
  | .val o => do
    if mode != .val then throwE (unsupported "an argument of another mode than its parameter")
    match ← operand P o with
    | some o => pure [.value o]
    | none => pure []
  | .shrs ps | .muts ps => do
    if mode == .val then throwE (unsupported "an argument of another mode than its parameter")
    let lend := fun p => if mode == .mut then IArg.mutable p else IArg.shared p
    let .tuple elems := t | throwE (unsupported "a tuple of places for a parameter not a tuple")
    let mut out := []
    for (p, et) in ps.zip elems do
      if !(← liftE (rty P et)).isRuntime then continue
      let .whole path _ ← place P p
        | throwE (unsupported "a part of a tuple of places that is not whole")
      out := out ++ [lend path.ir]
    pure out
  | .shr p | .mut p => do
    if mode == .val then throwE (unsupported "an argument of another mode than its parameter")
    let lend := fun p => if mode == .mut then IArg.mutable p else IArg.shared p
    match t, ← place P p with
    | _, .erased _ => pure []
    | .tuple elems, .whole path _ => do
      let rts ← elems.mapM fun t => liftE (rty P t)
      let mut out := []
      for (rt, i) in rts.zipIdx do
        if rt.isRuntime then out := out ++ [lend (path.then (.field (runtimePosition rts i))).ir]
      pure out
    | .tuple _, .split parts _ => pure ((parts.filterMap id).map fun p => lend p.ir)
    | _, .whole path pt => do
      if (← liftE (rty P pt)).isRuntime then pure [lend path.ir] else pure []
    | _, _ => throwE (unsupported "lending a split place or a payload")

def args (params : List (String × Mode × Kernel.Ty)) (as : List (Arg KTm KTy)) :
    LM (List IArg) := do
  if params.length != as.length then
    throwE (unsupported "a call with the wrong number of arguments")
  let mut out := []
  for ((_, m, t), a) in params.zip as do
    out := out ++ (← arg P m t a)
  pure out

/-- A primitive operation: its runtime arguments are its operands, and its
proofs, if any, are erased already (`core.check.prim`). -/
def intrinsic (i : Intrinsic) (ret : Result KTm KTy) (as : List IArg) : LM IValue := do
  let os ← as.mapM fun
    | .value o => pure o
    | _ => throwE (unsupported "a primitive operation on a borrowed place")
  match i, os with
  | .arith op mode, [a, b] =>
    let op ← match op with
      | .add => pure IOp.add | .sub => pure .sub | .mul => pure .mul
      | .div => pure .div | .rem => pure .mod
      | .and => pure .and | .or => pure .or | .xor => pure .xor
      | .shl => pure .shl | .shr => pure .shr
    pure (.prim op mode a b)
  | .cmp op, [a, b] =>
    let op := match op with
      | .eq => IOp.eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge
    pure (.prim op .checked a b)
  | .not, [a] => pure (.not a)
  | .neg mode, [a] => pure (.neg mode a)
  -- `drop<T>` (`core.ctx.drop`) at the type erasure instantiates: the
  -- drop glue of that type. The core has no type that implements `Drop`
  -- yet, so the glue of every type is empty and the drop is no operation.
  | .drop, [_] => pure (.use .unit)
  | .convert mode, [a] =>
    match ret with
    | .owned (.int 32 false) => pure (.convert mode a .u32)
    | .owned (.int w s) => pure (.convert mode a (.int w s))
    | _ => throwE (unsupported "a conversion to a type not an integer")
  | _, _ => throwE (unsupported "a primitive operation with the wrong operands")

def call (f : Target KTm KTy) (as : List (Arg KTm KTy)) : LM (Option IValue) := do
  let some (g, types, params, ret, i) ← target P f | pure none
  let as ← args P params as
  if let some i := i then return some (← intrinsic i ret as)
  pure (some (.call (← liftM (callee P g types)) as))

/-- The one value of a type whose values exist only in checking. -/
def zero (t : Kernel.Ty) : LM (Option IValue) := do
  let rt ← liftE (rty P t)
  match rt, t with
  | .erased, _ => pure none
  | .tuple [], _ => pure (some (.use .unit))
  | .tuple _, _ => pure (some (.struct rt.show []))
  | .named .., .named n _ _ =>
    if P.structs.any (·.name == n) then
      let fs ← liftE (structFields P t)
      if fs.any (fun f => match rty P f.2 with | .ok r => r.isRuntime | _ => false) then
        throwE (unsupported "an erased call whose result has runtime fields")
      pure (some (.struct rt.show []))
    else throwE (unsupported "an erased call with a runtime result")
  | _, _ => throwE (unsupported "an erased call with a runtime result")

def value (r : RVal KTm KTy) (t : Kernel.Ty) : LM (Option IValue) := do
  match r with
  | .use o => return (← operand P o).map IValue.use
  | .call f as _ _ _ => do
    match ← call P f as with
    | some v => pure (some v)
    | none => zero P t
  | .callPtr o as => do
    let some fp ← operand P o | throwE (unsupported "a call through a logical value")
    let pt ← match o with
      | .copy p | .move p => do
        match ← place P p with
        | .whole _ t => pure t
        | _ => throwE (unsupported "a call through a split place")
      | _ => throwE (unsupported "a call through a constant")
    let .fnPtr modes params _ := pt
      | throwE (unsupported "a call through a value not a function pointer")
    let ps := (modes.zip params).map fun (m, t) => ("", m, t)
    pure (some (.callPtr fp (← args P ps as)))
  | .struct ty fields _ => do
    let ty ← liftM (closeTy P ty)
    let decl ← liftE (structFields P ty)
    let mut ops := []
    for (name, ft) in decl do
      if !(← liftE (rty P ft)).isRuntime then continue
      let some o := fields.lookup name
        | throwE (unsupported "a struct value missing a runtime field")
      if let some o ← operand P o then ops := ops ++ [o]
    let rt ← liftE (rty P ty)
    pure (some (.struct rt.show ops))
  | .variant ty v fields _ => do
    let ty ← liftM (closeTy P ty)
    let vs ← liftE (enumVariants P ty)
    let some vi := vs.findIdx? (·.1 == v)
      | throwE (unsupported "a variant its enum does not declare")
    let ops ← operands P fields
    let rt ← liftE (rty P ty)
    pure (some (.enum rt.show vi ops))
  | .tuple elems => do
    let rt ← liftE (rty P t)
    if elems.isEmpty then pure (some (.use .unit))
    else pure (some (.struct rt.show (← operands P elems)))
  | .array _ elems => return some (.array (← operands P elems))
  | .repeated o _ => do
    match ← operand P o with
    | some o => pure (some (.arrayRepeat o))
    | none => throwE (unsupported "an array of logical values")
  | .len p => do
    let .whole path _ ← place P p
      | throwE (unsupported "the length of a place that is not whole")
    let .int w _ := t | throwE (unsupported "a length that is not an integer")
    pure (some (.len path.ir w))

def assign (p : Place KTm KTy) (r : RVal KTm KTy) : LM Unit := do
  let dest ← place P p
  let t ← match dest with
    | .whole _ t | .split _ t | .erased t => pure t
    | .payload .. => throwE (unsupported "writing a whole payload")
  let some v ← value P r t | pure ()
  match dest with
  | .whole path _ => emit (.assign path.ir v)
  | .split parts t => do
    let rt ← liftE (rty P t)
    let tmp ← liftM (temp rt)
    emit (.assign ⟨tmp, []⟩ v)
    for (part, i) in (parts.filterMap id).zipIdx do
      emit (.assign part.ir (.use (.read ⟨tmp, [.field i]⟩)))
  | _ => do
    let tmp ← liftM (temp (.tuple []))
    emit (.assign ⟨tmp, []⟩ v)

def bindLocal (x : String) (t : Kernel.Ty) : FxM (Option Nat) := do
  let rt ← rtyM P t
  if !rt.isRuntime then
    modify fun fx => { fx with names := (x, .erased t) :: fx.names }
    return none
  let l ← newLocal x rt
  modify fun fx => { fx with names := (x, .place ⟨l, []⟩ t) :: fx.names }
  return some l

def setName (x : String) (b : Bind) : LM Unit :=
  modifyThe Fx fun fx => { fx with names := (x, b) :: fx.names }

def label (name : String) : LM Nat := do
  let fx ← getThe Fx
  set { fx with labels := (name, fx.nextLabel) :: fx.labels, nextLabel := fx.nextLabel + 1 }
  pure fx.nextLabel

def findLabel (name : String) : LM Nat := do
  match (← getThe Fx).labels.lookup name with
  | some l => pure l
  | none => throwE (unsupported "a jump to a label not in scope")

/-- An index fixed where it is evaluated: a literal or a fresh temporary. -/
def fixed : Index → LM Index
  | .literal n => pure (.literal n)
  | .local l => do
    let tmp ← liftM (temp (.int 64 false))
    emit (.assign ⟨tmp, []⟩ (.use (.read ⟨l, []⟩)))
    pure (.local tmp)
  | .deref l => do
    let tmp ← liftM (temp (.int 64 false))
    emit (.assign ⟨tmp, []⟩ (.use (.read ⟨l, [.deref]⟩)))
    pure (.local tmp)

def hold (x : String) (p : Place KTm KTy) : LM Unit := do
  let b ← match ← place P p with
    | .whole path t => do
      let mut proj := []
      for s in path.proj do
        proj := proj ++ [← match s with
          | .element ix => do pure (Proj.element (← fixed ix))
          | other => pure other]
      let path : Path := ⟨path.root, proj⟩
      match t with
      | .tuple elems => do
        let rts ← elems.mapM fun t => liftE (rty P t)
        let parts := rts.zipIdx.map fun (rt, i) =>
          if rt.isRuntime then some (path.then (.field (runtimePosition rts i))) else none
        pure (Bind.split parts t)
      | _ => pure (.place path t)
    | .split parts t => pure (.split parts t)
    | .erased t => pure (.erased t)
    | .payload .. => throwE (unsupported "holding a whole payload")
  setName x b

def holdCall (x : String) (f : Target KTm KTy) (as : List (Arg KTm KTy)) : LM Unit := do
  let some (g, params, ret) ← resolve P f | throwE (unsupported "an erased accessor")
  let .places comps := ret | throwE (unsupported "a hold of a call that yields no place")
  let as ← args P params as
  let rt ← liftE (resultRty P ret)
  let tmp ← liftM (temp rt)
  emit (.assign ⟨tmp, []⟩ (.call g as))
  match comps with
  | [(_, t)] => setName x (.place ⟨tmp, [.deref]⟩ t)
  | _ => do
    let mut parts := []
    let mut i := 0
    for (_, t) in comps do
      if (← liftE (rty P t)).isRuntime then
        parts := parts ++ [some (Path.mk tmp [.field i, .deref])]
        i := i + 1
      else parts := parts ++ [none]
    setName x (.split parts (.tuple (comps.map (·.2))))

def returnPlaces (ps : List (Place KTm KTy)) : LM Unit := do
  let mut addrs : List (Nat × RTy) := []
  for p in ps do
    match ← place P p with
    | .whole path t => do
      let rt ← liftE (rty P t)
      if !rt.isRuntime then continue
      let tmp ← liftM (temp (.ptr rt))
      emit (.assign ⟨tmp, []⟩ (.address path.ir))
      addrs := addrs ++ [(tmp, .ptr rt)]
    | .erased _ => pure ()
    | _ => throwE (unsupported "yielding a split place or a payload")
  let o ← match addrs with
    | [(one, _)] => pure (IOperand.read ⟨one, []⟩)
    | [] => throwE (unsupported "a struct value of a type that is not a struct")
    | _ => do
      let rt := RTy.tuple (addrs.map (·.2))
      let tmp ← liftM (temp rt)
      emit (.assign ⟨tmp, []⟩ (.struct rt.show (addrs.map fun a => .read ⟨a.1, []⟩)))
      pure (.read ⟨tmp, []⟩)
  emit (.ret o)

/-- The names in scope, kept across a branch. -/
def names : LM (List (String × Bind)) := do pure (← getThe Fx).names
def setNames (ns : List (String × Bind)) : LM Unit := modifyThe Fx fun fx => { fx with names := ns }

mutual

/-- The statements of a block, up to the statement that ends it. -/
partial def block (s : Stmt KTm KTy) : FxM IStmt := do
  let ((), out) ← (chain s).run #[]
  pure (.block out.toList)

partial def nested (s : Stmt KTm KTy) : LM IStmt := liftM (block s)

partial def chain : Stmt KTm KTy → LM Unit
  | .var x ty rest => do
    let t ← liftM (closeTy P ty)
    let _ ← liftM (bindLocal P x t)
    chain rest
  | .assign p r rest => do assign P p r; chain rest
  | .letE _ _ _ rest | .take _ _ rest | .put _ _ rest | .unpack _ rest | .destruct _ rest
  | .pack _ _ rest | .select _ _ _ rest | .clear _ rest => chain rest
  | .release x _ rest => do
    setNames ((← names).filter (·.1 != x))
    chain rest
  | .endE x rest => do
    if let some (.place path _) := (← names).lookup x then
      if let (.local l, []) := (path.root, path.proj) then emit (.endE l)
    chain rest
  | .hold x _ p _ rest => do hold P x p; chain rest
  | .holdCall x f as _ _ _ rest => do holdCall P x f as; chain rest
  | .enter v f x _ _ rest => do
    assign P (.loc v) (.call f [.shr (.loc x)] [] [] [])
    chain rest
  | .case o _ arms => do
    let t ← match o with
      | .copy p | .move p => do
        match ← place P p with
        | .whole _ t | .erased t | .split _ t => pure t
        | .payload .. => throwE (unsupported "a case on a whole payload")
      | .const (.bool _) => pure .bool
      | _ => throwE (unsupported "a case on a constant")
    let some scrutinee ← operand P o | throwE (unsupported "a case on a logical value")
    let saved ← names
    match t with
    | .bool => do
      let arm := fun (n : String) => match arms.find? (·.1 == n) with
        | some (_, _, s) => pure s
        | none => throwE (unsupported "a case on bool without both arms")
      let yes ← nested (← arm "true")
      setNames saved
      let no ← nested (← arm "false")
      setNames saved
      emit (.ite scrutinee yes no)
    | _ => do
      let vs ← liftE (enumVariants P t)
      let mut out := []
      for (v, xs, body) in arms do
        let some vi := vs.findIdx? (·.1 == v)
          | throwE (unsupported "a variant its enum does not declare")
        let mut locals := []
        for (x, ft) in (xs.getD []).zip vs[vi]!.2 do
          if let some l ← liftM (bindLocal P x ft) then locals := locals ++ [l]
        let body ← nested body
        setNames saved
        out := out ++ [(vi, locals, body)]
      emit (.case scrutinee out)
  | .casePlace _ p _ arms => do
    let .whole path t ← place P p | throwE (unsupported "a case on a place that is not whole")
    let saved ← names
    match t with
    | .bool => do
      let arm := fun (n : String) => match arms.find? (·.1 == n) with
        | some (_, s) => pure s
        | none => throwE (unsupported "a case on bool without both arms")
      let yes ← nested (← arm "true")
      setNames saved
      let no ← nested (← arm "false")
      setNames saved
      emit (.ite (.read path.ir) yes no)
    | _ => do
      let vs ← liftE (enumVariants P t)
      let mut out := []
      for (v, body) in arms do
        let some vi := vs.findIdx? (·.1 == v)
          | throwE (unsupported "a variant its enum does not declare")
        let body ← nested body
        setNames saved
        out := out ++ [(vi, body)]
      emit (.casePlace path.ir out)
  | .join j _ _ body rest => do
    let l ← label j
    let saved ← names
    let after ← nested body
    setNames saved
    let first ← nested rest
    emit (.loop l first)
    emit after
  | .loop l _ _ _ _ _ body rest => do
    let id ← label l
    let saved ← names
    let inner ← nested body
    setNames saved
    emit (.loop id inner)
    emit (← nested rest)
  | .jump j _ => do emit (.brk (← findLabel j))
  | .break l _ => do emit (.brk (← findLabel l))
  | .continue l _ => do emit (.cont (← findLabel l))
  | .ret o _ => do
    let o := (← operand P o).getD .unit
    emit (.ret o)
  | .retPlaces ps _ => returnPlaces P ps
  | .abort => emit .abort

end

/-- A lowered function, its types still runtime types. -/
structure Lowered where
  name : String
  cAbi : Bool
  params : List (Nat × IMode)
  result : RTy
  locals : List (String × RTy)
  body : Option IStmt
  callees : List Instance

/-- Lower one instance: the work item. -/
def lower (inst : Instance) : Except String Lowered := do
  let some sig := runtimeSig P inst.name
    | .error (unsupported "a call of a function the program does not declare")
  let s ← bindTypes sig.typeParams inst.types
  let (params, ret) := closeSig P sig s
  let go : FxM (List (Nat × IMode) × RTy × Option IStmt) := do
    let mut out := []
    for (x, m, t) in params do
      let rt ← rtyM P t
      if !rt.isRuntime then
        modify fun fx => { fx with names := (x, .erased t) :: fx.names }
        continue
      match m, t with
      | .shr, .tuple elems | .mut, .tuple elems => do
        let mut parts := []
        for (et, i) in elems.zipIdx do
          let ert ← rtyM P et
          if ert.isRuntime then
            let l ← newLocal s!"{x}.{i}" ert
            out := out ++ [(l, IMode.ofMode m)]
            parts := parts ++ [some (Path.mk l [])]
          else parts := parts ++ [none]
        modify fun fx => { fx with names := (x, .split parts t) :: fx.names }
      | _, _ => do
        let l ← newLocal x rt
        out := out ++ [(l, IMode.ofMode m)]
        modify fun fx => { fx with names := (x, .place ⟨l, []⟩ t) :: fx.names }
    let result ← liftM (resultRty P ret)
    let body ← match P.bodies.lookup inst.name with
      | some b => do pure (some (← block P b))
      | none => pure none
    pure (out, result, body)
  let ((ps, result, body), fx) ← go.run { types := s }
  let name := if inst.types.isEmpty then inst.name else inst.key
  pure { name, cAbi := sig.cAbi, params := ps, result, locals := fx.locals.toList, body
         callees := fx.callees.toList }

end

/-! ## Linking -/

/-- The structs and enums of the program, as they are first met. -/
structure Reg where
  structs : List (String × List (String × IType)) := []
  enums : List (String × List (String × List IType)) := []

abbrev RM := StateT Reg (Except String)

def needed : Option IType → RM IType
  | some t => pure t
  | none => throw (unsupported "a logical type where a value is needed")

mutual
/-- The IR type of a runtime type; none for a logical one. -/
partial def itype (P : Kernel.Program) : RTy → RM (Option IType)
  | .erased => pure none
  | .int 32 false => pure (some .u32)
  | .int b s => pure (some (.int b s))
  | .bool => pure (some .bool)
  | .char => pure (some .char)
  | .float w => pure (some (.float w))
  | .never | .tuple [] => pure (some .unit)
  | .ptr e => return some (.ptr (← needed (← itype P e)))
  | .array e n => return some (.array (← needed (← itype P e)) n)
  | .slice e => return some (.slice (← needed (← itype P e)))
  | .str => pure (some (.slice (.int 8 false)))
  | .fnPtr ps r => do
    let mut params := []
    for (m, p) in ps do
      match m, p with
      | .value, p => if let some t ← itype P p then params := params ++ [(IMode.value, t)]
      | m, .tuple es => for e in es do
          if let some t ← itype P e then params := params ++ [(m, t)]
      | m, p => if let some t ← itype P p then params := params ++ [(m, t)]
    let ret := (← itype P r).getD .unit
    pure (some (.fnPtr params ret))
  | t@(.tuple ts) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      let mut fields := []
      for (e, i) in ts.zipIdx do
        if let some ty ← itype P e then fields := fields ++ [(toString i, ty)]
      setStruct name fields
    pure (some (.struct name))
  | t@(.named n _) => do
    let name := t.show
    let ty := t.toTy
    if P.structs.any (·.name == n) then
      if !((← get).structs.any (·.1 == name)) then
        modify fun r => { r with structs := r.structs ++ [(name, [])] }
        let fs ← liftM (structFields P ty)
        let mut fields := []
        for (f, ft) in fs do
          if let some t ← itype P (← liftM (rty P ft)) then fields := fields ++ [(f, t)]
        setStruct name fields
      pure (some (.struct name))
    else
      if !((← get).enums.any (·.1 == name)) then
        modify fun r => { r with enums := r.enums ++ [(name, [])] }
        let vs ← liftM (enumVariants P ty)
        let mut variants := []
        for (v, payload) in vs do
          let mut fields := []
          for ft in payload do
            if let some t ← itype P (← liftM (rty P ft)) then fields := fields ++ [t]
          variants := variants ++ [(v, fields)]
        modify fun r => { r with enums := r.enums.map fun e =>
          if e.1 == name then (name, variants) else e }
      pure (some (.enum name))

partial def setStruct (name : String) (fields : List (String × IType)) : RM Unit :=
  modify fun r => { r with structs := r.structs.map fun e => if e.1 == name then (name, fields) else e }
end

/-- Every runtime function with no type parameters, and every instance
they ask for, lowered and linked. -/
def link (P : Kernel.Program) : Except String IProgram := do
  let mut queue : Array Instance := #[]
  for (name, sig) in P.fns do
    if sig.erased || sig.intrinsic.isSome || !sig.typeParams.isEmpty then continue
    if queue.any (·.key == name) then throw (unsupported "two functions of one name")
    queue := queue.push { name, types := [], key := name }
  let mut next := 0
  let mut lowered : Array Lowered := #[]
  -- Each instance is lowered once; `queue` grows as instances ask for more.
  for _ in [0:100000] do
    if h : next < queue.size then
      let inst := queue[next]
      let l ← match lower P inst with
        | .ok l => pure l
        | .error e => throw s!"{inst.name}: {e}"
      for c in l.callees do
        if !(queue.any (·.key == c.key)) then queue := queue.push c
      lowered := lowered.push l
      next := next + 1
    else break
  let mut functions := []
  let mut reg : Reg := {}
  for l in lowered do
    let conv : RM IFunction := do
      let result ← needed (← itype P l.result)
      let locals ← l.locals.mapM fun (n, t) => do pure (n, ← needed (← itype P t))
      pure { name := l.name, cAbi := l.cAbi, params := l.params, result, locals, body := l.body }
    let (f, r) ← conv.run reg
    reg := r
    functions := functions ++ [f]
  let mut statics := []
  for d in P.statics do
    let storage ← staticStorage P d
    if !storage.isRuntime then continue
    let conv : RM IType := do needed (← itype P storage)
    let (ty, r) ← conv.run reg
    reg := r
    let init ← match d.init with
      | .str text => pure (text.toUTF8.toList.map fun b => IOperand.integer 8 false b.toNat)
      | c => do pure [← constant c]
    statics := statics ++ [(d.name, ty, init)]
  let byName {α : Type} (xs : List (String × α)) := xs.toArray.qsort (·.1 < ·.1) |>.toList
  pure { statics, structs := byName reg.structs, enums := byName reg.enums
         functions := functions.toArray.qsort (·.name < ·.name) |>.toList }

/-! ## The canonical JSON form -/

def tagged (k : String) (v : Json) : Json := Json.mkObj [(k, v)]
def arr (xs : List Json) : Json := Json.arr xs.toArray

partial def IType.json : IType → Json
  | .u32 => "u32"
  | .int b s => tagged "int" (arr [toJson b, toJson s])
  | .bool => "bool"
  | .char => "char"
  | .float w => tagged "float" (toJson w)
  | .unit => "unit"
  | .ptr t => tagged "ptr" t.json
  | .struct n => tagged "struct" (toJson n)
  | .enum n => tagged "enum" (toJson n)
  | .array t n => tagged "array" (arr [t.json, toJson n])
  | .slice t => tagged "slice" t.json
  | .fnPtr ps r => tagged "fnPtr" (arr [arr (ps.map fun (m, t) => arr [toJson m.name, t.json]), r.json])

def Index.json : Index → Json
  | .local l => tagged "local" (toJson l)
  | .deref l => tagged "deref" (toJson l)
  | .literal n => tagged "literal" (toJson n)

def IPlace.json (p : IPlace) : Json :=
  let root := match p.root with
    | .local l => ("root", toJson l)
    | .static x => ("static", toJson x)
  Json.mkObj [root, ("path", arr (p.path.map fun
    | .deref => "deref"
    | .field i => tagged "field" (toJson i)
    | .element i => tagged "element" i.json
    | .payload v f => tagged "payload" (arr [toJson v, toJson f])))]

def IOperand.json : IOperand → Json
  | .read p => tagged "read" p.json
  | .function n => tagged "function" (toJson n)
  | .u32 n => tagged "u32" (toJson n)
  | .integer b s v => tagged "integer" (arr [toJson b, toJson s, toJson (toString v)])
  | .bool b => tagged "bool" (toJson b)
  | .char c => tagged "char" (toJson c)
  | .unit => "unit"
  | .sizeOf t => tagged "sizeOf" t.json
  | .alignOf t => tagged "alignOf" t.json

def IArg.json : IArg → Json
  | .value o => tagged "value" o.json
  | .shared p => tagged "shared" p.json
  | .mutable p => tagged "mutable" p.json

def IValue.json : IValue → Json
  | .use o => tagged "use" o.json
  | .call f as => tagged "call" (arr [toJson f, arr (as.map IArg.json)])
  | .callPtr o as => tagged "callPtr" (arr [o.json, arr (as.map IArg.json)])
  | .struct n os => tagged "struct" (arr [toJson n, arr (os.map IOperand.json)])
  | .enum n v os => tagged "enum" (arr [toJson n, toJson v, arr (os.map IOperand.json)])
  | .address p => tagged "address" p.json
  | .array os => tagged "array" (arr (os.map IOperand.json))
  | .arrayRepeat o => tagged "arrayRepeat" o.json
  | .range p lo hi => tagged "range" (arr [p.json, lo.json, hi.json])
  | .len p b => tagged "len" (arr [p.json, toJson b])
  | .prim op m a b => tagged "prim" (arr [toJson op.name, toJson m.name, a.json, b.json])
  | .not o => tagged "not" o.json
  | .neg m o => tagged "neg" (arr [toJson m.name, o.json])
  | .convert m o t => tagged "convert" (arr [toJson m.name, o.json, t.json])
  | .offset a b => tagged "offset" (arr [a.json, b.json])
  | .slot a b => tagged "slot" (arr [a.json, b.json])
  | .slotMark => "slotMark"

partial def IStmt.json : IStmt → Json
  | .block ss => tagged "block" (arr (ss.map IStmt.json))
  | .assign p v => tagged "assign" (arr [p.json, v.json])
  | .ite o a b => tagged "if" (arr [o.json, a.json, b.json])
  | .case o arms => tagged "case" (arr [o.json, arr (arms.map fun (v, ls, s) =>
      arr [toJson v, toJson ls, s.json])])
  | .casePlace p arms => tagged "casePlace" (arr [p.json, arr (arms.map fun (v, s) =>
      arr [toJson v, s.json])])
  | .loop l s => tagged "loop" (arr [toJson l, s.json])
  | .brk l => tagged "break" (toJson l)
  | .cont l => tagged "continue" (toJson l)
  | .ret o => tagged "return" o.json
  | .abort => "abort"
  | .endE l => tagged "end" (toJson l)
  | .copyBytes a b n => tagged "copyBytes" (arr [a.json, b.json, n.json])
  | .slotRelease o => tagged "slotRelease" o.json

def IProgram.json (p : IProgram) : Json :=
  Json.mkObj [
    ("statics", arr (p.statics.map fun (n, t, os) =>
      arr [toJson n, t.json, arr (os.map IOperand.json)])),
    ("structs", arr (p.structs.map fun (n, fs) =>
      arr [toJson n, arr (fs.map fun (f, t) => arr [toJson f, t.json])])),
    ("enums", arr (p.enums.map fun (n, vs) =>
      arr [toJson n, arr (vs.map fun (v, ts) => arr [toJson v, arr (ts.map IType.json)])])),
    ("functions", arr (p.functions.map fun f => Json.mkObj [
      ("name", toJson f.name), ("cAbi", toJson f.cAbi),
      ("params", arr (f.params.map fun (l, m) => arr [toJson l, toJson m.name])),
      ("result", f.result.json),
      ("locals", arr (f.locals.map fun (n, t) => arr [toJson n, t.json])),
      ("body", match f.body with | some b => b.json | none => Json.null)]))]

end Proverb.CoreSpec.Erase

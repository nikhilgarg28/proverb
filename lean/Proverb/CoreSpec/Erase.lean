import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Print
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

mutual

/-- A closed core type with what erasure ignores taken out: the key under
which types and instances are identified (`RTy` of the compiler). -/
inductive RTy where
  | int (bits : Nat) (signed : Bool)
  /-- `usize` and `isize`: laid out as the integers of the target's width,
  and types of their own, so that code at one is not code at the other. -/
  | size (bits : Nat) (signed : Bool)
  | bool
  | char
  | float (w : Nat)
  | ptr (t : RTy)
  /-- The address of a value in the program's data, with the length where the
  value is a slice or text. -/
  | static (t : RTy)
  | array (t : RTy) (n : Nat)
  | slice (t : RTy)
  | str
  | tuple (ts : List RTy)
  /-- The concrete payload and the ordered table names per hidden type. -/
  | package (payload : RTy) (groups : List (List String))
  /-- `impls` are the implementations that its declaration's bounds were met
  by, where its layout asks for them (`namesBoundTypes`). -/
  | named (name : String) (args : List RTy) (impls : List RImpl)
  | fnPtr (ps : List (IMode × RTy)) (r : RTy)
  /-- The address of a function that foreign code calls. -/
  | externFn (ps : List (IMode × RTy)) (r : RTy)
  | never
  /-- A const argument, which only an application of a declaration holds. -/
  | const (n : Nat)
  | erased
  /-- The member table of a trait: a function pointer per runtime member,
  of the shared ABI (`thunkAbi`), then a size, an alignment and a drop entry
  per associated type, then the addresses of the type arguments that its
  entries run their functions at (`Given`). -/
  | table (trait : String)
  /-- A type record, a type argument's witness in the shared ABI: its size,
  its alignment, its drop `fn(*u8 record, *u8 value)`, what `IOperand.spareOf`
  says of it, which integer it is (`integerOf`) and the records of `n` type arguments (issues/witness-table-dictionaries.md, R1). -/
  | record (n : Nat)
  /-- What foreign code gets for a result of an enum such as `Option`
  (`foreign.result`): a tag of one byte, then the payloads. -/
  | cResult (t : RTy)
  /-- The union of the payloads that such a result has. -/
  | cPayload (t : RTy)

/-- An implementation at closed types, with those that meet its bounds: the
evidence `core.check.evidence` without what has no run-time type. -/
inductive RImpl where
  | mk (name : String) (types : List RTy) (reqs : List RImpl)

end

deriving instance BEq, Inhabited for RTy, RImpl

def RTy.isRuntime : RTy → Bool
  | .erased => false
  | _ => true

mutual

partial def RTy.show : RTy → String
  | .int b s => (if s then "i" else "u") ++ toString b
  | .size _ s => if s then "isize" else "usize"
  | .bool => "bool"
  | .char => "char"
  | .float w => s!"f{w}"
  | .ptr t => s!"Ptr<{t.show}>"
  | .static t => s!"Static<{t.show}>"
  | .array t n => s!"[{t.show}; {n}]"
  | .slice t => s!"[{t.show}]"
  | .str => "str"
  | .tuple ts .. =>
    "(" ++ ", ".intercalate (ts.map RTy.show) ++ (if ts.length == 1 then "," else "") ++ ")"
  | .package payload groups =>
    "Any<|" ++ ", ".intercalate (groups.map ("+".intercalate ·)) ++ "| " ++ payload.show ++ ">"
  | .named n [] [] => n
  | .named n as is =>
    let by' := if is.isEmpty then "" else "; " ++ ", ".intercalate (is.map RImpl.show)
    n ++ "<" ++ ", ".intercalate (as.map RTy.show) ++ by' ++ ">"
  | .fnPtr ps r => "fn" ++ showSig ps r
  | .externFn ps r => "extern fn" ++ showSig ps r
  | .never => "!"
  | .const n => toString n
  | .erased => "_"
  | .table t => s!"table {t}"
  | .record n => s!"record {n}"
  | .cResult t => s!"result {t.show}"
  | .cPayload t => s!"payload {t.show}"
where
  showSig (ps : List (IMode × RTy)) (r : RTy) : String :=
    let p := fun (m, t) => (match m with
      | .value => "" | .shared => "&" | .mutable => "&mut ") ++ RTy.show t
    "(" ++ ", ".intercalate (ps.map p) ++ ") -> " ++ r.show

partial def RImpl.show : RImpl → String
  | .mk n [] [] => n
  | .mk n ts rs =>
    let by' := if rs.isEmpty then "" else "; " ++ ", ".intercalate (rs.map RImpl.show)
    n ++ "<" ++ ", ".intercalate (ts.map RTy.show) ++ by' ++ ">"

end

def unsupported (what : String) : String := s!"the compiler does not support {what} yet"

/-- The error of a program with a run-time type `t`, declared aligned to a
number `n` that is no alignment (`layout.repr.align`). -/
def misalignedError (t : RTy) (n : Nat) : String :=
  s!"`{t.show}` cannot be built: its alignment {n} is not a power of two of at most 2^28"

/-- Erasure selects implementations by receiver, trait and type arguments.
Keep declaration order and coalesce repeated paths to the same application.
Logical indices and associated equalities do not select implementations. -/
def boundRefs (P : Kernel.Program) (p : Kernel.TyParam) : List Kernel.Bound :=
  (p.bounds.flatMap (P.closureAt (.param p.name))).foldl (fun acc b =>
    let args := b.args.map (normTy P)
    if acc.any (fun a => a.trait == b.trait && a.args == args) then acc
    else acc ++ [{ b with args, indices := [] }]) []

/-- The same transitive member tables as a shared body's type parameters.
For now, only bounds without arguments and closed payload layouts. -/
def packageGroups (P : Kernel.Program) (bs : List (List (String × List Kernel.Ty × List (String × Kernel.Ty)) × BinderMarks)) :
    Except String (List (List String)) := do
  let params := (P.inAny bs).scope.drop P.scope.length
  params.mapM fun p => do
    let refs := boundRefs P p
    if refs.any (fun b => !b.args.isEmpty) then throw (unsupported "a trait value")
    pure (refs.map (·.trait))

/-- Search the components of a runtime type, ignoring logical indices. -/
partial def anyComponent (test : Kernel.Ty → Bool) (t : Kernel.Ty) : Bool :=
  test t || match t with
  | .ptr u | .static u | .array u _ | .slice u => anyComponent test u
  | .tuple ts .. | .named _ ts _ _ | .assoc _ _ ts _ _ => ts.any (anyComponent test)
  | .fnPtr _ ps r | .externFn _ ps r => ps.any (anyComponent test) || anyComponent test r
  | _ => false

/-- Whether a type mentions a type parameter. -/
def mentionsParam : Kernel.Ty → Bool :=
  anyComponent fun | .param _ => true | _ => false

/-- Whether the layout of the struct or enum `n` asks which implementations
met its bounds: a field or a payload as declared has a projection, or passes
one of the bounds on. -/
def namesBoundTypes (P : Kernel.Program) (n : String) : Bool :=
  let asks := anyComponent fun
    | .assoc .. => true
    | .named _ _ _ es => es.any (· matches .bound ..)
    | _ => false
  match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
  | some d, _ => d.stored.any (asks ·.2)
  | none, some d => d.variants.any (·.2.any asks)
  | none, none => false

mutual

/-- The runtime type of a closed, normalized core type. -/
partial def rty (P : Kernel.Program) : Kernel.Ty → Except String RTy
  | .int w s size => pure (if size then .size w s else .int w s)
  | .bool => pure .bool
  | .char => pure .char
  | .float w => pure (.float w)
  -- A hidden pointee is sized. Its pointer carries an address alone.
  | .ptr (.param _) => pure (.ptr (.int 8 false))
  -- A pointer has a run-time part also where its target has none
  -- (`mach.value`: such a value has no bytes); it points at `()`.
  | .ptr t => do
    let r ← rty P t
    return .ptr (if r.isRuntime then r else .tuple [])
  | .static t => return .static (← rty P t)
  | .array t (.lit n) => return .array (← rty P t) n
  | .const (.lit n) => pure (.const n)
  | .array _ (.param _) | .const (.param _) => throw (unsupported "an unsubstituted const parameter")
  | .slice t => return .slice (← rty P t)
  | .str => pure .str
  | .tuple ts .. => return .tuple (← ts.mapM (rty P))
  -- a Phantom type has no runtime representation (`erase.phantom`)
  | t@(.named n as _ es) =>
    if isPhantom P t then pure .erased
    else if (P.structs.any (·.name == n)) || (P.enums.any (·.name == n)) then do
      -- A direct pointer to a sized witness always holds one address.
      -- Use the byte pointee only for layout. Dispatch uses the package records.
      -- A nested field and its parent use the same placeholder.
      let indirect := (Kernel.holdsInline P.heldParams t).2.isEmpty
      let args ← as.mapM fun a =>
        if indirect && (a matches .param _) then pure (.int 8 false)
        else rty P a
      let impls ← if namesBoundTypes P n then es.mapM (recordImpl P) else pure []
      -- all of them or none: they are given to the bounds in order
      let impls := if impls.all Option.isSome then impls.filterMap id else []
      let rt := .named n args impls
      if let some k := P.alignNumber t then
        unless Kernel.isAlignment k do throw (misalignedError rt k)
      return rt
    else throw (unsupported "a named type that is not a struct or an enum")
  | .fnPtr ms ps r => return .fnPtr ((ms.map IMode.ofMode).zip (← ps.mapM (rty P))) (← rty P r)
  | .externFn ms ps r => return .externFn ((ms.map IMode.ofMode).zip (← ps.mapM (rty P))) (← rty P r)
  | .assoc .. => throw (unsupported "an associated type with no implementation")
  | .never => pure .never
  | .param _ => throw (unsupported "an unsubstituted type parameter")
  | .logical .. | .any _ _ (.logical ..) => pure .erased
  | .any bs _ body => return .package (← rty P body) (← packageGroups P bs)

/-- The implementation that `e` names, at its types. A hidden type has one
placeholder there, as in `rty`. -/
partial def recordImpl (P : Kernel.Program) : Kernel.Ev → Except String (Option RImpl)
  | .impl name ts _ reqs => do
    let types ← ts.mapM fun
      | .param _ => pure (.int 8 false)
      | t => rty P t
    let reqs ← reqs.mapM (recordImpl P)
    return if reqs.all Option.isSome then some (.mk name types (reqs.filterMap id)) else none
  | .bound .. => pure none

end

/-- Whether another core type may have the runtime type of `t`: some part of
`t` has no value at run time, or is a trait value, whose runtime type leaves
out what its bounds say. The runtime type alone does not show it, since a
pointer to such a part is a pointer to `()`. -/
def sharesRuntimeType (P : Kernel.Program) : Kernel.Ty → Bool :=
  anyComponent fun
    | .logical .. | .any .. => true
    | .named n .. => P.structs.any (fun d => d.name == n && d.phantom) || P.enums.any (fun d => d.name == n && d.phantom)
    | _ => false

def instanceName (g : String) (keys : List RTy) (chosen : List String := []) : String :=
  if keys.isEmpty then g else
    let by' := if chosen.isEmpty then "" else "; " ++ ", ".intercalate chosen
    g ++ "<" ++ ", ".intercalate (keys.map RTy.show) ++ by' ++ ">"

mutual

/-- The implementations that tell apart the instances of one definition at
closed types `ts`, with the evidence `es` for its bounds there. The runtime
types do, unless another core type may have one of them: an implementation
chosen for that type may still run. What a body does depends on such a type only
through evidence: its own, and that which a type it names carries
(`core.check.evidence`). -/
partial def chosen (P : Kernel.Program) (ts : List Kernel.Ty) (es : List Kernel.Ev) :
    Except String (List String) := do
  if !ts.any (sharesRuntimeType P) then return []
  return (← ts.mapM (chosenIn P)).flatten ++ (← es.filterMapM (chosenBy P))

/-- The implementations in the evidence that the type `t` carries. -/
partial def chosenIn (P : Kernel.Program) (t : Kernel.Ty) : Except String (List String) := do
  match t with
  | .ptr (.param _) => pure []
  | .ptr u | .static u | .array u _ | .slice u | .any _ _ u => chosen P [u] []
  | .tuple ts .. => chosen P ts []
  | .fnPtr _ ps r | .externFn _ ps r => chosen P (ps ++ [r]) []
  | .named _ ts _ es =>
    -- The enclosing runtime type has already been checked. A parameter
    -- left in a tag is supplied by the package, not by this instance.
    if ts.any (fun u => u matches .param _) then
      return (← ts.mapM (chosenIn P)).flatten ++ (← es.filterMapM (chosenBy P))
    else chosen P ts es
  | _ => pure []

/-- The implementation `e` names, at its types. A hidden type has one
placeholder there, as in `rty`: what runs for it comes with the trait value. -/
partial def chosenBy (P : Kernel.Program) (e : Kernel.Ev) : Except String (Option String) := do
  match e with
  | .impl name ts _ reqs =>
    let key : Kernel.Ty → Except String RTy
      | .param _ => pure (.int 8 false)
      | t => rty P t
    pure (some (instanceName name (← ts.mapM key) (← chosen P ts reqs)))
  | .bound .. => pure none

end

/-- The name of `g` at closed types, which tells its instances apart. -/
def closedName (P : Kernel.Program) (g : String) (ts : List Kernel.Ty) (es : List Kernel.Ev := []) :
    Except String String := do
  pure (instanceName g (← ts.mapM (rty P)) (← chosen P ts es))

mutual

/-- The core type of a runtime type: what is needed to lay it out. -/
partial def RTy.toTy : RTy → Kernel.Ty
  | .int b s => .int b s false
  | .size b s => .int b s true
  | .bool => .bool
  | .char => .char
  | .float w => .float w
  | .ptr t => .ptr t.toTy
  | .static t => .static t.toTy
  | .array t n => .array t.toTy (.lit n)
  | .slice t => .slice t.toTy
  | .str => .str
  | .tuple ts .. => .tuple (ts.map RTy.toTy)
  | .package payload groups =>
    .any (groups.map fun g => (g.map (·, [], []), false)) [] payload.toTy
  | .named n as impls => .named n (as.map RTy.toTy) [] (impls.map RImpl.toEv)
  | .fnPtr ps r => .fnPtr (modes ps) (ps.map (·.2.toTy)) r.toTy
  | .externFn ps r => .externFn (modes ps) (ps.map (·.2.toTy)) r.toTy
  | .never => .never
  | .const n => .const (.lit n)
  | .erased => .logical .none .plain
  | .table _ | .record _ | .cResult _ | .cPayload _ =>
    panic! "no type argument is a type that only erasure makes"
where
  modes (ps : List (IMode × RTy)) : List Mode := ps.map fun p => match p.1 with
    | .value => .val | .shared => .shr | .mutable => .mut

partial def RImpl.toEv : RImpl → Kernel.Ev
  | .mk name types reqs => .impl name (types.map RTy.toTy) [] (reqs.map RImpl.toEv)

end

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
  /-- The address of a function that foreign code calls (`fn.pointer.extern`).
  It is only passed on, so nothing depends on its signature. -/
  | foreignFn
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

/-- `p` is `q` or a part of it. -/
def IPlace.partOf (p q : IPlace) : Bool := p.root == q.root && q.path.isPrefixOf p.path

inductive IOperand where
  | read (p : IPlace)
  | function (name : String)
  /-- The address by which foreign code calls the function. -/
  | foreignFn (name : String)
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
  /-- An offset in a concrete record, counting only retained fields. -/
  | offsetOf (t : IType) (i : Nat)
  /-- The address of a static, as a byte pointer: only in the value of
  another static, or of itself. -/
  | address (name : String)
  /-- What is known of the spare values of a type (`layout.spare`,
  `CoreSpec.Layout.spares`), a `u64`: in order the offset of a number, how many
  bytes it has, the first and the last that a value has there, and 1 for a type
  without values. -/
  | spareOf (t : IType) (part : Nat)
  /-- A word of what shared code is told of an enum without a declared tag
  (`CoreSpec.Layout.enumWords`), a `u64`. They lie as in the table of
  `lowerEnumLayout`. -/
  | enumOf (t : IType) (word : Nat)
  deriving Inhabited

/-- What a static holds when the program starts. Bytes it does not name are
unwritten. -/
inductive IInit where
  | value (o : IOperand)
  /-- A struct's fields, an array's elements, or a slice's address and
  length, in order. -/
  | parts (xs : List IInit)
  /-- A variant of an enum or a union with its payload. -/
  | variant (v : Nat) (xs : List IInit)
  deriving Inhabited

inductive IArg where
  | value (o : IOperand)
  /-- A by-value argument whose operand was a `move` of a whole place. -/
  | moved (p : IPlace)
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

/-- A primitive operation's mode (`Prim.Mode`); a comparison and a bitwise
operation are always `checked`, which for them tests nothing. -/
abbrev IOverflow := Prim.Mode

/-- A count of the bits of an unsigned integer (`ops.int.bit-methods`): its
one bits, or the zero bits above its highest or below its lowest one bit
(the width, for zero). -/
inductive ICountOp where
  | ones | leadingZeros | trailingZeros
  deriving BEq, Inhabited, Repr

inductive IValue where
  | use (o : IOperand)
  /-- A count of the bits of an unsigned integer operand, a `u32`. -/
  | count (op : ICountOp) (o : IOperand)
  | prim (op : IOp) (mode : IOverflow) (a b : IOperand)
  | not (o : IOperand)
  | neg (mode : IOverflow) (o : IOperand)
  /-- A conversion to an integer type. -/
  | floatBits (o : IOperand)
  | charConversion (o : IOperand)
  | convert (mode : IOverflow) (o : IOperand) (t : IType)
  | call (f : String) (args : List IArg)
  | callPtr (o : IOperand) (args : List IArg)
  | struct (name : String) (os : List IOperand)
  | enum (name : String) (v : Nat) (os : List IOperand)
  | address (p : IPlace)
  | sliceData (p : IPlace)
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
  | emptyPtr
  | tryAlloc (size align : IOperand)
  | isNull (ptr : IOperand)
  /-- The null pointer, which no source `Ptr` is (`types.ptr`). -/
  | nullPtr
  /-- A pointer as a pointer of another type. -/
  | pointerCast (o : IOperand) (t : IType)
  | pointerAddress (o : IOperand)
  | pointerTag (p n : IOperand)
  | pointerClear (p mask : IOperand)
  /-- The pointer with an address, a `u64`, where 0 is null: a pointer into any
  memory whose address was taken, whatever the number was made from
  (`core.asm.ptr.code`). -/
  | addressPointer (o : IOperand)
  deriving Inhabited

/-- A register of an asm block (`asm.block`): where its value is loaded from
before the block's first line, where it is stored after the last, and
whether the block changes it. A register that is not stored may be neither
loaded nor read after the block. -/
structure IRegister where
  name : String
  input : Option IPlace
  output : Option IPlace
  changed : Bool
  deriving Inhabited

/-- An operand in memory of an asm block. The line of an instruction has
`{n}` for the operand `n`. -/
inductive IMemory where
  /-- A place that the lines read, and may write (`core.asm.mem`). With
  `home`, an instruction asks for its address (`core.asm.form.home`), so a
  backend gives the lines the place itself, and no copy. -/
  | place (place : IPlace) (written home : Bool)
  /-- The memory at an address as the assembler writes it, for a value of
  the type (`core.asm.mem.at`). A block with one may read and write any
  memory whose address the program has taken. -/
  | address (text : String) (type : IType)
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
  | unreachable
  | abort
  /-- Where a local's lifetime starts: only for a local that also has an
  `endE` in the function. The backend tells LLVM so that slots of locals
  never live together may share one place; the run ignores it. -/
  | startE (l : Nat)
  | endE (l : Nat)
  /-- Copy a number of bytes (a `u64`) from the second pointer to the
  first; the ranges do not overlap. -/
  | copyBytes (dst src n : IOperand)
  /-- Copy a number of bytes (a `u64`) from the second pointer to the
  first; the ranges may overlap (memmove, RFC 0082 `move`). -/
  | moveBytes (dst src n : IOperand)
  /-- Set a number of bytes (a `u64`) from the pointer to the byte (a `u8`)
  (memset, RFC 0082 `write_bytes`). -/
  | setBytes (dst b n : IOperand)
  /-- Free every slot made since the mark was taken. -/
  | slotRelease (mark : IOperand)
  /-- An asm block (`asm.exact`): these lines of the architecture's
  assembler, each one instruction, and nothing else. It may change the
  flags whatever its lines are. -/
  | asm (arch : String) (lines : List String) (registers : List IRegister) (memory : List IMemory)
  | free (ptr : IOperand)
  /-- An atomic step at a place of an integer, a `bool` or a pointer
  (`mach.atomic`). `old` receives the value found there; `value` is what the
  step writes or combines with it. -/
  | atomic (op : AtomicOp) (order : Order) (old : Option IPlace) (at_ : IPlace) (value : Option IOperand)
  /-- Write `new` if the place holds `expected`: `done` receives whether it
  did, and `old` what it held. `failed` is the order when it did not. -/
  | compareExchange (order failed : Order) (done old at_ : IPlace) (expected new : IOperand)
  /-- A fence of an order other than `relaxed`. -/
  | fence (order : Order)
  deriving Inhabited

structure IFunction where
  name : String
  cAbi : Bool
  /-- It has no body and is what the address in its first parameter is of. -/
  through : Bool := false
  params : List (Nat × IMode)
  /-- The least and the greatest value that `needs` allows a parameter, by
  its local, where they are fewer than all of its type's. -/
  limits : List (Nat × Nat × Nat) := []
  result : IType
  locals : List (String × IType)
  body : Option IStmt

structure IProgram where
  /-- The width in bits of the target's pointers and `usize`. -/
  word : Nat := 64
  /-- How the target aligns scalars. -/
  scalarAlign : Kernel.ScalarAlign := {}
  bigEndian : Bool := false
  /-- The runtime statics in declaration order: name, storage, initializer. -/
  statics : List (String × IType × IInit)
  structs : List (String × List (String × IType))
  enums : List (String × List (String × List IType))
  /-- The enums that store no tag: the unions (`types.union`), by name. -/
  untagged : List String := []
  /-- The integers that store the tags of enums with a declared tag
  (`layout.repr.tag`), by the name of the enum. -/
  tags : List (String × IType) := []
  tagValues : List (String × List Nat) := []
  /-- The variants of an enum that have a field of a type without values
  (`layout.enum.absent`), by the name of the enum. -/
  never : List (String × List Nat) := []
  /-- The structs declared with an alignment (`layout.repr.align`), by name:
  a power of two, in bytes. -/
  aligned : List (String × Nat) := []
  /-- The structs whose bytes change behind a `&`, by name: the `StaticMut`s
  (`static.mut.handle`). -/
  shared : List String := []
  /-- The fields of structs whose numbers a proof field bounds
  (`layout.spare.read`), by the name of the struct and the position of the
  field: the first and the last number that a value has there, or `none`
  where no number is left over. -/
  numbers : List (String × List (Nat × Option (Nat × Nat))) := []
  functions : List IFunction

/-! ## One function -/

/-- A place before it is written as the IR's. -/
structure Path where
  root : Root
  proj : List Proj := []
  deriving Inhabited

/-- The element `i` of the array at a place. -/
def IPlace.element (p : IPlace) (i : Nat) : IPlace :=
  { p with path := p.path ++ [.element (.literal i)] }

def Path.then (p : Path) (s : Proj) : Path := { p with proj := p.proj ++ [s] }

inductive Bind where
  | place (p : Path) (t : Kernel.Ty)
  | group (parts : List Bind) (t : Kernel.Ty)
  | split (parts : List (Option Path)) (t : Kernel.Ty)
  | erased (t : Kernel.Ty)
  /-- In a shared body, a place of a type that mentions a type parameter:
  the local holding its address. -/
  | dyn (l : Nat) (t : Kernel.Ty)
  deriving Inhabited

inductive PlaceL where
  | whole (p : Path) (t : Kernel.Ty)
  | group (parts : List Bind) (t : Kernel.Ty)
  | split (parts : List (Option Path)) (t : Kernel.Ty)
  | payload (p : Path) (v : Nat) (ts : List Kernel.Ty)
  | erased (t : Kernel.Ty)
  | dyn (l : Nat) (t : Kernel.Ty)
  /-- The payload of a variant of a dynamic enum: the local holding the
  enum's address, its type, the variant. -/
  | dynPayload (l : Nat) (t : Kernel.Ty) (v : Nat)

/-- What an instance is (the compiler's `Kind`). -/
inductive Kind where
  /-- A function at its type arguments: the generic body specialized, or an
  adapter to the shared body, as the policy says. Calls never name an
  adapter: it is for where a function of the instance's own signature is
  needed, as for its address. -/
  | inst
  /-- The shared body of a generic function. -/
  | shared
  /-- The entry of the member table of `trait` at the concrete type
  `types[0]` for its `member`th runtime member. -/
  | thunk (trait : String) (member : Nat)
  /-- The entry of member tables of `trait` for its runtime member `member`,
  at every type whose implementation runs the shared body of the function
  the instance names (`commonEntry`). -/
  | entry (trait member : String)
  /-- The drop glue of the concrete type `types[0]`: a function of one
  `&mut` parameter that ends the value it points to (`core.ctx.drop`). -/
  | glue
  /-- The drop entry of the type record of the concrete type `types[0]`,
  `fn(record: *u8, value: *u8)`: its drop glue on the value; with no types,
  the entry of every type with no cleanup, which does nothing. -/
  | recordDrop
  /-- What computes the layout of an enum of a type that only a run knows. -/
  | enumLayout
  /-- The shared glue of the constructor of the struct, enum or tuple type
  `types[0]`, its arguments type parameters: the drop entry of the records a
  shared body makes for its dynamic types (`lowerSharedGlue`). -/
  | sharedGlue
  /-- What foreign code calls for an exported function whose result C sees as
  a struct (`foreign.result`). -/
  | cResult
  /-- The call through a pointer of the `extern fn` type `types[0]`: a function
  without a body that takes the address and then the arguments, and calls what is
  there with the C ABI. -/
  | foreignCall
  deriving BEq, Inhabited

/-- A static a lowered function refers to by the key the linker makes it
from: a trait's member table, a type record, or what a shared body is told of
an enum, at a concrete type. A
member table is of a trait at its arguments (`Join<u32>` at `u32`): the
implementation its entries run is the one at the receiver and those
arguments (`core.check.trait`). -/
inductive Table where
  | members (b : Kernel.Bound)
  | record
  | enum
  deriving BEq, Inhabited

/-- `t`, and the implementations that tell it apart from the types of its
runtime type (`chosen`), with the evidence `es` for a trait. -/
def shownAt (P : Kernel.Program) (t : Kernel.Ty) (es : List Kernel.Ev) : Except String String := do
  let by' ← chosen P [t] es
  pure ((← rty P t).show ++ if by'.isEmpty then "" else "; " ++ ", ".intercalate by')

/-- The name of the static of `k` at the closed type `t`, with the type's
evidence for a member table's trait. -/
def Table.staticName (P : Kernel.Program) (k : Table) (t : Kernel.Ty) (es : List Kernel.Ev) :
    Except String String := do
  let of ← shownAt P t es
  pure <| match k with
    | .members b => s!"{Print.bound b} table for {of}"
    | .record => s!"record for {of}"
    | .enum => s!"layout of {of}"

/-- The type arguments that an entry which serves many tables finds through
its own (`Kind.entry`): those of the implementation, for a function of its
own; the receiver and the trait's arguments, for a default of the trait. -/
inductive Given where
  | implementation
  | receiver
  deriving BEq, Inhabited

/-- The name of the static with the type arguments that the member table of
`b` leads to, `of` being its closed type (`shownAt`). -/
def Given.staticName (b : Kernel.Bound) (of : String) : Given → String
  | .implementation => s!"{Print.bound b} implementation for {of}"
  | .receiver => s!"{Print.bound b} receiver for {of}"

/-- The name of the drop entry of the records of types with no cleanup. -/
def recordDropNone : String := "$drop.none"

/-- The name of the function that computes the layout of an enum. -/
def enumLayoutName : String := "$layout.enum"

/-- The prefix of the name of a constructor's shared glue. -/
def sharedGlueName : String := "$drop.shared"

/-- The name of the drop entry of a concrete type's record. -/
def recordDropName : String := "$drop.record"

/-- Which instances of generic functions are specialized and which go
through their function's shared body (the compiler's `Specialization`). -/
inductive Specialization where
  /-- Every instance is specialized. -/
  | alwaysSpecialize
  /-- Every instance goes through the shared body. -/
  | alwaysShare
  /-- Specialized when the generic function's body has at most `n`
  statements (`statementCount`), shared otherwise. -/
  | threshold (n : Nat)
  deriving BEq, Repr

mutual
/-- The number of statements in a body: every statement form counts one,
with the statements nested in it. -/
def statementCount {Tm LT : Type} : Stmt Tm LT → Nat
  | .var _ _ s | .assign _ _ s | .letE _ _ _ s | .bind _ _ s
  | .address _ _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s
  | .clear _ s | .hold _ _ _ _ s | .holdCall _ _ _ _ _ _ s | .release _ _ s
  | .enter _ _ _ _ _ s | .openAny _ _ _ _ s | .asm _ _ _ s | .endAsm _ s => 1 + statementCount s
  | .case _ _ arms => 1 + armsCount arms
  | .casePlace _ _ _ arms => 1 + placeArmsCount arms
  | .join _ _ _ body rest | .loop _ _ _ _ _ _ body rest =>
    1 + statementCount body + statementCount rest
  | .labels ls s => 1 + labelsCount ls + statementCount s
  | .branch _ _ a s => 1 + statementCount a + statementCount s
  | .goto _ a => 1 + statementCount a
  | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => 1
def labelsCount {Tm LT : Type} : List (LabelHead Tm LT × Stmt Tm LT) → Nat
  | [] => 0
  | (_, b) :: r => statementCount b + labelsCount r
def armsCount {Tm LT : Type} : List (String × Option (List String) × Stmt Tm LT) → Nat
  | [] => 0
  | (_, _, b) :: r => statementCount b + armsCount r
def placeArmsCount {Tm LT : Type} : List (String × Stmt Tm LT) → Nat
  | [] => 0
  | (_, b) :: r => statementCount b + placeArmsCount r
end

/-- The call target of an rvalue. -/
def rvalTargets {Tm LT : Type} : RVal Tm LT → List (Target Tm LT)
  | .call f .. => [f]
  | _ => []

mutual
/-- The call targets of a body, in order. -/
def bodyTargets {Tm LT : Type} : Stmt Tm LT → List (Target Tm LT)
  | .assign _ (.call f ..) s | .holdCall _ f _ _ _ _ s | .enter _ f _ _ _ s => f :: bodyTargets s
  | .var _ _ s | .assign _ _ s | .letE _ _ _ s | .bind _ _ s
  | .address _ _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s | .endE _ s
  | .clear _ s | .hold _ _ _ _ s | .release _ _ s
  | .openAny _ _ _ _ s | .asm _ _ _ s | .endAsm _ s => bodyTargets s
  | .case _ _ arms => armsTargets arms
  | .casePlace _ _ _ arms => placeArmsTargets arms
  | .join _ _ _ body rest | .loop _ _ _ _ _ _ body rest => bodyTargets body ++ bodyTargets rest
  | .labels ls s => labelsTargets ls ++ bodyTargets s
  | .branch r _ a s => rvalTargets r ++ bodyTargets a ++ bodyTargets s
  | .goto r a => rvalTargets r ++ bodyTargets a
  | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => []
def labelsTargets {Tm LT : Type} : List (LabelHead Tm LT × Stmt Tm LT) → List (Target Tm LT)
  | [] => []
  | (_, b) :: r => bodyTargets b ++ labelsTargets r
def armsTargets {Tm LT : Type} : List (String × Option (List String) × Stmt Tm LT) → List (Target Tm LT)
  | [] => []
  | (_, _, b) :: r => bodyTargets b ++ armsTargets r
def placeArmsTargets {Tm LT : Type} : List (String × Stmt Tm LT) → List (Target Tm LT)
  | [] => []
  | (_, b) :: r => bodyTargets b ++ placeArmsTargets r
end

/-- Whether the body takes the address of `q` at run time (`core.rval.addr`). -/
partial def usesAddress {Tm LT : Type} (q : String) : Stmt Tm LT → Bool
  | .assign _ (.addr r) s => r == q || usesAddress q s
  | .var _ _ s | .assign _ _ s | .letE _ _ _ s | .bind _ _ s | .holdCall _ _ _ _ _ _ s | .enter _ _ _ _ _ s
  | .address _ _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s | .selectVal _ _ _ _ _ s
  | .endE _ s | .clear _ s | .hold _ _ _ _ s | .release _ _ s
  | .openAny _ _ _ _ s | .asm _ _ _ s | .endAsm _ s => usesAddress q s
  | .case _ _ arms => arms.any fun a => usesAddress q a.2.2
  | .casePlace _ _ _ arms => arms.any fun a => usesAddress q a.2
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s | .branch _ _ b s => usesAddress q b || usesAddress q s
  | .labels ls s => ls.any (fun l => usesAddress q l.2) || usesAddress q s
  | .goto _ a => usesAddress q a
  | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => false

/-- Whether an instance of the generic function `name` goes through its
shared body. A function in `forced` (`forcedSpecialize`) is compiled once
per argument whatever the policy. -/
def Specialization.shares (s : Specialization) (P : Kernel.Program) (forced : List String)
    (name : String) : Bool :=
  if forced.contains name then false else
  match s with
  | .alwaysSpecialize => false
  | .alwaysShare => true
  | .threshold n => match P.bodyOf name with
    | some b => statementCount b > n
    | none => false

/-- A runtime function at closed type arguments. `key` is its IR name. -/
structure Instance where
  name : String
  types : List Kernel.Ty
  key : String
  kind : Kind := .inst
  /-- The evidence for the bounds of its type parameters at `types`
  (`core.check.evidence`); for a member table's entry, the receiver's
  evidence for the trait. The key names it where the types do not decide it
  (`chosen`). -/
  evidence : List Kernel.Ev := []

/-- How a dynamic enum says which variant it is. -/
inductive DynTag where
  /-- A type that isn't an enum, or a union. -/
  | none
  /-- By a declared tag at offset 0, of so many bits and these values. -/
  | declared (bits : Nat) (values : List Nat)
  /-- As the words at this place say (`enumLayout`). `starts` are those of the
  variants' headers. -/
  | computed (table : IPlace) (offset bytes : IOperand) (starts : List Nat)
  deriving Inhabited

/-- Of a type without spare values that has values. -/
def noSpares : List IOperand := List.replicate 5 (.integer 64 false 0)

/-- How many words a record has in front of the records of type arguments: the
size, the alignment, the drop entry, what `IOperand.spareOf` says and
`integerOf`. -/
def recordWords : Nat := 9

/-- The integer types, in the order of their numbers in a type record, which
start at 1. `word` is the width of `usize`. -/
def integerTypes (word : Nat) : List Kernel.Ty := [true, false].flatMap fun signed =>
  [8, 16, 32, 64, 128].map (.int · signed false) ++ [.int word signed true]

/-- Which integer type `t` is, or 0 for any other type: a struct may bound a
number whose type is a type parameter (`core.check.spare`). -/
def integerOf (t : Kernel.Ty) : Nat := match t with
  | .int width signed size =>
    let i := if size then some 5 else [8, 16, 32, 64, 128].idxOf? width
    match i with
    | some i => i + (if signed then 1 else 7)
    | none => 0
  | _ => 0

/-- The layout of a dynamic type, as operands computed on entry. -/
structure DynLayout where
  size : IOperand
  align : IOperand
  /-- The offset of each field of a struct or tuple; none for a logical one. -/
  fields : List (Option IOperand) := []
  /-- The offsets of each variant's payload fields, for an enum. -/
  variants : List (List (Option IOperand)) := []
  /-- What an enum around one knows of an enum (`spares`). -/
  spares : List IOperand := noSpares
  tag : DynTag := .none
  deriving Inhabited

/-- The state of a shared body (`body/shared.rs`). -/
structure Shared where
  /-- The size and alignment of each type parameter, loaded from its record
  on entry. -/
  params : List (String × IOperand × IOperand)
  /-- The record of each type parameter: a byte pointer. -/
  records : List (String × Nat)
  /-- The records made on entry for dynamic types that are not a type
  parameter, as byte pointers, by `tyKey`. -/
  built : List (String × IOperand) := []
  /-- The member-table pointer of each bound: (type parameter, trait, type arguments). -/
  tables : List ((String × String × List Kernel.Ty) × Nat)
  /-- The enums that the caller told the words of, each with a pointer to
  them, by `tyKey`. -/
  enums : List (String × Nat) := []
  /-- Where a dynamic result is written. -/
  out : Option (Nat × Kernel.Ty)
  /-- The slot stack's top on entry. -/
  mark : Nat
  /-- The statements run on entry, in order. -/
  prologue : Array IStmt := #[]
  /-- The layouts computed so far, by `tyKey`. -/
  layouts : List (String × DynLayout) := []
  /-- The spare values of the dynamic types asked about so far, by `tyKey`. -/
  spares : List (String × List IOperand) := []
  /-- The runtime result of a body whose result is concrete. -/
  result : RTy

structure Opened where
  record : Nat
  layout : Nat
  tables : List (String × Nat)

/-- How a piece of a block's text ends: control goes on into the label that
follows, which is the one named, or never gets there, or the block ends. -/
inductive AsmExit where
  | falls (label : String)
  | never
  | ends
  deriving Inhabited

/-- The lines of an asm block from one label to the next. `order` is the
label's place in the text, 0 for the start of the block. -/
structure AsmPiece where
  order : Nat := 0
  label : String := ""
  lines : List String := []
  exit : Option AsmExit := none
  deriving Inhabited

/-- The asm block a chain is in: its architecture, its inputs and other
registers by their locals, the lines so far, and the locals that they
changed. `start` is the number of statements emitted before it. -/
structure AsmBlock where
  arch : String
  inputs : List String
  new : List String
  /-- The piece the chain is in, and those that are done. -/
  piece : AsmPiece := {}
  done : List AsmPiece := []
  /-- Each label in scope with its place in the text. -/
  labels : List (String × Nat) := []
  /-- Where the end of the block is from here: at each group of labels, the
  child that has it. `none` in a chain that does not lead there. -/
  route : Option (List Nat)
  changed : List String := []
  /-- The places in memory that the lines so far name. -/
  memory : List IMemory := []
  /-- The locals whose storage ends in the block. It ends after the block's
  statement, since nothing but the instructions runs in the block. -/
  ended : List Nat := []
  start : Nat

structure Fx where
  /-- Loaded at the open, never hoisted to the function's prologue. -/
  opened : List (String × Opened) := []
  types : List (String × Kernel.Ty)
  locals : Array (String × RTy) := #[]
  callees : Array Instance := #[]
  names : List (String × Bind) := []
  labels : List (String × Nat × Nat) := []
  openedMarks : List Nat := []
  nextLabel : Nat := 0
  /-- Set when lowering a shared body. -/
  shared : Option Shared := none
  /-- The names a statement of the body ends with `end`: a `var` of one of
  these names gets a `startE` at its declaration. Set from the whole body
  before it is lowered, since an `end` may lie in a loop or a branch
  outside the declaration. -/
  ended : List String := []
  /-- The type parameters a shared body keeps, whose bounds may fix their
  associated types; none in a body at closed types. -/
  scope : List Kernel.TyParam := []
  /-- The statics the function refers to: member tables and type records,
  each at a concrete type, a member table with the type's evidence for its
  trait (`core.check.evidence`). -/
  tables : Array (Table × Kernel.Ty × List Kernel.Ev) := #[]
  /-- The type parameters `types` replaces, and the evidence for each one's
  bounds at its type (`core.check.evidence`): by which an associated type
  of one closes and a member call runs. -/
  params : List Kernel.TyParam := []
  evidence : List (String × List Kernel.Ev) := []
  /-- Runtime types named only by a size, an alignment or a cast. -/
  used : Array RTy := #[]
  /-- The width in bits of the target's pointers and `usize`: the type of
  sizes, offsets and indexes. -/
  word : Nat := 64
  /-- The pointers whose addresses the program uses at run time, each with
  the local that holds it (`core.rval.addr`). -/
  pointers : List (String × Nat) := []
  /-- The asm block that the statement is in. -/
  asm : Option AsmBlock := none
  /-- The functions whose calls run their shared body (`sharesBody`). -/
  shares : String → List Kernel.Ty → List Kernel.Ev → Bool := fun _ _ _ => false

/-- Why a function cannot be lowered, and the statement of its body it is
at, located as the checker's `CoreError.path` locates one: `[n]` is the
`n`th statement of the body's chain, `[n, i, ..]` the rest of the path in
the `i`th chain statement `n` holds. Empty when not at a statement. -/
structure EraseError where
  message : String
  path : List Nat := []
  deriving Inhabited

/-- An error at no statement. -/
def EraseError.of (m : String) : EraseError := { message := m }
instance : MonadLift (Except String) (Except EraseError) :=
  ⟨fun e => e.mapError fun m => { message := m }⟩

/-- An error raised by a statement itself. -/
def EraseError.here (e : EraseError) : EraseError :=
  if e.path.isEmpty then { e with path := [0] } else e

/-- An error of the rest of a statement's chain, as one of the chain. -/
def EraseError.next (e : EraseError) : EraseError :=
  match e.path with
  | n :: p => { e with path := (n + 1) :: p }
  | [] => e

/-- An error of the `i`th nested chain of the statement at the front. -/
def EraseError.child (e : EraseError) (i : Nat) : EraseError :=
  { e with path := 0 :: i :: e.path }

abbrev FxM := StateT Fx (Except EraseError)

/-- The `usize` constant `n` of a target whose `usize` has `w` bits: a
`u32` one on a 32-bit target, as every `u32` constant is. -/
def usizeC (w n : Nat) : IOperand := if w == 32 then .u32 n else .integer w false n

/-- `usize`, in a function being lowered. -/
def wordR : FxM RTy := do pure (.int (← get).word false)
/-- The `usize` constant `n`, in a function being lowered. -/
def wordC (n : Nat) : FxM IOperand := do pure (usizeC (← get).word n)

def bindTypes' (params : List Kernel.TyParam) (args : List Kernel.Ty) :
    Except String (List (String × Kernel.Ty)) :=
  if params.length != args.length then .error (unsupported "a type argument list of the wrong length")
  else pure ((params.map TyParam.name).zip args)

section
variable (P : Kernel.Program)

def closeTy (t : Kernel.Ty) : FxM Kernel.Ty := do
  let fx ← get
  return normTy { P with scope := fx.scope } (P.substTyEv fx.types [] fx.evidence fx.params t)

/-- Evidence with the function's type parameters replaced, a bound of one
becoming the evidence for it (`core.check.evidence`). -/
def closeEv (e : Kernel.Ev) : FxM Kernel.Ev := do
  let fx ← get
  return (P.substEv fx.types [] fx.evidence fx.params e).getD e

def rtyM (t : Kernel.Ty) : FxM RTy := liftM (rty P t)

def newLocal (name : String) (t : RTy) : FxM Nat := do
  let fx ← get
  set { fx with locals := fx.locals.push (name, t) }
  pure fx.locals.size

def temp (t : RTy) : FxM Nat := do
  newLocal s!"$t{(← get).locals.size}" t

/-- The instance of a function at type arguments. A primitive operation has
none: its calls are machine operations (`intrinsic`). -/
def callee (g : String) (types : List Kernel.Ty) (evidence : List Kernel.Ev := []) : FxM String := do
  if (P.fns.lookup g).any (·.intrinsic.isSome) then
    throw (EraseError.of (unsupported "a primitive operation used as a function value"))
  let key ← liftM (closedName P g types evidence)
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    set { fx with callees := fx.callees.push { name := g, types, key, evidence } }
  pure key

/-- The fields of a struct type as closed core types, in declaration order
(the compiler's `Cx::struct_fields`): its type parameters replaced, its
indices left as written, since they do not change a runtime type. -/
def structFields (t : Kernel.Ty) : Except String (List (String × Kernel.Ty)) :=
  match t with
  | .named n args _ es => match P.structs.find? (·.name == n) with
    | some d => do
      let s ← bindTypes' d.typeParams args
      let evs := evidenceFor d.typeParams es
      pure (d.stored.map fun (f, ft) => (f, normTy P (P.substTyEv s [] evs d.typeParams ft)))
    | none => .error (unsupported "a field of a value that is not a struct")
  | _ => .error (unsupported "a field of a value that is not a struct")

/-- The spare values that the proofs of a struct leave its field `f` of type `ft`
(`core.check.spare`), or `none` where they say nothing of it. -/
def boundedNumber (t : Kernel.Ty) (f : String) (ft : Kernel.Ty) :
    Except String (Option (Option SpareValues.Spare)) := do
  let .named n args _ _ := t | return none
  let some d := P.structs.find? (·.name == n) | return none
  match Kernel.conditionedField P d args f ft with
  | none => pure none
  | some (some (_, spare)) => pure (some spare)
  | some none => .error (unsupported "the spare values of a field whose type is open")

/-- Whether the spare values of a struct's field are known only with its type
arguments (`boundedNumber`). -/
def openNumber (t : Kernel.Ty) (f : String) (ft : Kernel.Ty) : Bool :=
  match t with
  | .named n args _ _ => match P.structs.find? (·.name == n) with
    | some d => (Kernel.conditionedField P d args f ft matches some none)
    | none => false
  | _ => false

/-- Whether a place of this type is held as a descriptor, the address of its
data and a length: a slice, text, or a struct around one of them (the
compiler's `Cx::descriptor`).

A descriptor lives in a slot of some function, and the slot may end before
the data does. So a place leaves a function as its descriptor, by value, and
never as the address of the slot. A copy is the same place only if the
descriptor is all there is: a write to another field of the struct would be
lost. -/
partial def descriptor (t : Kernel.Ty) : Except String Bool :=
  match t with
  | .slice _ | .str => pure true
  | .named n .. => match P.structs.find? (·.name == n) with
    | some d => do
      if d.phantom then return false
      let fields := (← structFields P t).map (·.2)
      let around ← fields.anyM descriptor
      if around && (← fields.filterM fun t => return (← rty P t).isRuntime).length != 1 then
        .error (unsupported "a place that holds a slice next to other fields")
      pure around
    | none => pure false
  | _ => pure false

/-- The variants of an enum type, each with its payload as closed types. -/
def enumVariants (t : Kernel.Ty) : Except String (List (String × List Kernel.Ty)) :=
  match t with
  | .named n args _ es => match P.enums.find? (·.name == n) with
    | some d => do
      let s ← bindTypes' d.typeParams args
      let evs := evidenceFor d.typeParams es
      pure (d.variants.map fun (v, ts) =>
        (v, ts.map fun t => normTy P (P.substTyEv s [] evs d.typeParams t)))
    | none => .error (unsupported "a variant of a value that is not an enum")
  | _ => .error (unsupported "a variant of a value that is not an enum")

/-- Whether a type has no values: it is `!`, or has a part that has none
(`layout.enum.absent`). -/
partial def hasNever (t : Kernel.Ty) : Except String Bool :=
  match t with
  | .never => pure true
  | .tuple elems .. => elems.anyM hasNever
  | .array elem len => if len matches .lit 0 then pure false else hasNever elem
  | .named n .. =>
    if P.structs.any (·.name == n) then do
      (← structFields P t).anyM fun f => hasNever f.2
    else if P.enums.any (fun d => d.name == n && !d.phantom && !d.union && d.tag.isNone) then do
      (← enumVariants P t).allM fun v => v.2.anyM hasNever
    else pure false
  | _ => pure false

/-- Foreign code gets a struct for a value of `t`: an enum such as `Option`
(`Kernel.isTagged`) that is not itself one pointer that may be null
(`foreign.result`). -/
def isCStruct (t : RTy) : Except String Bool := do
  let .named n .. := t | pure false
  if !(P.enums.any fun e => e.name == n && Kernel.isTagged e) then return false
  let isPointer : Kernel.Ty → Bool
    | .ptr _ | .externFn .. => true
    | .named n .. => P.structs.any fun s =>
        s.name == n && (Kernel.ownsForeign s || Kernel.ownsObject P s)
    | _ => false
  match ← enumVariants P t.toTy with
  | [(_, []), (_, [held])] | [(_, [held]), (_, [])] => pure (!isPointer held)
  | [_, _] => pure true
  | _ => pure false

/-- The payloads that C sees, each with the name of its variant: all but `()`. -/
def cPayloads (t : RTy) : Except String (List (String × RTy)) := do
  let mut out := []
  for (v, ts) in ← enumVariants P t.toTy do
    for held in ts do
      let held ← rty P held
      if held.isRuntime && held != .tuple [] then out := out ++ [(v, held)]
  pure out

/-- The type in which C sees a payload. -/
def cSeen (held : RTy) : Except String RTy := do
  pure (if ← isCStruct P held then .cResult held else held)

/-- Foreign code calls a function that converts the result of one of this
signature. -/
def convertsResult (sig : FnSig KTm KTy) : Except String Bool := do
  match sig.ret with
  | .owned t => if sig.cAbi then isCStruct P (← rty P t) else pure false
  | _ => pure false

/-- What the name of the function that foreign code calls has behind the name
of the function that it calls (`Kind.cResult`). -/
def cResultSuffix : String := "<result>"

/-- The name of every call through a pointer to foreign code
(`Kind.foreignCall`); `$` keeps it apart from source names, and its type
argument tells the instances apart. -/
def foreignCallName : String := "$call"

def runtimePosition (rts : List RTy) (i : Nat) : Nat :=
  (rts.take i).countP RTy.isRuntime

def tupleIndex (f : String) : Except String Nat :=
  match componentOf f with
  | some i => pure i
  | none => throw (unsupported "a tuple component that is not a number")

/-- The name of every drop glue instance; its type argument tells the
instances apart. -/
def glueName : String := "$drop"

/-- A value of the closed type `t` has something to do at its end: it has
run-time content and is not plain (`core.ctx.drop`). -/
def cleanup (t : Kernel.Ty) : FxM Bool := do
  pure ((← rtyM P t).isRuntime && !isPlain P t)

/-- The instance of the drop glue of the closed type `t`. -/
def glue (t : Kernel.Ty) : FxM String := do
  let key ← liftM (closedName P glueName [t])
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    set { fx with callees := fx.callees.push { name := glueName, types := [t], key, kind := .glue } }
  pure key

/-- The function of the `Drop` implementation of a struct or enum type,
with the type's arguments (`core.check.drop-def`). -/
def dropFn : Kernel.Ty → Option (String × List Kernel.Ty × List Kernel.Ev)
  | .named n ts _ es => do
    let (f, ps) ← ((P.structs.find? (·.name == n)).bind fun d => d.drop.map (·, d.typeParams)) <|>
      ((P.enums.find? (·.name == n)).bind fun d => d.drop.map (·, d.typeParams))
    return (f, ts, Kernel.dropEvidence ps ts es (← P.fnSig f))
  | _ => none

/-- A signature's parameters and result (`closeSig`) with the evidence `evs`
for the bounds of the type parameters `params` that `types` replaces, by which its associated types
close (`core.check.evidence`). -/
def closeSigEv (sig : FnSig KTm KTy) (params : List Kernel.TyParam) (types : List (String × Kernel.Ty))
    (evs : List (String × List Kernel.Ev)) (scope : List Kernel.TyParam := []) :
    List (String × Mode × Kernel.Ty) × Result KTm KTy :=
  let c := fun (t : Kernel.Ty) => normTy { P with scope } (P.substTyEv types [] evs params t)
  (sig.params.map fun (x, m, t) => (x, m, c t),
   match sig.ret with
   | .owned t => .owned (c t)
   | .places cs => .places (cs.map fun (m, t) => (m, c t)))

/-- A type without parts lends and gives nothing (`perm.tuple.parts`). -/
partial def partless : Kernel.Ty → Bool
  | .tuple ts .. => ts.all partless
  | _ => false

/-- What a type's own `drop`, which `dropFn` names, borrows besides the value,
if it borrows no permission and gives none, so that a value goes without a
call in the source (`values.drop.discard`); none for any other `drop`. -/
def dropsFreely (f : String) (args : List Kernel.Ty) (es : List Kernel.Ev)
    (scope : List Kernel.TyParam := []) : Option (List (Mode × Kernel.Ty)) := do
  let sig ← P.fnSig f
  let s ← (bindTypes' sig.typeParams args).toOption
  let (params, ret) := closeSigEv P sig sig.typeParams s (evidenceFor sig.typeParams es) scope
  let .owned R := ret | none
  let lent := (params.drop 1).map (·.2)
  guard (partless R && lent.all (partless ·.2))
  return lent

/-- `f(&mut q)` into a fresh unit local. -/
def glueCall (f : String) (q : IPlace) : FxM IStmt := do
  let u ← newLocal s!"$u{(← get).locals.size}" (.tuple [])
  pure (.assign ⟨u, []⟩ (.call f [.mutable q]))

/-- The glue of each of the parts `ts` of the value at `p` that has
cleanup, with the projection of each part's runtime position. -/
def glueParts (p : IPlace) (ts : List Kernel.Ty) (proj : Nat → Proj) :
    FxM (List (String × IPlace)) := do
  let rts ← ts.mapM (rtyM P)
  let mut out := []
  for (u, i) in ts.zipIdx do
    if ← cleanup P u then
      let g ← glue P u
      out := out ++ [(g, { p with path := p.path ++ [proj (runtimePosition rts i)] })]
  pure out

/-- Visit each array element in order without unrolling the array. -/
def arrayLoop (n : Nat) (step : Nat → FxM IStmt) : FxM IStmt := do
  let i ← temp (← wordR)
  let done ← temp .bool
  let fx ← get
  let label := fx.nextLabel
  set { fx with nextLabel := label + 1 }
  let work ← step i
  -- `i < n`, so `i + 1` fits.
  let body := IStmt.block [.assign ⟨done, []⟩ (.prim .eq .checked (.read ⟨i, []⟩) (← wordC n)),
    .ite (.read ⟨done, []⟩) (.brk label) (.block []), work,
    .assign ⟨i, []⟩ (.prim .add .proved (.read ⟨i, []⟩) (← wordC 1))]
  return .block [.assign ⟨i, []⟩ (.use (← wordC 0)), .loop label body]

/-- The glue's work on the value at `p`, of the closed type `t` that has
cleanup and no `Drop` implementation (`dropOwn` else; the compiler's
`Fx::glue_body`): the glue of each field or element that has cleanup, in
order; for an enum, that of the fields of the variant it holds. -/
def glueBody (p : IPlace) (t : Kernel.Ty) : FxM IStmt := do
  if let .array elem len := t then
    -- Each element's glue, first to last, in a loop over the index.
    let .lit n := len | throw (EraseError.of (unsupported "an unsubstituted const parameter"))
    let g ← glue P elem
    return ← arrayLoop n fun i =>
      glueCall g { p with path := p.path ++ [.element (.local i)] }
  let calls ← match t with
    | .tuple ts .. => glueParts P p ts .field
    | .any _ _ body => glueParts P p [body] .field
    | .named n _ _ _ =>
      if P.structs.any (·.name == n) then
        glueParts P p ((← liftM (structFields P t)).map (·.2)) .field
      else
        let mut arms := []
        for ((_, ts), vi) in (← liftM (enumVariants P t)).zipIdx do
          let inner ← glueParts P p ts (Proj.payload vi)
          let stmts ← inner.mapM fun (g, q) => glueCall g q
          arms := arms ++ [(vi, IStmt.block stmts)]
        return .casePlace p arms
    | _ => throw (EraseError.of (unsupported "the drop of a value of this type"))
  pure (.block (← calls.mapM fun (g, q) => glueCall g q))

end

/-! ## Shared bodies: witnesses and layouts (the compiler's `body/shared.rs`)

A type is *dynamic* when it mentions a type parameter of the shared body.
The shared ABI of a generic function takes, before its own parameters, a
size and an alignment (`u64`) per type parameter and a member-table
pointer per bound, in declaration order; a parameter of dynamic type comes
as a byte pointer, and a dynamic result goes through a byte pointer passed
last. In the body each dynamic local is a slot made on entry, and each
dynamic place is a local holding its address. Sizes, alignments and
offsets are computed on entry by the backends' layout rule
(`CoreSpec.Layout`) as IR arithmetic. -/

section
variable (P : Kernel.Program)

mutual

/-- A key for a type, up to its indices (which do not change a layout). A
logical type has one key: the evidence a type carries tells apart those at
which it behaves differently. -/
partial def tyKey : Kernel.Ty → String
  | .int w s _ => s!"int {w} {s}"
  | .bool => "bool"
  | .char => "char"
  | .float w => s!"float {w}"
  | .ptr t => s!"ptr ({tyKey t})"
  | .static t => s!"static ({tyKey t})"
  | .array t n => s!"array ({tyKey t}) {tyKey (.const n)}"
  | .const (.lit n) => s!"{n}"
  | .const (.param n) => n
  | .slice t => s!"slice ({tyKey t})"
  | .str => "str"
  | .tuple ts .. => "tuple (" ++ ", ".intercalate (ts.map tyKey) ++ ")"
  | .named n ts _ es =>
    s!"named {n} (" ++ ", ".intercalate (ts.map tyKey) ++ ") (" ++ ", ".intercalate (es.map evKey) ++ ")"
  | .fnPtr _ ps r => "fn (" ++ ", ".intercalate (ps.map tyKey) ++ s!") {tyKey r}"
  | .externFn _ ps r => "extern (" ++ ", ".intercalate (ps.map tyKey) ++ s!") {tyKey r}"
  | .assoc I n ts _ _ => s!"assoc {I} {n} (" ++ ", ".intercalate (ts.map tyKey) ++ ")"
  | .never => "never"
  | .param n => s!"param {n}"
  | .logical .. => "logical"
  | .any bs ls body =>
    let b := bs.map fun (bounds, m) => s!"{m.maybeLinear}{if m.maybeLocal then " local" else ""} (" ++ ", ".intercalate (bounds.map fun (I, as, eqs) =>
      I ++ " (" ++ ", ".intercalate (as.map tyKey ++ eqs.map fun (n,t) => n ++ " = " ++ tyKey t) ++ ")") ++ ")"
    s!"any ({", ".intercalate b}) {ls.length} ({tyKey body})"

/-- A key for evidence, up to indices. -/
partial def evKey : Kernel.Ev → String
  | .impl n ts _ rs =>
    s!"impl {n} (" ++ ", ".intercalate (ts.map tyKey) ++ ") (" ++ ", ".intercalate (rs.map evKey) ++ ")"
  | .bound t k via => s!"bound ({tyKey t}) {k} {via}"

end

def bytePtr : RTy := .ptr (.int 8 false)

def traitDecl (I : String) : Except String Kernel.TraitDecl :=
  match P.traits.find? (·.name == I) with
  | some d => pure d
  | none => throw (unsupported "a trait the program does not declare")

def boundTables (p : Kernel.TyParam) : List String :=
  (boundRefs P p).map (·.trait)

/-- The bound `b` with the type parameters `params` replaced as `s` says, by
the evidence `evs` for their bounds, in its arguments, each closed as a value
type is (`closeTy`): an associated type among them is the one that evidence
gives, or that a bound of `scope` fixes. -/
def boundAt (b : Kernel.Bound) (params : List Kernel.TyParam) (s : List (String × Kernel.Ty))
    (evs : List (String × List Kernel.Ev)) (scope : List Kernel.TyParam := []) : Kernel.Bound :=
  let c := fun (t : Kernel.Ty) => normTy { P with scope } (P.substTyEv s [] evs params t)
  { trait := b.trait, args := b.args.map c, bindings := b.bindings.map fun (n, t) => (n, c t) }

/-- The evidence for the bound `b` that the type parameter `p` brings
(`boundRefs`), from `es`, the evidence for its declared bounds: along the
first path of supertraits to it (`core.check.evidence`). -/
def broughtEv (p : Kernel.TyParam) (es : List Kernel.Ev) (b : Kernel.Bound) : Option Kernel.Ev :=
  P.broughtEv p es fun c => c.trait == b.trait && c.args.map (normTy P) == b.args

/-- Whether a place of this type, or of a part of this tuple of places, is held
as a descriptor. -/
partial def hasDescriptor (t : Kernel.Ty) : Bool :=
  match t with
  | .tuple ts .. => ts.any hasDescriptor
  | t => match descriptor P t with
    | .ok has => has
    | .error _ => true

/-- Whether a shared body can have `types` for `params`, whose bounds they meet
by `evidence` (the compiler's `Cx::fits_shared`). It holds a place of its
parameter's type, or of an associated type of one, as one address, so a type
whose places have a descriptor is not given to one. -/
def fitsShared (params : List Kernel.TyParam) (types : List Kernel.Ty)
    (evidence : List Kernel.Ev) : Bool :=
  if types.any (hasDescriptor P) then false
  else match bindTypes' params types with
    | .error _ => false
    | .ok s =>
      let evs := evidenceFor params evidence
      (params.zip types).all fun (p, t) => (boundRefs P p).all fun b =>
        match traitDecl P b.trait with
        | .error _ => false
        | .ok d =>
          let e := broughtEv P p ((evs.lookup p.name).getD []) b
          let b := boundAt P b params s evs
          d.maybeLinearAssocs.all fun a =>
            !hasDescriptor P (normTy P (.assoc b.trait a (t :: b.args) [] e.toList))

/-- The type is a `Merged` (`core.check.merged`). -/
def isMerged : Kernel.Ty → Bool
  | .named n .. => (P.structs.find? (·.name == n)).any (·.merged)
  | _ => false

/-- A function of the signature borrows a `Merged` at some type arguments. -/
def borrowsMerged (sig : FnSig KTm KTy) : Bool :=
  let P := { P with lentAsTuple := false, scope := sig.typeParams }
  sig.params.any fun (_, mode, t) => mode != .val && anyComponent (isMerged P) (normTy P t)

/-- Whether a value of the type has a cell in it (`cell.holds`), not behind a
pointer (the compiler's `Cx::holds_cell`). A static's place counts as one. -/
partial def holdsCell (t : Kernel.Ty) : Bool :=
  match t with
  | .tuple ts .. => ts.any holdsCell
  | .array u _ => holdsCell u
  | .named n .. =>
    if P.structs.any (·.name == n) then
      (cellOf P t).isSome || (staticMutOf P t).isSome ||
        ((structFields P t).toOption.getD []).any (holdsCell ·.2)
    else ((enumVariants P t).toOption.getD []).any (·.2.any holdsCell)
  | _ => false

/-- Whether an instance borrows a tuple of places that its caller may hold
apart (the compiler's `Cx::lends_apart`): a `Merged`, what an implementation
says that a member borrows (`gen.trait.perm.modes`), or a tuple with a cell in
it, which is never at two places. A shared body takes the
address of one tuple, and copying the places into one would make two places of
each. `outer` binds the parameters of the trait of a trait's member. -/
def lendsApart (sig : FnSig KTm KTy) (types : List Kernel.Ty) (evidence : List Kernel.Ev)
    (outer : List (String × Kernel.Ty) := []) : Bool :=
  match bindTypes' sig.typeParams types with
  | .error _ => false
  | .ok own =>
    let s := outer ++ own
    let at' (P : Kernel.Program) := (closeSigEv P sig sig.typeParams s (evidenceFor sig.typeParams evidence)).1
    let parts := (sig.params.zip (at' P)).any fun ((_, mode, t), (_, _, u)) =>
      mode != .val && match u with
        | .tuple ts .. =>
          (mentionsParam t || t matches .assoc ..) && holdsCell P u ||
            t matches .assoc .. && ts.any fun t => (rty P t).toOption.any (·.isRuntime)
        | _ => false
    parts || (at' { P with lentAsTuple := false }).any (anyComponent (isMerged P) ·.2.2)

/-- Whether calls of the function `name` at `types` run its one shared body
(the compiler's `Cx::shares`). A call passes that body what it needs to know
of the type arguments, so it is another call than one of a specialized
instance. A function without type parameters has no shared body, and a
primitive operation no body, which the `drop` of a type that is `Discard` is
too. An implementation's function also has the type
parameters of its member, which a member table does not fix. -/
def sharesBody (policy : Specialization) (forced : List String)
    (name : String) (types : List Kernel.Ty) (evidence : List Kernel.Ev) : Bool :=
  match runtimeSig P name with
  | some sig => !sig.typeParams.isEmpty && sig.intrinsic.isNone && name != Kernel.discardDropName &&
      policy.shares P forced name &&
      fitsShared P (sig.typeParams.take types.length) types evidence &&
      !lendsApart P sig types evidence
  | none => false

/-- The types a trait's `Self` and parameters take at a member table's or a
member call's receiver and arguments, `ts` (receiver first). -/
def traitSubst (I : String) (ts : List Kernel.Ty) : Except String (List (String × Kernel.Ty)) := do
  let d ← traitDecl P I
  if ts.length != 1 + d.params.length then
    throw (unsupported "a trait at the wrong number of arguments")
  pure (("Self" :: d.params).zip ts)

/-- The function a member call of `I` at the concrete `args` (receiver
first) runs, and its type arguments, given the call's own `types`
(`core.check.trait`). The implementation's function takes the
implementation's parameters, as they are at the receiver and arguments,
first; a member the implementation names no function for is the trait's
default, which takes the receiver and the trait's arguments first. -/
def memberFn (I : String) (args : List Kernel.Ty) (m : String) (types : List Kernel.Ty)
    (evs : List Kernel.Ev) : Except String (String × List Kernel.Ty × List Kernel.Ev) := do
  let _ :: _ := args | throw (unsupported "a member call with no receiver")
  -- the implementation the receiver's evidence names: nothing is selected
  -- (`core.check.evidence`)
  let e :: _ := evs | throw (unsupported "a member call without its receiver's evidence")
  let .impl name ps _ reqs := e
    | throw (unsupported "a member call whose receiver's evidence names no implementation")
  let some i := P.implNamed name | throw (unsupported s!"no implementation {name}")
  match i.members.lookup m with
  | some g => pure (g, ps.map (normTy P) ++ types, reqs ++ (← traitDecl P I).ownEv m evs)
  | none =>
    let some g := (← traitDecl P I).defaults.lookup m
      | throw (unsupported "a member its implementation does not name")
    pure (g, args ++ types, evs)

/-- The runtime members of a trait, in declaration order: the first entries
of its member table. -/
def runtimeMembers (I : String) : Except String (List (String × FnSig KTm KTy)) := do
  pure ((← traitDecl P I).members.filter fun (_, s) => !s.erased)

/-- The runtime type of a parameter or result in the shared ABI. -/
def abiRty (t : Kernel.Ty) : Except String RTy :=
  if mentionsParam t then pure bytePtr else rty P t

/-- The function-pointer type of an entry of a member table of `I`: the
table, then the shared ABI of the member's signature, its receiver `Self`
the one dynamic type. -/
def thunkAbi (I : String) (sig : FnSig KTm KTy) : Except String RTy := do
  let mut ps := [(IMode.value, RTy.ptr (.table I))]
  -- A generic member's entry takes its own type parameters as a shared body
  -- does: their records, then their bounds' member tables.
  ps := ps ++ sig.typeParams.map fun _ => (IMode.value, bytePtr)
  for p in sig.typeParams do
    for b in boundTables P p do
      ps := ps ++ [(IMode.value, .ptr (.table b))]
  for (_, m, t) in sig.params do
    let rt ← abiRty P t
    if !rt.isRuntime then continue
    ps := ps ++ [(if mentionsParam t then IMode.value else IMode.ofMode m, rt)]
  let .owned ty := sig.ret | throw (unsupported "a trait member that returns places, through a bound")
  if mentionsParam ty then pure (.fnPtr (ps ++ [(.value, bytePtr)]) (.tuple []))
  else pure (.fnPtr ps (← rty P ty))

/-- The deepest type argument that a declared type may take, and the most
types one may be made of. A struct that holds itself at ever larger types has
no end. The type checker rejects it (`gen.recursion`), but Core does not, so
erasure stops here. The depth alone is no bound: `(T, T)` doubles a type and
nests it only once more. -/
def argumentDepth : Nat := 128
def argumentSize : Nat := 65536

/-- What is left of `size` after taking the types that `t` is made of, or
nothing when `t` nests deeper than `depth` or is made of more. -/
def takeType : (depth size : Nat) → Kernel.Ty → Option Nat
  | 0, _, _ | _, 0, _ => none
  | d + 1, n + 1, t =>
    let parts := match t with
      | .ptr t | .static t | .array t _ | .slice t | .any _ _ t => [t]
      | .tuple ts .. | .named _ ts _ _ | .assoc _ _ ts _ _ => ts
      | .fnPtr _ ps r | .externFn _ ps r => r :: ps
      | _ => []
    parts.foldlM (takeType d) n

/-- Whether a type argument is over either limit. -/
def tooLarge (args : List Kernel.Ty) : Bool :=
  args.any fun t => (takeType argumentDepth argumentSize t).isNone

/-- The error of a program with a declared type at ever larger types. -/
def everLarger (what : String) : String :=
  s!"{what}, so it cannot be compiled once per type"

/-- Whether a type is made of a struct declared with a number that is no
alignment, or points to one, `seen` the types it is in. -/
partial def misaligned (t : Kernel.Ty) (seen : List Kernel.Ty := []) : Bool :=
  let t := normTy P t
  let made := fun ts => ts.any (misaligned · (t :: seen))
  match t with
  | .ptr t | .static t | .array t _ | .slice t | .any _ _ t => made [t]
  | .tuple ts .. => made ts
  | .fnPtr _ ps r | .externFn _ ps r => made (r :: ps)
  | .named _ args _ _ =>
    !seen.contains t && !tooLarge args &&
      ((P.alignNumber t).any (!Kernel.isAlignment ·) || made args ||
        made (((structFields P t).toOption.getD []).map (·.2)) ||
        made (((enumVariants P t).toOption.getD []).flatMap (·.2)))
  | _ => false

/-- A shared call passes a drop entry for each dynamic argument. Array
cleanup is available at concrete types only. Follow the same children as
`record` when passing a nested type. -/
partial def needsArrayDrop (t : Kernel.Ty) : Bool :=
  match t with
  | .array .. => mentionsParam t && !isPlain P t
  | .tuple ts .. | .named _ ts .. => ts.any needsArrayDrop
  | _ => false

/-- Whether the call `f`, in the body of a generic function whose type
parameters are not known, needs what that function's shared body cannot
give it: the member table of a bound at a type that is not a type parameter
but mentions one (a shared body has static tables for concrete types and
its caller's for its type parameters), the shared body of a function in
`forced`, at type arguments that mention a type parameter, or a member
through a table that borrows places which can't become one tuple
(`lendsApart`). -/
def needsSpecializing (forced : List String) (f : Target KTm KTy) : Bool :=
  let types := f.types.map (normTy P)
  -- the function called, its type arguments, and its type parameters with
  -- the substitution and the evidence its bounds are read under
  let called : Option (Option String × List Kernel.Ty × List Kernel.TyParam ×
      List (String × Kernel.Ty) × List (String × List Kernel.Ev) × Bool) :=
    match f.callee with
    | .fn g => do
      let sig ← runtimeSig P g
      let s ← (bindTypes' sig.typeParams types).toOption
      pure (some g, types, sig.typeParams, s, evidenceFor sig.typeParams f.evidence, false)
    | .member I args m _ =>
      let args := args.map (normTy P)
      match args.head? with
      | some (.param _) => do
        -- through the receiver's table: the member's own type parameters
        let (_, msig) ← ((runtimeMembers P I).toOption.getD []).find? (·.1 == m)
        let own ← (bindTypes' msig.typeParams types).toOption
        let s ← (traitSubst P I args).toOption
        let evs := f.ownEvidence msig.typeParams
        -- the table's entry takes the address of one tuple
        pure (none, types, msig.typeParams, s ++ own, evidenceFor msig.typeParams evs,
          lendsApart P msig types evs s)
      | _ => do
        let (g, ts, es) ← (memberFn P I args m types f.evidence).toOption
        let sig ← runtimeSig P g
        let s ← (bindTypes' sig.typeParams ts).toOption
        pure (some g, ts, sig.typeParams, s, evidenceFor sig.typeParams es, false)
  (match f.callee with
    | .member _ args .. => (args.head? matches some (.param _)) && (f.evidence.head? matches some (.impl ..))
    | _ => false) ||
  match called with
  | none => false
  | some (g, ts, params, s, evs, apart) =>
    let dynamic := ts.any mentionsParam
    let throughTable := g.isNone
    -- an atomic step is one machine operation at a known type and order
    let atomic := g.any fun g => (runtimeSig P g).any (·.intrinsic matches some (.atomic _))
    apart ||
    (dynamic && (atomic || g.any forced.contains || ts.any (·.unsized) || ts.any (needsArrayDrop P))) ||
    ((dynamic || throughTable) && (params.zip ts).any fun (p, u) =>
      (boundRefs P p).any fun b =>
        if u matches .param _ then
          broughtEv P p ((evs.lookup p.name).getD []) b matches some (.impl ..)
        else mentionsParam u || (boundAt P b params s evs).args.any mentionsParam)

/-- The functions of the `Drop` implementations that ending a value of type
`t` calls: its type's own, or else those of its parts (`glueDyn`). -/
partial def dropTargets (t : Kernel.Ty) : List (Target KTm KTy) :=
  let t := normTy P t
  if isPlain P t then [] else
  match dropFn P t, t with
  | some (f, types, evidence), _ =>
    -- a `drop` that asks or gives runs only where it is called
    if (dropsFreely P f types evidence).isSome then [{ callee := .fn f, types, evidence }] else []
  | none, .array u _ | none, .any _ _ u => dropTargets u
  | none, .tuple ts .. => ts.flatMap dropTargets
  | none, .named .. =>
    ((structFields P t).toOption.getD []).flatMap (dropTargets ·.2) ++
      ((enumVariants P t).toOption.getD []).flatMap fun v => v.2.flatMap dropTargets
  | none, _ => []

def viewElement : Kernel.Ty → Option Kernel.Ty
  | .slice t => some t
  | .str => some (.int 8 false false)
  | _ => none

-- A place with a descriptor is returned as the descriptor, including when it
-- is the only result. The shared byte-pointer ABI cannot represent it.
def returnsDescriptor : Result KTm KTy → Bool
  | .places cs => cs.any fun e => match descriptor P e.2 with
    | .ok d => d
    | .error _ => true
  | _ => false

-- The shared table ABI has entries only for members with owned results.
def hasAccessorTable (sig : FnSig KTm KTy) : Bool :=
  sig.typeParams.any fun p => (boundTables P p).any fun family =>
    match runtimeMembers P family with
    | .ok members => members.any fun m => (m.2.ret matches .places _)
    | .error _ => false

/-- The statements of a body, each with all that follow it. -/
partial def statements (s : Stmt KTm KTy) : List (Stmt KTm KTy) :=
  s :: match s with
  | .var _ _ s | .assign _ _ s | .letE _ _ _ s | .bind _ _ s | .holdCall _ _ _ _ _ _ s
  | .enter _ _ _ _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s
  | .selectVal _ _ _ _ _ s | .endE _ s | .clear _ s | .hold _ _ _ _ s | .release _ _ s
  | .openAny _ _ _ _ s | .address _ _ _ s | .asm _ _ _ s | .endAsm _ s => statements s
  | .labels ls s => (ls.flatMap fun l => statements l.2) ++ statements s
  | .branch _ _ a s => statements a ++ statements s
  | .goto _ a => statements a
  | .case _ _ arms => arms.flatMap fun a => statements a.2.2
  | .casePlace _ _ _ arms => arms.flatMap fun a => statements a.2
  | .join _ _ _ b s | .loop _ _ _ _ _ _ b s => statements b ++ statements s
  | .jump .. | .continue .. | .break .. | .ret .. | .retPlaces .. | .absurd .. => []

/-- The local that a place is in, if it is in one. -/
def placeLocal : Place KTm KTy → Option String
  | .loc x => some x
  | .stat _ => none
  | .field p _ | .elem p _ _ | .elemAt p _ _ | .range p _ _ _ | .fixed p _ _ | .payload p _
  | .anyPayload p => placeLocal p

/-- Whether the body calls a pointer that is, or lies in, a local whose type
mentions a type parameter. What the pointer points to takes its arguments as
their own types say, and a shared body knows only an address for them. -/
def callsDynamicPointer (sig : FnSig KTm KTy) (body : Stmt KTm KTy) : Bool :=
  let ss := statements body
  let types := sig.params.map (fun (x, _, t) => (x, t)) ++
    ss.filterMap fun | .var x t _ => some (x, t) | _ => none
  ss.any fun
    | .assign _ (.callPtr (.copy p) _) _ | .assign _ (.callPtr (.move p) _) _ =>
      (placeLocal p).any fun x =>
        let types := types.filter (·.1 == x)
        -- the type of a borrowed place is not written
        types.isEmpty || types.any (mentionsParam ·.2)
    | _ => false

def isInstruction (f : Target KTm KTy) : Bool :=
  match f.callee with
  | .fn g => (P.fns.lookup g).any (·.instruction.isSome)
  | _ => false

/-- The type parameters `t`'s declaration gives its arguments, with their
bounds: a struct's or an enum's; none for a tuple. -/
def declParams (t : Kernel.Ty) : List Kernel.TyParam :=
  match t with
  | .named n _ _ _ =>
    match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
    | some d, _ => d.typeParams
    | none, some d => d.typeParams
    | none, none => []
  | _ => []

/-- A constructor record supplies the tables its shared drop glue
will read. A named implementation requires its own table. -/
def needsRecordTable (t : Kernel.Ty) : Bool :=
  anyComponent (fun part => match part with
    | .named _ ts _ es =>
      !es.isEmpty && ts.any mentionsParam && Id.run do
        let ps := declParams P part
        let evs := evidenceFor ps es
        let some s := (bindTypes' ps ts).toOption | return false
        return (ps.zip ts).any fun (p, u) => (boundRefs P p).any fun b =>
          if u matches .param _ then
            broughtEv P p ((evs.lookup p.name).getD []) b matches some (.impl ..)
          else mentionsParam u || (boundAt P b ps s evs).args.any mentionsParam
    | _ => false) t

/-- A Closed type parameter requires specialization in every profile
(`gen.any.compile`), and so does a const parameter: a shared body is not
given its value. A C-ABI function is specialized always. What a type's `drop` asks and gives is known only at the
type, so a function that ends values of any type is specialized too. A
declaration without a body has only its declared
ABI, so there is no shared definition to call. A body that writes a type
which is refused (`rty`) is specialized too, since a shared one need not
lay it out, and so is one with asm code, whose lines name places at offsets
that a shared body would compute, and one that calls a pointer of a type it
does not know (`callsDynamicPointer`). Intrinsics lower directly.
Propagate these constraints and missing member tables to a fixed point
along calls that would need the callee's shared body, those that ending a
value of a type the function writes makes included. -/
partial def forcedSpecialize : List String :=
  let generic := P.bodies.filterMap fun (n, b) => do
    let sig ← runtimeSig P n
    guard !sig.typeParams.isEmpty
    pure (n, bodyTargets b ++ (sigTys sig ++ stmtTys b).flatMap (dropTargets P))
  let rec go (forced : List String) : List String :=
    let more := generic.filterMap fun (n, targets) =>
      if !forced.contains n && targets.any (needsSpecializing P forced) then some n else none
    if more.isEmpty then forced else go (forced ++ more)
  let required := P.fns.filterMap fun (n, sig) =>
    -- A size and an alignment do not determine a type. Propagate
    -- specialization to callers with open arguments to same_type.
    if sig.intrinsic matches some (.mem .sameType) | some (.mem .coerceRef) | some (.mem .coerceMut)
    then some n
    else if sig.erased || sig.intrinsic.isSome || sig.typeParams.isEmpty then none
    -- foreign code gives no witnesses (`foreign.callback.generic`)
    else if sig.cAbi || sig.typeParams.any (·.bounds.any fun b => P.dropTrait.any (·.name == b.trait)) ||
        hasAccessorTable P sig || returnsDescriptor P sig.ret ||
        sig.typeParams.any (·.byteExtent) ||
        sig.typeParams.any (fun p => p.const || sig.closed.contains p.name) then some n
    else match P.bodies.lookup n with
      | none => some n
      | some b =>
        if (sigTys sig ++ stmtTys b).any (fun t => misaligned P t || needsRecordTable P t) || (bodyTargets b).any (isInstruction P)
            || callsDynamicPointer sig b then some n
        else none
  go required

/-- The structs and enums of the program, as they are first met. -/
structure Reg where
  structs : List (String × List (String × IType)) := []
  enums : List (String × List (String × List IType)) := []
  /-- The unions among `enums`. -/
  untagged : List String := []
  /-- The types of the declared tags among `enums`. -/
  tags : List (String × IType) := []
  tagValues : List (String × List Nat) := []
  /-- The variants among `enums` with a field of a type without values. -/
  never : List (String × List Nat) := []
  /-- The declared alignments among `structs`. -/
  aligned : List (String × Nat) := []
  /-- Those among `structs` whose bytes change behind a `&`: each `StaticMut`
  and each content of a cell (`cell.holds`). -/
  shared : List String := []
  /-- The bounded numbers among `structs`. -/
  numbers : List (String × List (Nat × Option (Nat × Nat))) := []
  /-- The width of the target's `usize`. -/
  word : Nat := 64

abbrev RM := StateT Reg (Except String)

/-- The IR type of `usize` on a target whose `usize` has `w` bits: `u32` on
a 32-bit one, as every `u32` is. -/
def wordIType (w : Nat) : IType := if w == 32 then .u32 else .int w false

def needed : Option IType → RM IType
  | some t => pure t
  | none => throw (unsupported "a logical type where a value is needed")

/-- Match the shared argument convention of bindParam for indirect calls.
Unit inside a tuple occupies a component slot. -/
partial def sharedComponents (ts : List RTy) : List RTy :=
  ts.flatMap fun
    | .tuple (x :: xs) => sharedComponents (x :: xs)
    | t => [t]

mutual
/-- The IR type of a runtime type; none for a logical one. -/
partial def itype : RTy → RM (Option IType)
  | .erased => pure none
  | .int 32 false | .size 32 false => pure (some .u32)
  | .int b s | .size b s => pure (some (.int b s))
  | .bool => pure (some .bool)
  | .char => pure (some .char)
  | .float w => pure (some (.float w))
  | .never | .tuple [] .. => pure (some .unit)
  | .static e => match e with
    | .slice _ | .str => itype e
    -- a value with no run-time part has the address of no bytes
    | _ => return some (.ptr ((← itype e).getD .unit))
  | .ptr e => return some (.ptr (← needed (← itype e)))
  | .array e n => return some (.array (← needed (← itype e)) n)
  | .slice e => return some (.slice (← needed (← itype e)))
  | .str => pure (some (.slice (.int 8 false)))
  | .externFn .. => pure (some .foreignFn)
  | .fnPtr ps r => do
    let mut params := []
    for (m, p) in ps do
      match m, p with
      | .value, p => if let some t ← itype p then params := params ++ [(IMode.value, t)]
      | m, .tuple es .. => for e in (if m == .shared then sharedComponents es else es) do
          if let some t ← itype e then params := params ++ [(m, t)]
      | m, p => if let some t ← itype p then params := params ++ [(m, t)]
    let ret := (← itype r).getD .unit
    pure (some (.fnPtr params ret))
  | t@(.package payload groups) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      -- a Phantom payload has no field (`erase.phantom`): the package is
      -- its witnesses alone
      let fields := (if payload.isRuntime then [payload] else []) ++
        groups.flatMap fun g => bytePtr :: g.map (fun i => .ptr (.table i))
      -- fields keep their positions' names, the absent payload's slot `0`
      -- included, as a tuple's erased components do
      let first := if payload.isRuntime then 0 else 1
      let mut out := []
      for (e, i) in fields.zipIdx do
        out := out ++ [(toString (i + first), ← needed (← itype e))]
      setStruct name out
    pure (some (.struct name))
  | t@(.tuple ts ..) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      let mut fields := []
      for (e, i) in ts.zipIdx do
        if let some ty ← itype e then fields := fields ++ [(toString i, ty)]
      setStruct name fields
    pure (some (.struct name))
  | t@(.named n args _) => do
    -- all of an owner that runs is its pointer (`foreign.own.cross`)
    if P.structs.any fun s => s.name == n && ownsForeign s then
      if let [object] := args then return some (.ptr (← needed (← itype object)))
    let ty := t.toTy
    if let .named _ args _ _ := ty then
      if tooLarge args then throw (everLarger s!"{n} is used at ever larger types")
    let name := t.show
    if P.structs.any (·.name == n) then
      if !((← get).structs.any (·.1 == name)) then
        modify fun r => { r with structs := r.structs ++ [(name, [])] }
        if P.structs.any fun s => s.name == n && s.foreign then
          -- an object that foreign code makes has a byte that nothing reads
          -- or writes, so that its places have an address
          -- (`foreign.object.foreign`)
          setStruct name [("byte", .int 8 false)]
          return some (.struct name)
        if let some n := P.declaredAlign ty then
          modify fun r => { r with aligned := r.aligned ++ [(name, n)] }
        if (staticMutOf P ty).isSome || (cellOf P ty).isSome then
          modify fun r => { r with shared := r.shared ++ [name] }
        let fs ← liftM (structFields P ty)
        let mut fields := []
        let mut numbers := []
        for (f, ft) in fs do
          if let some t ← itype (← liftM (rty P ft)) then
            if let some spare ← liftM (boundedNumber P ty f ft) then
              numbers := numbers ++ [(fields.length, spare.map fun s => (s.first, s.last))]
            fields := fields ++ [(f, t)]
        setStruct name fields
        if !numbers.isEmpty then
          modify fun r => { r with numbers := r.numbers ++ [(name, numbers)] }
      pure (some (.struct name))
    else
      if !((← get).enums.any (·.1 == name)) then
        modify fun r => { r with enums := r.enums ++ [(name, [])] }
        if P.enums.any (fun d => d.name == n && d.union) then
          modify fun r => { r with untagged := r.untagged ++ [name] }
        if let some d := P.enums.find? (·.name == n) then
          if let some t := d.tag then
            let tag ← needed (← itype (← liftM (rty P t)))
            modify fun r => { r with tags := r.tags ++ [(name, tag)], tagValues := r.tagValues ++ [(name, d.tagValues)] }
        let vs ← liftM (enumVariants P ty)
        let mut variants := []
        for (v, payload) in vs do
          let mut fields := []
          for ft in payload do
            if let some t ← itype (← liftM (rty P ft)) then fields := fields ++ [t]
          variants := variants ++ [(v, fields)]
        let never ← liftM (((do
          let gone ← vs.zipIdx.filterM fun (v, _) => v.2.anyM (hasNever P)
          pure (gone.map (·.2))) : Except String (List Nat)))
        if !never.isEmpty then modify fun r => { r with never := r.never ++ [(name, never)] }
        modify fun r => { r with enums := r.enums.map fun e =>
          if e.1 == name then (name, variants) else e }
      pure (some (.enum name))
  | t@(.cResult of) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      let payload ← if (← liftM (cPayloads P of)).isEmpty then pure [] else
        pure [("payload", ← needed (← itype (.cPayload of)))]
      setStruct name (("tag", .int 8 false) :: payload)
    pure (some (.struct name))
  | t@(.cPayload of) => do
    let name := t.show
    if !((← get).enums.any (·.1 == name)) then
      modify fun r => { r with enums := r.enums ++ [(name, [])], untagged := r.untagged ++ [name] }
      let mut variants := []
      for (v, held) in ← liftM (cPayloads P of) do
        variants := variants ++ [(v, [← needed (← itype (← liftM (cSeen P held)))])]
      modify fun r => { r with enums := r.enums.map fun e =>
        if e.1 == name then (name, variants) else e }
    pure (some (.enum name))
  | t@(.table I) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      let mut fields := []
      for ((_, sig), i) in (← liftM (runtimeMembers P I)).zipIdx do
        fields := fields ++ [(toString i, ← needed (← itype (← liftM (thunkAbi P I sig))))]
      let drop ← needed (← itype (.fnPtr [(.value, bytePtr), (.value, bytePtr)] (.tuple [])))
      for a in (← liftM (traitDecl P I)).assocs do
        let word := wordIType (← get).word
        fields := fields ++ [(s!"{a}.size", word), (s!"{a}.align", word), (s!"{a}.drop", drop),
          (s!"{a}.at", .int 64 false), (s!"{a}.bytes", .int 64 false), (s!"{a}.first", .int 64 false),
          (s!"{a}.last", .int 64 false), (s!"{a}.never", .int 64 false), (s!"{a}.integer", .int 64 false)]
      setStruct name (fields ++ [("implementation", .ptr (.int 8 false)), ("receiver", .ptr (.int 8 false))])
    pure (some (.struct name))
  | .const _ => throw (unsupported "a const argument where a type is needed")
  | t@(.record n) => do
    let name := t.show
    if !((← get).structs.any (·.1 == name)) then
      modify fun r => { r with structs := r.structs ++ [(name, [])] }
      let drop ← needed (← itype (.fnPtr [(.value, bytePtr), (.value, bytePtr)] (.tuple [])))
      let word := wordIType (← get).word
      let mut fields := [("size", word), ("align", word), ("drop", drop)] ++
        ["at", "bytes", "first", "last", "never", "integer"].map (·, .int 64 false)
      if n > 0 then fields := fields ++ [("args", ← needed (← itype (.array bytePtr n)))]
      setStruct name fields
    pure (some (.struct name))

partial def setStruct (name : String) (fields : List (String × IType)) : RM Unit :=
  modify fun r => { r with structs := r.structs.map fun e => if e.1 == name then (name, fields) else e }
end

def sh : FxM Shared := do
  match (← get).shared with
  | some s => pure s
  | none => throw (EraseError.of "erasure: not a shared body")

def modifySh (f : Shared → Shared) : FxM Unit :=
  modify fun fx => { fx with shared := fx.shared.map f }

/-- Whether `t` is dynamic in the body being lowered. -/
def isDyn (t : Kernel.Ty) : FxM Bool := do
  let fx ← get
  if let .param n := t then
    if (fx.opened.lookup n).isSome then return true
  pure (fx.shared.isSome && mentionsParam t)

/-- A statement run on entry. -/
def entry (st : IStmt) : FxM Unit := modifySh fun s => { s with prologue := s.prologue.push st }

/-- `v`, a `usize`, in a temporary set on entry. -/
def entryU64 (v : IValue) : FxM IOperand := do
  let t ← temp (← wordR)
  entry (.assign ⟨t, []⟩ v)
  pure (.read ⟨t, []⟩)

def addE (a b : IOperand) : FxM IOperand := entryU64 (.prim .add .checked a b)

/-- `n` rounded up to a multiple of `a`, a power of two. -/
def alignUp (n a : IOperand) : FxM IOperand := do
  let up ← addE n a
  let up ← entryU64 (.prim .sub .wrapping up (← wordC 1))
  let mask ← entryU64 (.prim .sub .wrapping (← wordC 0) a)
  entryU64 (.prim .and .checked up mask)

def maxE (a b : IOperand) : FxM IOperand := do
  let t ← temp (← wordR)
  let less ← temp .bool
  entry (.assign ⟨less, []⟩ (.prim .lt .checked a b))
  entry (.ite (.read ⟨less, []⟩) (.assign ⟨t, []⟩ (.use b)) (.assign ⟨t, []⟩ (.use a)))
  pure (.read ⟨t, []⟩)

/-- `yes` where `c` holds and `no` elsewhere, set on entry. -/
def selectE (c yes no : IOperand) (rt : RTy) : FxM IOperand := do
  let t ← temp rt
  entry (.ite c (.assign ⟨t, []⟩ (.use yes)) (.assign ⟨t, []⟩ (.use no)))
  pure (.read ⟨t, []⟩)

/-- The IR type of a runtime type, kept for the program's type table. -/
def typeOf (rt : RTy) : FxM IType := do
  modify fun fx => { fx with used := fx.used.push rt }
  match (itype P rt).run' { word := (← get).word } with
  | .ok (some t) => pure t
  | .ok none => throw (EraseError.of (unsupported "a logical type where a value is needed"))
  | .error e => throw (EraseError.of e)

def layoutOf (t : Kernel.Ty) : FxM (Option DynLayout) := do
  pure (((← sh).layouts.lookup (tyKey t)))

/-- The member table of the bound `I` of the type parameter `p`, and the
position in it of the entries of its associated type `name`: its size, its
alignment, the drop entry of its record and its spare values. -/
def assocEntry (p I name : String) (args : List Kernel.Ty) : FxM (Nat × Nat) := do
  let some table := (← sh).tables.lookup (p, I, args)
    | throw (EraseError.of (unsupported "an associated type through a bound not declared"))
  let members ← liftM (runtimeMembers P I)
  let d ← liftM (traitDecl P I)
  let some i := d.assocs.findIdx? (· == name)
    | throw (EraseError.of (unsupported "an associated type its trait does not declare"))
  pure (table, members.length + recordWords * i)

/-- The value at `p`, of runtime type `rt`, read into a temporary on entry. -/
def entryRead (p : IPlace) (rt : RTy) : FxM IOperand := do
  let t ← temp rt
  entry (.assign ⟨t, []⟩ (.use (.read p)))
  pure (.read ⟨t, []⟩)

/-- The type record at the byte pointer `r`: its place's path. -/
def entryRecord (r : IOperand) : FxM Nat := do
  let rp ← temp (.ptr (.record 0))
  let it ← typeOf P (.ptr (.record 0))
  entry (.assign ⟨rp, []⟩ (.pointerCast r it))
  pure rp

/-- Whether a value of the type has a runtime form, whatever its size. -/
def hasForm (t : Kernel.Ty) : FxM Bool := do
  if ← isDyn t then pure true else pure (← rtyM P t).isRuntime

/-- `v`, a pointer to a `pointee`, as a byte pointer in a temporary set on
entry. -/
def entryByteCast (v : IValue) (pointee : RTy) : FxM IOperand := do
  let p ← temp (.ptr pointee)
  entry (.assign ⟨p, []⟩ v)
  let it ← typeOf P bytePtr
  let b ← temp bytePtr
  entry (.assign ⟨b, []⟩ (.pointerCast (.read ⟨p, []⟩) it))
  pure (.read ⟨b, []⟩)

def u64C (n : Nat) : IOperand := .integer 64 false n

/-- The callee that computes the layouts of enums. -/
def enumLayoutCallee : FxM String := do
  let fx ← get
  if !(fx.callees.any (·.key == enumLayoutName)) then
    let inst : Instance := { name := enumLayoutName, types := [], key := enumLayoutName, kind := .enumLayout }
    set { fx with callees := fx.callees.push inst }
  pure enumLayoutName

/-- A `usize` as a `u64`, or the other way, on entry. -/
def entryConvert (o : IOperand) (bits : Nat) : FxM IOperand := do
  let to : RTy := .int bits false
  let v ← if (← get).word == 64 then pure (IValue.use o) else pure (IValue.convert .checked o (← typeOf P to))
  let t ← temp to
  entry (.assign ⟨t, []⟩ v)
  pure (.read ⟨t, []⟩)

/-- What `IOperand.spareOf` says of a runtime type. -/
def sparesOf (rt : RTy) : FxM (List IOperand) := do
  let it ← typeOf P rt
  pure ((List.range 5).map (.spareOf it))

/-- The words of a part of the table that `enumLayout` gets: the size, the
alignment, and what `IOperand.spareOf` says. -/
def partWords : Nat := 7

/-- The words in front of the fields of a variant: how many there are, its size,
its alignment, where it starts, and from `numberWord` on its number, in 16 bytes,
with the number of bytes to store. -/
def headerWords : Nat := 7
def numberWord : Nat := 4
def numberBytesWord : Nat := 6

/-- Each word of the result. The first are a part, which is the enum. -/
def atWord : Nat := 7
/-- How many bytes the number has, or 0. -/
def bytesWord : Nat := 8
/-- The ones of a number of that many bytes, and at most 64. -/
def maskWord : Nat := 9
/-- The number `firstWord` is of the variant `fromWord`, and the `countWord`
numbers from there on are of the variants in order. Any other is of the variant
`heldWord`. -/
def firstWord : Nat := 10
def fromWord : Nat := 11
def countWord : Nat := 12
def heldWord : Nat := 13
def resultWords : Nat := 14

/-- Which integer type `t` is (`integerOf`), read from its record where that is
known only at run time. -/
def integerWord (t : Kernel.Ty) : FxM IOperand := do
  if !(← isDyn t) then
    if t matches .param _ | .assoc .. then
      throw (EraseError.of (unsupported "which integer type a type parameter is"))
    return u64C (integerOf t)
  match t with
  | .param n => do
    let some r := (← sh).records.lookup n
      | throw (EraseError.of (unsupported "a type parameter of another function"))
    let rp ← entryRecord P (.read ⟨r, []⟩)
    entryRead ⟨rp, [.deref, .field 8]⟩ (.int 64 false)
  | .assoc I name (.param p :: args) _ _ => do
    let (table, off) ← assocEntry P p I name args
    entryRead ⟨table, [.deref, .field (off + 8)]⟩ (.int 64 false)
  | .assoc .. => throw (EraseError.of (unsupported "an associated type of a generic type"))
  | _ => pure (u64C (integerOf t))

mutual
/-- What `IOperand.spareOf` says of a type. -/
partial def spares (t : Kernel.Ty) : FxM (List IOperand) := do
  if !(← isDyn t) then
    let rt ← rtyM P t
    if !rt.isRuntime then return noSpares
    return ← sparesOf P rt
  if let some s := (← sh).spares.lookup (tyKey t) then return s
  let s ← match t with
    | .param n => do
      let some r := (← sh).records.lookup n
        | throw (EraseError.of (unsupported "a type parameter of another function"))
      let rp ← entryRecord P (.read ⟨r, []⟩)
      [3, 4, 5, 6, 7].mapM fun i => entryRead ⟨rp, [.deref, .field i]⟩ (.int 64 false)
    | .assoc I name (.param p :: args) _ _ => do
      let (table, off) ← assocEntry P p I name args
      [3, 4, 5, 6, 7].mapM fun i => entryRead ⟨table, [.deref, .field (off + i)]⟩ (.int 64 false)
    | .assoc .. => throw (EraseError.of (unsupported "an associated type of a generic type"))
    -- the address comes first
    | .ptr _ | .static _ | .fnPtr .. | .externFn .. => sparesOf P bytePtr
    | .array elem (.lit (_ + 1)) => spares elem
    | .tuple elems .. => productSpares elems
    | .named n _ _ _ =>
      match P.structs.find? (·.name == n) with
      | some d => do
        let fields ← liftM (structFields P t)
        -- a proof of the struct bounds the number (`layout.spare.read`)
        let known ← fields.mapM fun (f, ft) => boundedSpares t f ft
        let all ← productSpares (fields.map (·.2)) known
        -- what lies in a cell gives no spare values (`cell.bytes`)
        pure (if d.cell.isSome then noSpares.take 4 ++ all.drop 4 else all)
      | none => (·.spares) <$> layout t
    | _ => pure noSpares
  modifySh fun sh => { sh with spares := sh.spares ++ [(tyKey t, s)] }
  pure s

/-- The spare values that the proofs of the struct `t` leave its field `f` of
type `ft` (`layout.spare.read`), or `none` where its type says them. Where the
type is known only at run time, its record says which integer it is. -/
partial def boundedSpares (t : Kernel.Ty) (f : String) (ft : Kernel.Ty) :
    FxM (Option (List IOperand)) := do
  let words (s : SpareValues.Spare) := [s.first, s.last].map (· % 2 ^ 64)
  if !openNumber P t f ft then
    return (← liftM (boundedNumber P t f ft)).map fun
      | some s => [u64C s.start, u64C s.bytes] ++ (words s).map u64C ++ [u64C 0]
      | none => noSpares
  -- an integer has no spare values of its own
  let own ← spares ft
  let mut rows := []
  for (u, i) in (integerTypes P.usize).zipIdx do
    if let some (some s) ← liftM (boundedNumber P t f u) then rows := rows ++ [(i + 1, words s)]
  let some (_, first) := rows.head? | return none
  let (size, _) ← witness ft
  let size ← entryConvert P size 64
  let integer ← integerWord P ft
  -- most often they are the same for each
  let tests := if rows.length == 12 && rows.all (·.2 == first) then [(.ne, 0, first)]
    else rows.map fun (i, v) => (.eq, i, v)
  let mut words := own
  for (op, i, v) in tests do
    let is ← temp .bool
    entry (.assign ⟨is, []⟩ (.prim op .checked integer (u64C i)))
    let c := IOperand.read ⟨is, []⟩
    let mut next := []
    for (new, old) in (size :: v.map u64C).zip (words.drop 1) do
      next := next ++ [← selectE c new old (.int 64 false)]
    words := words.take 1 ++ next ++ words.drop 4
  pure (some words)

/-- The same for a struct or a tuple of these fields, where `known` has what
is known of a field beside its type. -/
partial def productSpares (ts : List Kernel.Ty) (known : List (Option (List IOperand)) := []) :
    FxM (List IOperand) := do
  let all := ts.zipIdx.map fun (t, i) => (t, known[i]?.join)
  let some_ ← all.filterM fun (t, _) => hasForm P t
  match some_ with
  | [] => pure noSpares
  | [(_, some s)] => pure s
  | [(t, none)] => spares t
  | _ => (·.spares) <$> computed [some_.map (·.1)] (some_.map (·.2))

/-- The layout of an enum with these variants, by the one function that
computes them (`enumLayout`). `known` has the spare values of the fields of
the first one, where their types don't say them. -/
partial def computed (variants : List (List Kernel.Ty)) (known : List (Option (List IOperand)) := []) :
    FxM DynLayout := do
  let mut words := List.replicate resultWords (u64C 0)
  for (ts, v) in variants.zipIdx do
    let mut parts := []
    for (t, i) in ts.zipIdx do
      if !(← hasForm P t) then
        -- as large as a field without bytes, in its own place
        parts := parts ++ [u64C 0, u64C 1] ++ noSpares
        continue
      let (size, align) ← witness t
      let size ← entryConvert P size 64
      let align ← entryConvert P align 64
      let given := if v == 0 then known[i]?.join else none
      let spare ← match given with
        | some s => pure s
        | none => spares t
      parts := parts ++ [size, align] ++ spare
    words := words ++ [u64C (parts.length / partWords), u64C 0, u64C 1, u64C 0, u64C 0, u64C 0, u64C 0] ++ parts
  let rt : RTy := .array (.int 64 false) words.length
  let table ← temp rt
  entry (.assign ⟨table, []⟩ (.array words))
  let address ← entryByteCast P (.address ⟨table, []⟩) rt
  let callee ← enumLayoutCallee
  let unit ← temp (.tuple [])
  entry (.assign ⟨unit, []⟩ (.call callee [.value (u64C variants.length), .value address]))
  told ⟨table, []⟩ variants

/-- The layout of an enum with these variants, whose words are at `table`. -/
partial def told (table : IPlace) (types : List (List Kernel.Ty)) : FxM DynLayout := do
  let word (i : Nat) : IOperand := .read (table.element i)
  let narrow (i : Nat) : FxM IOperand := do entryConvert P (word i) (← get).word
  let mut starts := []
  let mut variants := []
  let mut next := resultWords
  for ts in types do
    starts := starts ++ [next]
    next := next + headerWords
    let mut fields := []
    for t in ts do
      fields := fields ++ [← if ← hasForm P t then some <$> narrow next else pure none]
      next := next + partWords
    variants := variants ++ [fields]
  let size ← narrow 0
  let align ← narrow 1
  let offset ← narrow atWord
  let bytes ← narrow bytesWord
  pure { size, align, variants, spares := [2, 3, 4, 5, 6].map word, tag := .computed table offset bytes starts }

/-- The layout of a union (`types.union`), or of an enum with a declared tag of
these bits and values: a struct of C of the tag and a union. -/
partial def cUnion (types : List (List Kernel.Ty)) (tag : Option (Nat × List Nat)) : FxM DynLayout := do
  let mut payloads := []
  for ts in types do
    payloads := payloads ++ [← tupleLayout ts]
  let mut size ← wordC 0
  let mut align ← wordC 1
  for p in payloads do
    size ← maxE size p.size
    align ← maxE align p.align
  let some (bits, values) := tag | do
    -- A union stores no tag: its payloads start at 0.
    return { size := ← alignUp size align, align, variants := payloads.map (·.fields) }
  let start ← alignUp (← wordC (bits / 8)) align
  let whole ← maxE (← wordC (P.scalarAlign.int bits)) align
  let stop ← addE start size
  let filled ← alignUp stop whole
  let variants ← payloads.mapM fun p => p.fields.mapM fun
    | some off => some <$> addE off start
    | none => pure none
  pure { size := filled, align := whole, variants, tag := .declared bits values }

/-- The size and alignment of a type: constants for a concrete one. -/
partial def witness (t : Kernel.Ty) : FxM (IOperand × IOperand) := do
  if let .param n := t then
    if let some w := (← get).opened.lookup n then
      return (.read ⟨w.layout, [.deref, .field 0]⟩, .read ⟨w.layout, [.deref, .field 1]⟩)
    match (← sh).params.lookup n with
    | some w => return w
    | none => throw (EraseError.of (unsupported "a type parameter of another function"))
  if let .assoc I name (.param p :: args) _ _ := t then
    if let some l ← layoutOf t then return (l.size, l.align)
    -- From the member table of the bound, read once on entry.
    let (table, off) ← assocEntry P p I name args
    let size ← entryU64 (.use (.read ⟨table, [.deref, .field off]⟩))
    let align ← entryU64 (.use (.read ⟨table, [.deref, .field (off + 1)]⟩))
    modifySh fun s => { s with layouts := s.layouts ++ [(tyKey t, { size, align })] }
    return (size, align)
  if ← isDyn t then
    let l ← layout t
    return (l.size, l.align)
  let rt ← rtyM P t
  if !rt.isRuntime then return (← wordC 0, ← wordC 1)
  let it ← typeOf P rt
  pure (.sizeOf it, .alignOf it)

/-- Fields in order, each at the next multiple of its alignment. -/
partial def tupleLayout (ts : List Kernel.Ty) : FxM DynLayout := do
  let mut size ← wordC 0
  let mut align ← wordC 1
  let mut fields := []
  for t in ts do
    if !(← isDyn t) then
      if !(← rtyM P t).isRuntime then
        fields := fields ++ [none]
        continue
    let (s, a) ← witness t
    let off ← alignUp size a
    fields := fields ++ [some off]
    size ← addE off s
    align ← maxE align a
  size ← alignUp size align
  pure { size, align, fields }

/-- The layout of a dynamic pointer, struct, tuple or enum, computed on entry once. -/
partial def layout (t : Kernel.Ty) : FxM DynLayout := do
  if let some l ← layoutOf t then return l
  let l ← match t with
    | .static (.slice _) => do
      let word ← typeOf P bytePtr
      pure { size := ← addE (.sizeOf word) (.sizeOf word), align := .alignOf word }
    | .ptr _ | .static _ => do
      let it ← typeOf P bytePtr
      pure { size := .sizeOf it, align := .alignOf it }
    | .tuple elems .. => tupleLayout elems
    | .named n _ _ _ =>
      if P.structs.any (·.name == n) then do
        let fs ← liftM (structFields P t)
        let l ← tupleLayout (fs.map (·.2))
        match P.declaredAlign t with
        | none => pure l
        | some n => do
          -- A struct without bytes is not aligned (`layout.repr.align`).
          let empty ← temp .bool
          entry (.assign ⟨empty, []⟩ (.prim .eq .checked l.size (← wordC 0)))
          let align ← selectE (.read ⟨empty, []⟩) l.align (← maxE l.align (← wordC n)) (← wordR)
          pure { l with size := ← alignUp l.size align, align }
      else if P.enums.any (·.name == n) then do
        let types := (← liftM (enumVariants P t)).map (·.2)
        match P.enums.find? (·.name == n) with
        | some d =>
          match d.tag with
          | some (.int w ..) => cUnion types (some (w, d.tagValues))
          | _ =>
            if d.union then cUnion types none else
            match (← sh).enums.lookup (tyKey t) with
            | some l => told ⟨l, [.deref]⟩ types
            | none => computed types
        | none => computed types
      else throw (EraseError.of (unsupported "a value of this generic type in a shared body"))
    | _ => throw (EraseError.of (unsupported "a value of this generic type in a shared body"))
  modifySh fun s => { s with layouts := s.layouts ++ [(tyKey t, l)] }
  pure l

end

/-- A slot for a dynamic local, made on entry. -/
def dynSlot (x : String) (t : Kernel.Ty) : FxM Nat := do
  let (size, align) ← witness P t
  let l ← newLocal x bytePtr
  entry (.assign ⟨l, []⟩ (.slot size align))
  pure l

/-- The shared body of a generic function, as a callee. -/
def sharedCallee (g : String) : FxM String := do
  let key := s!"{g}<shared>"
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    set { fx with callees := fx.callees.push { name := g, types := [], key, kind := .shared } }
  pure key

/-- The function that converts the result of the instance `key` of `g` for
foreign code, as a callee. -/
def cResultCallee (key g : String) (types : List Kernel.Ty) (evidence : List Kernel.Ev) :
    FxM String := do
  let key := key ++ cResultSuffix
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    let inst : Instance := { name := g, types, key, kind := .cResult, evidence }
    set { fx with callees := fx.callees.push inst }
  pure key

/-- The function that calls through a pointer of the concrete type `t`, as a
callee. -/
def foreignCallee (t : Kernel.Ty) : FxM String := do
  let key := instanceName foreignCallName [← rtyM P t]
  let fx ← get
  if !(fx.callees.any (·.key == key)) then
    let inst : Instance := { name := foreignCallName, types := [t], key, kind := .foreignCall }
    set { fx with callees := fx.callees.push inst }
  pure key

/-- The index of the static of `k` at the concrete type `t` among the
function's, added when new. -/
def addTable (k : Table) (t : Kernel.Ty) (evidence : List Kernel.Ev := []) : FxM Unit := do
  let fx ← get
  if !(fx.tables.any fun (j, u, es) => j == k && tyKey u == tyKey t && es.map evKey == evidence.map evKey) then
    set { fx with tables := fx.tables.push (k, t, evidence) }

/-- The drop entry of every record of a type with no cleanup. -/
def recordDropNoneCallee : FxM String := do
  let fx ← get
  if !(fx.callees.any (·.key == recordDropNone)) then
    let inst : Instance := { name := recordDropNone, types := [], key := recordDropNone, kind := .recordDrop }
    set { fx with callees := fx.callees.push inst }
  pure recordDropNone

/-- The type of a record's drop entry: `fn(record: *u8, value: *u8)`. -/
def recordDropAbi : RTy := .fnPtr [(.value, bytePtr), (.value, bytePtr)] (.tuple [])

/-- The name of the shared glue of the constructor of the struct, enum or
tuple type `t`, and the type with each argument a type parameter: the
constructor's own for a struct or an enum, `T0`, `T1`, .. for a tuple. A
const argument stays as it is, and is part of the name: a shared body is
not given one. -/
def openCtor (t : Kernel.Ty) : Except String (String × Kernel.Ty) :=
  match t with
  | .named n args _ _ =>
    let ps := match P.structs.find? (·.name == n), P.enums.find? (·.name == n) with
      | some d, _ => some (d.typeParams.map TyParam.name)
      | none, some d => some (d.typeParams.map TyParam.name)
      | none, none => none
    match ps with
    | some ps =>
      let consts := args.filter (·.isConst)
      let of := if consts.isEmpty then n else s!"{n}<{", ".intercalate (consts.map tyKey)}>"
      pure (s!"{sharedGlueName}<{of}>",
        .named n ((ps.zip args).map fun (p, u) => if u.isConst then u else .param p) [] [])
    | none => throw (unsupported "a named type that is not a struct or an enum")
  | .array _ (.lit n) =>
    pure (s!"{sharedGlueName}<array {n}>", .array (.param "T") (.lit n))
  | .tuple es .. =>
    pure (s!"{sharedGlueName}<tuple {es.length}>", .tuple ((List.range es.length).map fun i => .param s!"T{i}"))
  | _ => throw (unsupported "the drop of a value of this generic type")

/-- The member table of `I` at `u`, as a byte pointer made on entry: a type
parameter's from its bound; a concrete type's static. -/
def entryTable (b : Kernel.Bound) (u : Kernel.Ty) (e : Option Kernel.Ev := none) : FxM IOperand := do
  let v ← match u with
    | .param n => do
      let some l := (← sh).tables.lookup (n, b.trait, b.args)
        | throw (EraseError.of (unsupported "a bound the caller does not have"))
      pure (IValue.use (.read ⟨l, []⟩))
    | _ => do
      if (← isDyn u) || (← b.args.anyM isDyn) then
        throw (EraseError.of (unsupported "a bound at a type argument that is not a parameter"))
      addTable (.members b) u e.toList
      pure (IValue.address ⟨.static (← liftM ((Table.members b).staticName P u e.toList)), []⟩)
  entryByteCast P v (.table b.trait)

/-- The drop entry of the record of the dynamic type `t`, not a type
parameter: none for a plain type; an associated type's from its bound's
member table; for a struct, enum or tuple, the shared glue of its
constructor, which reads its arguments' records from the record. -/
def recordDropDyn (t : Kernel.Ty) : FxM IOperand := do
  if isPlain P t then return .function (← recordDropNoneCallee)
  match t with
  | .assoc I name (.param p :: args) _ _ => do
    let (table, off) ← assocEntry P p I name args
    entryRead ⟨table, [.deref, .field (off + 2)]⟩ recordDropAbi
  | .assoc .. => throw (EraseError.of (unsupported "an associated type of a generic type"))
  | .named .. | .tuple _ .. | .array .. => do
    let (name, opened) ← liftM (openCtor P t)
    let fx ← get
    if !(fx.callees.any (·.key == name)) then
      let inst : Instance := { name, types := [opened], key := name, kind := .sharedGlue }
      set { fx with callees := fx.callees.push inst }
    pure (.function name)
  | _ => throw (EraseError.of (unsupported "the drop of a value of this generic type"))

/-- The size and alignment of type parameter `p`, loaded on entry from its
record, the byte pointer in `r`. -/
def loadWitness (p : String) (r : Nat) : FxM Unit := do
  let rp ← entryRecord P (.read ⟨r, []⟩)
  let size ← entryU64 (.use (.read ⟨rp, [.deref, .field 0]⟩))
  let align ← entryU64 (.use (.read ⟨rp, [.deref, .field 1]⟩))
  modifySh fun s => { s with params := s.params ++ [(p, size, align)] }

/-- The record of `t` in a shared body, as a byte pointer, made on entry
once: a type parameter's own; a concrete type's static; else one made in
the frame from the layout of `t` and the records of its type arguments,
its drop entry the one that does nothing. -/
partial def record (t : Kernel.Ty) : FxM IOperand := do
  if let .param n := t then
    if let some w := (← getThe Fx).opened.lookup n then return .read ⟨w.record, []⟩
    match (← sh).records.lookup n with
    | some l => return .read ⟨l, []⟩
    | none => throw (EraseError.of (unsupported "a type parameter of another function"))
  if let some o := (← sh).built.lookup (tyKey t) then return o
  let o ← if !(← isDyn t) then do
      addTable .record t
      entryByteCast P (.address ⟨.static (← liftM (Table.record.staticName P t [])), []⟩) (.record 0)
    else do
      let (size, align) ← witness P t
      let all := match t with
        | .named _ as _ _ => as
        | .tuple es .. => es
        | .array elem _ => [elem]
        | _ => []
      let mut recs := []
      for u in all.filter (!·.isConst) do
        recs := recs ++ [← record u]
      -- After the records, the member tables of the bounds the type
      -- declares on each parameter, which its shared glue needs.
      let s := ((declParams P t).map (·.name)).zip all
      -- the evidence the type carries for those bounds (`core.check.evidence`)
      let held := match t with
        | .named _ _ _ es => es
        | _ => []
      let es := evidenceFor (declParams P t) (← held.mapM (closeEv P))
      for (p, u) in (declParams P t).zip all do
        for b in boundRefs P p do
          let e := broughtEv P p ((es.lookup p.name).getD []) b
          recs := recs ++ [← entryTable P (boundAt P b (declParams P t) s es (← getThe Fx).scope) u e]
      let drop ← recordDropDyn P t
      let spare := (← spares P t) ++ [← integerWord P t]
      let n := recs.length
      let rec ← temp (.record n)
      entry (.assign ⟨rec, [.field 0]⟩ (.use size))
      entry (.assign ⟨rec, [.field 1]⟩ (.use align))
      entry (.assign ⟨rec, [.field 2]⟩ (.use drop))
      for (o, i) in spare.zipIdx do
        entry (.assign ⟨rec, [.field (3 + i)]⟩ (.use o))
      if n > 0 then entry (.assign ⟨rec, [.field recordWords]⟩ (.array recs))
      entryByteCast P (.address ⟨rec, []⟩) (.record n)
  modifySh fun s => { s with built := s.built ++ [(tyKey t, o)] }
  pure o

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
  | .const (.str text) => pure (.array (.int 8 false) text.utf8ByteSize)
  | _ => rty P d.ty

/-- The type of a static's value: for a `static mut`, of what its place
stores. -/
def staticStored (P : Kernel.Program) (d : Kernel.StaticDecl) : Except String Kernel.Ty :=
  if d.mutable then
    match staticMutOf P d.ty with
    | some T => pure T
    | none => .error (unsupported "a static mut whose place is not a `StaticMut`")
  else pure d.ty

def constant : Const → Except String IOperand
  | .int v 32 false _ => if v < 0 || v ≥ 2 ^ 32 then .error (unsupported "a u32 constant out of range")
      else pure (.u32 v.toNat)
  | .int v w s _ => if !s && v < 0 then .error (unsupported "a negative unsigned constant")
      else pure (.integer w s v)
  | .bool b => pure (.bool b)
  | .char c => pure (.char c)
  | .unit => pure .unit
  -- Checked Core holds text only as a static's initializer.
  | .str _ => .error (unsupported "a string constant as an operand")

/-- The initial value of a static of type `T`: the parts of the data that
have a runtime value, as in a value a function builds. -/
partial def datumInit (T : Kernel.Ty) (d : Datum) : Except String IInit := do
  let T := normTy P T
  let each (Us : List Kernel.Ty) (xs : List Datum) : Except String (List IInit) :=
    (Us.zip xs).filterMapM fun (U, x) => do
      if (← rty P (normTy P U)).isRuntime then some <$> datumInit U x else pure none
  match d, T with
  | .const (.str text), _ =>
    pure (.parts (text.toUTF8.toList.map fun b => .value (.integer 8 false b.toNat)))
  | .const c, _ => .value <$> constant c
  | .fields xs, .tuple Us .. => .parts <$> each Us xs
  | .fields xs, _ => return .parts (← each ((← structFields P T).map (·.2)) xs)
  | .variant v xs, _ => do
    let vs ← enumVariants P T
    let some i := vs.findIdx? (·.1 == v)
      | throw (unsupported "a variant its enum does not declare")
    return .variant i (← each (vs[i]!).2 xs)
  | .array xs, .array U _ => .parts <$> each (xs.map fun _ => U) xs
  | .repeated x, .array U (.lit n) => return .parts (List.replicate n (← datumInit U x))
  | .within _ x, _ => datumInit T x
  | .address x, .static U => do
    let some d := P.statics.find? (·.name == x)
      | throw (unsupported "the address of a static the program does not declare")
    if !(← staticStorage P d).isRuntime then
      throw (unsupported "the address of a static with no runtime value")
    let slice (n : Nat) : IInit := .parts [.value (.address x), .value (usizeC P.usize n)]
    return match U, d.init, normTy P d.ty with
      | .str, .const (.str text), _ => slice text.utf8ByteSize
      | .slice _, _, .array _ (.lit n) => slice n
      | _, _, _ => .value (.address x)
  | _, _ => throw (unsupported "an array of a type that is not one")

/-- A pointer `off` bytes past the address in local `l`, of type `*rt`. -/
def offsetL (l : Nat) (off : IOperand) (rt : RTy) : LM Nat := do
  let tmp ← liftM (temp (.ptr rt))
  emit (.assign ⟨tmp, []⟩ (.offset (.read ⟨l, []⟩) off))
  pure tmp

/-- The place of type `t` at `off` bytes past the address in `l`. -/
def dynPart (l : Nat) (off : IOperand) (t : Kernel.Ty) : LM PlaceL := do
  if ← liftM (isDyn t) then
    let p ← offsetL l off (.int 8 false)
    pure (.dyn p t)
  else
    let rt ← liftE (rty P t)
    let p ← offsetL l off rt
    pure (.whole ⟨p, [.deref]⟩ t)

/-- The place of field `f` of the dynamic place whose address is in `l`. -/
def dynField (l : Nat) (t : Kernel.Ty) (f : String) : LM PlaceL := do
  let (tys, i) ← match t with
    | .tuple elems .. => do pure (elems, ← liftE (tupleIndex f))
    | _ => do
      let fs ← liftE (structFields P t)
      let some i := fs.findIdx? (·.1 == f)
        | throwE (unsupported "a field its struct does not declare")
      pure (fs.map (·.2), i)
  let ft := tys[i]!
  let ly ← liftM (layout P t)
  match ly.fields[i]! with
  | none => pure (.erased ft)
  | some off => dynPart P l off ft

/-- The place of field `j` of variant `v`'s payload of the dynamic enum of
type `t` whose address is in `l`. -/
def dynPayloadField (l : Nat) (t : Kernel.Ty) (v j : Nat) : LM PlaceL := do
  let vs ← liftE (enumVariants P t)
  let some ft := vs[v]!.2[j]? | throwE (unsupported "a payload field out of range")
  let ly ← liftM (layout P t)
  match ly.variants[v]![j]! with
  | none => pure (.erased ft)
  | some off => dynPart P l off ft

def DynLayout.tagValue (ly : DynLayout) (v : Nat) : IOperand :=
  match ly.tag with
  | .declared bits values =>
    let n := values[v]?.getD 0
    if bits == 32 then .u32 n else .integer bits false n
  | _ => u64C v

/-- The type and the place of a primitive operation's result. -/
def primL (op : IOp) (mode : IOverflow) (a b : IOperand) (rt : RTy) : LM (IOperand × IStmt) := do
  let t ← liftM (temp rt)
  pure (.read ⟨t, []⟩, .assign ⟨t, []⟩ (.prim op mode a b))

/-- The address of a place, as a byte pointer. -/
def byteAddressOf (p : IPlace) (rt : RTy) : LM IOperand := do
  let a ← liftM (temp (.ptr rt))
  emit (.assign ⟨a, []⟩ (.address p))
  let it ← liftM (typeOf P bytePtr)
  let b ← liftM (temp bytePtr)
  emit (.assign ⟨b, []⟩ (.pointerCast (.read ⟨a, []⟩) it))
  pure (.read ⟨b, []⟩)

/-- Where the last `bytes` bytes of 16 at this address start. -/
def lastBytes (address bytes : IOperand) : LM IOperand := do
  let skipped ← liftM (temp (← liftM wordR))
  emit (.assign ⟨skipped, []⟩ (.prim .sub .wrapping (← liftM (wordC 16)) bytes))
  let to ← liftM (temp bytePtr)
  emit (.assign ⟨to, []⟩ (.offset address (.read ⟨skipped, []⟩)))
  pure (.read ⟨to, []⟩)

/-- Which variant the dynamic enum whose address is in `l` is, read into a
temporary: its declared tag, or the position of the variant. -/
def dynTag (l : Nat) (ly : DynLayout) : LM Nat := do
  match ly.tag with
  | .none => throwE (unsupported "a case of a value without a tag")
  | .declared bits _ => do
    let tag ← offsetL l (← liftM (wordC 0)) (.int bits false)
    let v ← liftM (temp (.int bits false))
    emit (.assign ⟨v, []⟩ (.use (.read ⟨tag, [.deref]⟩)))
    pure v
  | .computed table offset bytes _ => do
    let u64t : RTy := .int 64 false
    let word (i : Nat) : IOperand := .read (table.element i)
    let n ← liftM (temp (.array u64t 2))
    emit (.assign ⟨n, []⟩ (.array [u64C 0, u64C 0]))
    let to ← byteAddressOf P ⟨n, []⟩ (.array u64t 2)
    let from_ ← offsetL l offset (.int 8 false)
    let to ← if P.bigEndian then lastBytes to bytes else pure to
    emit (.copyBytes to (.read ⟨from_, []⟩) bytes)
    -- the lowest 8 bytes of the 16
    let low : IOperand := .read ⟨n, [.element (.literal (if P.bigEndian then 1 else 0))]⟩
    let (d, st) ← primL .sub .wrapping low (word firstWord) u64t
    emit st
    let (d, st) ← primL .and .checked d (word maskWord) u64t
    emit st
    let (is, st) ← primL .lt .checked d (word countWord) .bool
    emit st
    let v ← liftM (temp u64t)
    let (sum, st) ← primL .add .wrapping d (word fromWord) u64t
    emit (.ite is (.block [st, .assign ⟨v, []⟩ (.use sum)]) (.assign ⟨v, []⟩ (.use (word heldWord))))
    pure v

/-- Say that the dynamic enum whose address is in `l` is variant `v`, whose
payload is written after. -/
def writeTag (l : Nat) (ly : DynLayout) (v : Nat) : LM Unit := do
  match ly.tag with
  | .none => pure ()
  | .declared bits _ => do
    let tag ← offsetL l (← liftM (wordC 0)) (.int bits false)
    emit (.assign ⟨tag, [.deref]⟩ (.use (ly.tagValue v)))
  | .computed table offset _ starts => do
    let word (i : Nat) : IPlace := table.element (starts[v]! + i)
    let from_ ← byteAddressOf P (word numberWord) (.int 64 false)
    let to ← offsetL l offset (.int 8 false)
    let mut bytes : IOperand := .read (word numberBytesWord)
    if (← getThe Fx).word != 64 then
      let usize ← liftM wordR
      let it ← liftM (typeOf P usize)
      let t ← liftM (temp usize)
      emit (.assign ⟨t, []⟩ (.convert .checked bytes it))
      bytes := .read ⟨t, []⟩
    let from_ ← if P.bigEndian then lastBytes from_ bytes else pure from_
    emit (.copyBytes (.read ⟨to, []⟩) from_ bytes)

/-- The arms of a case on `tag`, which are exhaustive (`core.check.case`):
the last is the `else` of a test of each other's tag. -/
def tagChain (ly : DynLayout) (tag : Nat) (lowered : List (Nat × IStmt)) : LM Unit := do
  let some (_, last) := lowered.getLast? | throwE (unsupported "a case with no arms")
  let mut chain := last
  for (vi, arm) in lowered.dropLast.reverse do
    let is ← liftM (temp .bool)
    chain := .block [.assign ⟨is, []⟩ (.prim .eq .checked (.read ⟨tag, []⟩) (ly.tagValue vi)),
      .ite (.read ⟨is, []⟩) arm chain]
  emit chain

/-- A borrowed value of the type `t`, which has no permissions in it. -/
partial def nothingOf (t : Kernel.Ty) : Bind :=
  match t with
  | .tuple (u :: us) .. => .group ((u :: us).map nothingOf) t
  | t => .split [] t

def Bind.toPlace : Bind → PlaceL
  | .place p t => .whole p t
  | .split ps t => .split ps t
  | .group bs t => .group bs t
  | .erased t => .erased t
  | .dyn l t => .dyn l t

/-- The leaves of a nested borrowed tuple, each beside the part of `whole`, a
value of the same type in one place, that belongs to it. -/
partial def groupLeaves (bs : List Bind) (whole : IPlace) : List (IPlace × IPlace) :=
  let runtime := bs.filter fun b => !(b matches .erased _)
  runtime.zipIdx.flatMap fun (b, i) =>
    let field : IPlace := { whole with path := whole.path ++ [.field i] }
    match b with
    | .group children _ => groupLeaves children field
    | .place p _ => [(p.ir, field)]
    -- `readGroup` and `lendPlaces` refuse any other leaf
    | _ => []

partial def readGroup (bs : List Bind) (t : Kernel.Ty) : LM (Option IOperand) := do
  let rt ← liftE (rty P t)
  if !rt.isRuntime then return none
  if bs.isEmpty then return some .unit
  let mut ops := []
  for b in bs do
    match b with
    | .place p _ => ops := ops ++ [IOperand.read p.ir]
    | .group children ty =>
      if let some o ← readGroup children ty then ops := ops ++ [o]
    | .erased _ => pure ()
    | _ => throwE (unsupported "a non-concrete leaf of a borrowed tuple")
  let tmp ← liftM (temp rt)
  emit (.assign ⟨tmp, []⟩ (.struct rt.show ops))
  pure (some (.read ⟨tmp, []⟩))

/-- Address and extent of the contents of a slice. A zero-width
projection never asks for the address of an element. -/
def sliceStorage (path : Path) (elem : Kernel.Ty) : LM (Nat × IOperand) := do
  let out ← liftM (temp bytePtr)
  let word ← liftM wordR
  let len ← liftM (temp word)
  emit (.assign ⟨len, []⟩ (.len path.ir (← getThe Fx).word))
  let size ← liftM (temp word)
  let stride := (← liftM (witness P elem)).1
  emit (.assign ⟨size, []⟩ (.prim .mul .proved (.read ⟨len, []⟩) stride))
  -- Even a length-zero subrange keeps its original address for try_view.
  emit (.assign ⟨out, []⟩ (.sliceData path.ir))
  return (out, .read ⟨size, []⟩)

mutual

partial def place : Place KTm KTy → LM PlaceL
  | .loc x => do
    match (← getThe Fx).names.lookup x with
    | some b => pure b.toPlace
    | none => throwE (unsupported "a name bound by no statement")
  | .stat x => do
    let some d := P.statics.find? (·.name == x)
      | throwE (unsupported "a static with no runtime value")
    if !(← liftE (staticStorage P d)).isRuntime then
      throwE (unsupported "a static with no runtime value")
    match d.init with
    | .const (.str text) =>
      -- A `str` place is its bytes as a slice; the static stores them as
      -- an array.
      let tmp ← liftM (temp RTy.str)
      emit (.assign ⟨tmp, []⟩ (.range ⟨.static x, []⟩ (.literal 0) (.literal text.utf8ByteSize)))
      pure (.whole ⟨tmp, []⟩ .str)
    | _ => pure (.whole ⟨.static x, []⟩ d.ty)
  | .field p f => do
    match ← place p with
    | .whole path t => field path t f
    | .dyn l t => dynField P l t f
    | .group parts _ => do
      let i ← liftE (tupleIndex f)
      let some b := parts[i]? | throwE (unsupported "a tuple component out of range")
      pure b.toPlace
    | .split parts t => do
      let i ← liftE (tupleIndex f)
      let .tuple elems .. := t | throwE (unsupported "a split place that is not a tuple")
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
    | .dynPayload l t v => do dynPayloadField P l t v (← liftE (tupleIndex f))
    | .erased _ => pure (.erased (.logical .none .plain))
  | .elemAt .. => throwE (unsupported "an index that is a term")
  | .elem p index _ => do
    let base ← place p
    if let .dyn l (.array e _) := base then
      -- An element of an array of a generic type: its index times the
      -- element's size past the array's address.
      let ix ← match ← indexOf index with
        | .local x => pure (IOperand.read ⟨x, []⟩)
        | .deref x => pure (IOperand.read ⟨x, [.deref]⟩)
        | .literal n => liftM (wordC n)
      let (size, _) ← liftM (witness P e)
      let off ← liftM (temp (← liftM wordR))
      emit (.assign ⟨off, []⟩ (.prim .mul .proved ix size))
      return ← dynPart P l (.read ⟨off, []⟩) e
    let .whole path t := base | throwE (unsupported "an element of a place that is not whole")
    let elem ← match t with
      | .array e _ | .slice e => pure e
      | .str => pure (.int 8 false false)
      | _ => throwE (unsupported "an element of a value that is not an array")
    let ix ← indexOf index
    pure (.whole (path.then (.element ix)) elem)
  | .fixed p n _ => do
    let .whole path (.slice elem) ← place p | throwE (unsupported "an array loan without a slice")
    let t ← liftM (closeTy P (.array elem n))
    if mentionsParam t then return .dyn (← sliceStorage P path elem).1 t
    let rt ← liftE (rty P t)
    if !rt.isRuntime then return .erased t
    let (addr, _) ← sliceStorage P path elem
    let it ← liftM (typeOf P (.ptr rt))
    let ptr ← liftM (temp (.ptr rt))
    emit (.assign ⟨ptr, []⟩ (.pointerCast (.read ⟨addr, []⟩) it))
    return .whole ⟨ptr, [.deref]⟩ t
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
    let (path, t) ← match ← place p with
      | .whole path t => pure (path, t)
      | .dyn l t => do
        let some v := (← liftE (enumVariants P t)).findIdx? (·.1 == variant)
          | throwE (unsupported "a variant its enum does not declare")
        return .dynPayload l t v
      | _ => throwE (unsupported "a payload of a place that is not whole")
    let vs ← liftE (enumVariants P t)
    let some v := vs.findIdx? (·.1 == variant)
      | throwE (unsupported "a variant its enum does not declare")
    pure (.payload path v vs[v]!.2)
  | .anyPayload p => do
    let .whole path (.any _ _ body) ← place p | throwE (unsupported "a trait value")
    -- a Phantom payload has no field (`erase.phantom`)
    if !(rty P body).toOption.any RTy.isRuntime then return .erased body
    pure (.whole (path.then (.field 0)) body)

partial def field (path : Path) (t : Kernel.Ty) (f : String) : LM PlaceL := do
  let (tys, i) ← match t with
    | .tuple elems .. => do pure (elems, ← liftE (tupleIndex f))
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
  | .const (.int v _ _ _) =>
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
  | o@(.offsetOf ..) => do
    let some value ← operand o | throwE (unsupported "an offset without a value")
    let tmp ← liftM (temp (← liftM wordR))
    emit (.assign ⟨tmp, []⟩ (.use value))
    pure (.local tmp)
  | .param n => do pure (.literal (← constValue n))
  | _ => throwE (unsupported "an index that is not an integer")

/-- The number the const parameter `n` is in this instance. -/
partial def constValue (n : String) : LM Nat := do
  let .const (.lit n) ← liftM (closeTy P (.const (.param n)))
    | throwE (unsupported "an unsubstituted const parameter")
  pure n

/-- The operand of a `copy` or a `move` of `p`, and whether it was a
`move` of a whole place. -/
partial def operandPlace (moved : Bool) (p : Place KTm KTy) :
    LM (Option (IOperand × Bool)) := do
  match ← place p with
  | .whole path t =>
    if (← liftE (rty P t)).isRuntime then
      pure (some ((.read path.ir), moved))
    else pure none
  | .group bs t => pure ((← readGroup P bs t).map fun o => (o, false))
  | .split [] _ => pure (some (.unit, false))
  | .split parts t => do
    let rt ← liftE (rty P t)
    let ops := parts.filterMap id |>.map fun p => IOperand.read p.ir
    let tmp ← liftM (temp rt)
    emit (.assign ⟨tmp, []⟩ (.struct rt.show ops))
    pure (some ((.read ⟨tmp, []⟩), false))
  | .payload .. | .dynPayload .. => throwE (unsupported "a whole payload as a value")
  | .erased _ => pure none
  | .dyn .. => throwE (unsupported "a value of a type parameter where a scalar is needed")

/-- [`operand`] with whether it was a `move` of a whole place. -/
partial def operandMoved : Operand KTm KTy → LM (Option (IOperand × Bool))
  | .copy p => operandPlace false p
  | .move p => operandPlace true p
  | .const c => do pure (some ((← liftE (constant c)), false))
  | .param n => do pure (some ((← liftM (wordC (← constValue n))), false))
  | .offsetOf record field => do
    let t ← liftM (closeTy P record)
    let fs ← liftE (structFields P t)
    let some i := fs.findIdx? (·.1 == field) | throwE (unsupported "no such record field")
    if ← liftM (isDyn t) then
      let l ← liftM (layout P t)
      let some off := l.fields[i]! | throwE (unsupported "an erased field has no offset")
      return some (off, false)
    let rts ← fs.mapM fun f => liftE (rty P f.2)
    if !rts[i]!.isRuntime then throwE (unsupported "an erased field has no offset")
    let it ← liftM (typeOf P (← liftE (rty P t)))
    return some ((.offsetOf it (runtimePosition rts i)), false)
  | .fnAddr g types _ es => do
    let types ← types.mapM fun t => liftM (closeTy P t)
    let es ← es.mapM fun e => liftM (closeEv P e)
    let some sig := (runtimeSig P g).filter (·.cAbi)
      | return some ((.function (← liftM (callee P g types es))), false)
    let key ← liftM (callee P g types es)
    -- foreign code calls the function that converts the result, if any
    if (P.bodyOf g).isNone || !(← liftE (convertsResult P sig)) then
      return some ((.foreignFn key), false)
    pure (some ((.foreignFn (← liftM (cResultCallee key g types es))), false))
  | .staticAddr p => do
    let .whole path t ← place p | throwE (unsupported "the address of a place that is not whole")
    -- the place of a slice or text is its address and length
    if ← liftE (descriptor P t) then return some ((.read path.ir), false)
    let tmp ← liftM (temp (.static (← liftE (rty P t))))
    emit (.assign ⟨tmp, []⟩ (.address path.ir))
    pure (some ((.read ⟨tmp, []⟩), false))

partial def operand (o : Operand KTm KTy) : LM (Option IOperand) := do
  pure ((← operandMoved o).map Prod.fst)

partial def operands (os : List (Operand KTm KTy)) : LM (List IOperand) := do
  let mut out := []
  for o in os do
    if let some o ← operand o then out := out ++ [o]
  pure out

end

/-- A signature's parameters and result at closed type arguments, under
the type parameters `scope` of a shared body. -/
def closeSig (sig : FnSig KTm KTy) (types : List (String × Kernel.Ty))
    (scope : List Kernel.TyParam := []) :
    List (String × Mode × Kernel.Ty) × Result KTm KTy :=
  let c := fun (t : Kernel.Ty) => normTy { P with scope } (t.subst types id id)
  (sig.params.map fun (x, m, t) => (x, m, c t),
   match sig.ret with
   | .owned t => .owned (c t)
   | .places cs => .places (cs.map fun (m, t) => (m, c t)))

/-- The ABI of a shared function is chosen in its own declaration
scope. A projection fixed by the bounds has the same representation
for every caller. An unfixed projection still travels by address. -/
def sharedSig (g : String) : Option (FnSig KTm KTy) := do
  let sig ← runtimeSig P g
  let (params, ret) := closeSig P sig [] sig.typeParams
  return { sig with params, ret }

/-- Whether the layout of this type is that of an enum without a declared tag. -/
def laysOut (t : Kernel.Ty) : Bool :=
  match t with
  | .named n _ _ _ => (P.enums.find? (·.name == n)).any fun d => !d.union && d.tag.isNone
  | _ => false

/-- The enums in `t` that a shared body gets words of, after those in `out`:
`t` itself, and those in a tuple, in an array and in such an enum. Any other is
laid out when the body starts. -/
partial def passedEnums (t : Kernel.Ty) (out : List Kernel.Ty := []) : List Kernel.Ty :=
  match t with
  | .tuple ts .. => ts.foldl (fun out t => passedEnums t out) out
  | .array t _ | .slice t => passedEnums t out
  | .named _ args _ _ =>
    if !(mentionsParam t && laysOut P t) then out else
    let out := if out.any (tyKey · == tyKey t) then out else out ++ [t]
    args.foldl (fun out t => passedEnums t out) out
  | _ => out

/-- The enums among the types of the parameters and the result of a shared
function whose layout depends on a type parameter. The caller passes what it
knows of each. -/
def sharedEnums (sig : FnSig KTm KTy) : List Kernel.Ty :=
  let ret := match sig.ret with
    | .owned t => [t]
    | .places cs => cs.map (·.2)
  (sig.params.map (·.2.2) ++ ret).foldl (fun out t => passedEnums P t out) []

/-- The type of the words of an enum. -/
def enumWordsRty (t : Kernel.Ty) : Except String RTy := do
  let each := (← enumVariants P t).map fun (_, ts) => headerWords + partWords * ts.length
  pure (.array (.int 64 false) (each.foldl (· + ·) resultWords))

def bindTypes (params : List Kernel.TyParam) (args : List Kernel.Ty) :
    Except String (List (String × Kernel.Ty)) :=
  if params.length != args.length then .error (unsupported "a type argument list of the wrong length")
  else pure ((params.map TyParam.name).zip args)

/-- The runtime result of a function: its value, or a pointer per yielded
place, or the place's descriptor if it has one (a tuple of them for more than
one). -/
def resultRty : Result KTm KTy → Except String RTy
  | .owned t => do
    match ← rty P t with
    | .erased => pure (.tuple [])
    | r => pure r
  | .places cs => do
    let mut ptrs := []
    for (_, t) in cs do
      let r ← rty P t
      if r.isRuntime then
        ptrs := ptrs ++ [if ← descriptor P t then r else RTy.ptr r]
    match ptrs with
    | [one] => pure one
    | _ => pure (.tuple ptrs)

/-- The run-time result of a shared body that yields places declared `cs`:
per place, a byte pointer where its declared type is generic, a typed
pointer where it is concrete and has bytes; one bare, several in a tuple. -/
def sharedPlacesRty (cs : List (Bool × Kernel.Ty)) : Except String RTy := do
  let mut ptrs := []
  for (_, t) in cs do
    if mentionsParam t then
      ptrs := ptrs ++ [bytePtr]
      continue
    let r ← rty P t
    if r.isRuntime then ptrs := ptrs ++ [RTy.ptr r]
  match ptrs with
  | [one] => pure one
  | _ => pure (.tuple ptrs)

/-- The function a call target names, its type arguments, and its
parameters, result and primitive operation at them; none for an erased
function. -/
def targetEv (f : Target KTm KTy) :
    LM (Option (String × List Kernel.Ty × List Kernel.Ev × List (String × Mode × Kernel.Ty) × Result KTm KTy × Option Intrinsic)) := do
  let types ← f.types.mapM fun t => liftM (closeTy P t)
  let evs ← f.evidence.mapM fun e => liftM (closeEv P e)
  let (g, types, evs) ← match f.callee with
    | .fn g => pure (g, types, evs)
    | .member I args m _ => do
      let args ← args.mapM fun t => liftM (closeTy P t)
      liftE (memberFn P I args m types evs)
  let some sig := runtimeSig P g | pure none
  let s ← liftE (bindTypes sig.typeParams types)
  let fx ← getThe Fx
  let (params, ret) := closeSigEv P sig sig.typeParams s (evidenceFor sig.typeParams evs) fx.scope
  pure (some (g, types, evs, params, ret, sig.intrinsic))

/-- [`targetEv`] without the evidence. -/
def target (f : Target KTm KTy) :
    LM (Option (String × List Kernel.Ty × List (String × Mode × Kernel.Ty) × Result KTm KTy × Option Intrinsic)) := do
  let some (g, types, _, params, ret, i) ← targetEv P f | pure none
  pure (some (g, types, params, ret, i))

/-- The parameters and result of a scope's `enter`. Where the scope is a
type parameter a shared body keeps, no implementation is chosen yet: they
are the ones the trait declares, as for any member called through a bound
(`callShared`). -/
def enterSig (f : Target KTm KTy) :
    LM (Option (List (String × Mode × Kernel.Ty) × Result KTm KTy)) := do
  if let .member I args m _ := f.callee then
    let args ← args.mapM fun t => liftM (closeTy P t)
    if let some (.param _) := args.head? then
      let some (_, sig) := (← liftE (runtimeMembers P I)).find? (·.1 == m)
        | throwE (unsupported "a member its trait does not declare")
      let types ← f.types.mapM fun t => liftM (closeTy P t)
      let s := (← liftE (traitSubst P I args)) ++ (← liftE (bindTypes sig.typeParams types))
      return some (closeSig P sig s (← getThe Fx).scope)
  let some (_, _, params, ret, _) ← target P f | pure none
  pure (some (params, ret))

/-- The instance a call target names, its parameters and result; none for
an erased function. -/
def resolve (f : Target KTm KTy) :
    LM (Option (String × List (String × Mode × Kernel.Ty) × Result KTm KTy)) := do
  let some (g, types, evs, params, ret, _) ← targetEv P f | pure none
  pure (some (← liftM (callee P g types evs), params, ret))

def lend (mode : Mode) (p : IPlace) : IArg :=
  if mode == .mut then .mutable p else .shared p

/-- The arguments that lend a place in `mode`. A tuple is lent as its parts,
however deep they lie: parts of one place, or places apart. -/
partial def lendPlaces (mode : Mode) : PlaceL → LM (List IArg)
  | .erased _ => pure []
  | .group bs _ => do return (← bs.mapM fun b => lendPlaces mode b.toPlace).flatten
  | .split ps (.tuple ts ..) => do
    if ts.isEmpty then
      let tmp ← liftM (temp (.tuple []))
      emit (.assign ⟨tmp, []⟩ (.use .unit))
      return [lend mode ⟨tmp, []⟩]
    let mut out := []
    for (op, t) in ps.zip ts do
      if let some p := op then out := out ++ (← lendPlaces mode (.whole p t))
    return out
  | .whole path (.tuple (t :: ts) ..) => do
    let mut i := 0
    let mut out := []
    for ty in t :: ts do
      if (← liftE (rty P ty)).isRuntime then
        out := out ++ (← lendPlaces mode (.whole (path.then (.field i)) ty))
        i := i + 1
    return out
  | .whole p t => do
    if (← liftE (rty P t)).isRuntime then return [lend mode p.ir]
    return []
  | _ => throwE (unsupported "a non-concrete leaf of a borrowed tuple")

/-- An argument at run time: the `self` of a `drop`, passed by value, is lent
where it is, since nothing uses it after (`core.check.drop-def`). -/
def dropped : Mode → Arg KTm KTy → Arg KTm KTy
  | .mut, .val (.move p) | .mut, .val (.copy p) => .mut p
  | _, a => a

def arg (mode : Mode) (t : Kernel.Ty) (a : Arg KTm KTy) : LM (List IArg) := match dropped mode a with
  | .mem .. | .memAt .. | .part .. | .addr .. =>
    throwE (unsupported "an operand of an instruction for a function")
  | .val o => do
    if mode != .val then throwE (unsupported "an argument of another mode than its parameter")
    match ← operandMoved P o with
    | some (.read p, true) => pure [.moved p]
    | some (o, _) => pure [.value o]
    | none => pure []
  | .group ps .. | .shrs ps => do
    if mode != .shr then throwE (unsupported "a shared group in another mode")
    return (← ps.mapM fun p => do lendPlaces P mode (← place P p)).flatten
  | .muts ps _ => do
    if mode != .mut then throwE (unsupported "an argument of another mode than its parameter")
    return (← ps.mapM fun p => do lendPlaces P mode (← place P p)).flatten
  | .shr p | .mut p => do
    if mode == .val then throwE (unsupported "an argument of another mode than its parameter")
    match t, ← place P p with
    -- the empty tuple has no part to lend
    | .tuple [] .., _ => pure []
    | _, .payload .. | _, .dynPayload .. => throwE (unsupported "lending a payload")
    | _, .dyn .. => throwE (unsupported "lending a place of a generic type")
    | _, place => lendPlaces P mode place

/-- Whether a C function takes one address for a parameter of the declared
type, whatever that is at a call (`foreign.callback`): behind `&` and `&mut`, one
of a type parameter, which may have no bytes, or a tuple, of which a function of
Proverb takes the address of each part. -/
def oneAddress (m : Mode) (t : Kernel.Ty) : Bool :=
  m != .val && (t matches .param _ | .tuple ..)

/-- Whether a pointer of an `extern fn` type passes a parameter of the type `t`
as one address (`foreign.callback.type`): it does for whatever lies behind `&`
and `&mut`, but not for a slice or a text, which has a length too. -/
def addressBehind (m : Mode) (t : Kernel.Ty) : Except String Bool := do
  pure (m != .val && !(← descriptor P t))

/-- A place of no bytes, for a value that does not exist at run time. -/
def emptyPlace : LM IPlace := do
  let tmp ← liftM (temp (.tuple []))
  emit (.assign ⟨tmp, []⟩ (.use .unit))
  return ⟨tmp, []⟩

/-- A tuple of the type `t` with the values of `parts`, and what goes back to
them after a call that may write it. -/
def joined (m : Mode) (t : Kernel.Ty) (parts : List IPlace) : LM (IPlace × List (IPlace × IPlace)) := do
  let rt ← liftE (rty P t)
  if rt == .tuple [] || !rt.isRuntime then return (← emptyPlace, [])
  let tmp ← liftM (temp rt)
  emit (.assign ⟨tmp, []⟩ (.struct rt.show (parts.map .read)))
  let back := if m == .mut then parts.zipIdx.map fun (p, i) => (p, ⟨tmp, [.field i]⟩) else []
  return (⟨tmp, []⟩, back)

/-- Lend one place by the one address that a C function takes for it
(`oneAddress`). A tuple whose parts lie apart is copied for the call. -/
def addressArg (m : Mode) (t : Kernel.Ty) (a : Arg KTm KTy) : LM (IArg × List (IPlace × IPlace)) := do
  let lend := fun p => if m == .mut then IArg.mutable p else IArg.shared p
  let (p, back) ← match a with
    | .val _ => throwE (unsupported "a value where C takes an address")
    | .mem .. | .memAt .. | .part .. | .addr .. =>
      throwE (unsupported "an operand of an instruction for a function")
    | .shr p | .mut p => do
      match ← place P p with
      | .whole path pt => do
        if (← liftE (rty P pt)).isRuntime then pure (path.ir, []) else pure (← emptyPlace, [])
      | .erased _ => pure (← emptyPlace, [])
      | .split parts _ => joined P m t ((parts.filterMap id).map (·.ir))
      | .group bs _ => match ← readGroup P bs t with
        | some (.read p) => pure (p, [])
        | _ => pure (← emptyPlace, [])
      | _ => throwE (unsupported "lending a part of a value to C")
    | .muts ps shape =>
      -- a C function takes one address for the places in a row only
      if !shape.isEmpty && shape != mutShape ps.length [] then
        throwE (unsupported "lending parts of a value to C")
      let mut parts := []
      for p in ps do
        match ← place P p with
        | .whole path pt => if (← liftE (rty P pt)).isRuntime then parts := parts ++ [path.ir]
        | .erased _ => pure ()
        | _ => throwE (unsupported "lending parts of a value to C")
      joined P m t parts
    | .group ps .. | .shrs ps => do
      let mut parts := []
      for p in ps do
        match ← place P p with
        | .whole path pt => if (← liftE (rty P pt)).isRuntime then parts := parts ++ [path.ir]
        | .erased _ => pure ()
        | _ => throwE (unsupported "lending parts of a value to C")
      joined P m t parts
  return (lend p, back)

def args (params : List (String × Mode × Kernel.Ty)) (as : List (Arg KTm KTy)) :
    LM (List IArg) := do
  if params.length != as.length then
    throwE (unsupported "a call with the wrong number of arguments")
  let mut out := []
  for ((_, m, t), a) in params.zip as do
    out := out ++ (← arg P m t a)
  pure out

/-- The arguments of a call of `g`, with the parameters `params` at the call,
and what to write back after it. -/
def callArgs (g : String) (params : List (String × Mode × Kernel.Ty)) (as : List (Arg KTm KTy)) :
    LM (List IArg × List (IPlace × IPlace)) := do
  let some sig := (runtimeSig P g).filter (·.cAbi) | return (← args P params as, [])
  if params.length != as.length then
    throwE (unsupported "a call with the wrong number of arguments")
  let mut out := []
  let mut back := []
  for (((_, m, t), _, _, d), a) in (params.zip sig.params).zip as do
    if oneAddress m d then
      let (a, b) ← addressArg P m t a
      out := out ++ [a]
      back := back ++ b
    else out := out ++ (← arg P m t a)
  pure (out, back)

/-- The value of a call that gives a `t`, after which each place of `back` gets
what the call left in the tuple that stood for it (`joined`). -/
def writtenBack (call : IValue) (t : RTy) (back : List (IPlace × IPlace)) : LM IValue := do
  if back.isEmpty then return call
  let value ← liftM (temp t)
  emit (.assign ⟨value, []⟩ call)
  for (to, p) in back do emit (.assign to (.use (.read p)))
  pure (.use (.read ⟨value, []⟩))

/-- The arguments of a call through a pointer of an `extern fn` type, and what to
write back after it. Whatever lies behind `&` and `&mut` crosses as one address,
but for a slice or a text. -/
def pointerArgs (params : List (Mode × Kernel.Ty)) (as : List (Arg KTm KTy)) :
    LM (List IArg × List (IPlace × IPlace)) := do
  if params.length != as.length then
    throwE (unsupported "a call with the wrong number of arguments")
  let mut out := []
  let mut back := []
  for ((m, t), a) in params.zip as do
    if ← liftE (addressBehind P m t) then
      let (a, b) ← addressArg P m t a
      out := out ++ [a]
      back := back ++ b
    else out := out ++ (← arg P m t a)
  pure (out, back)

/-- A total operation on an integer's bits or bytes (`ops.int.bit-methods`,
`ops.int.rotate`, `ops.int.bytes`), on the unsigned value of the same bits:
a count is the machine's; a rotation is two shifts joined by `|`; bytes are
shifts and conversions to and from `u8` (the compiler's `bits_value`). -/
def bitsValue (i : Intrinsic) (ins : List Kernel.Ty) (ret : Kernel.Ty) (os : List IOperand) : LM IValue := do
  let int ← match i, ins with
    | .bytes .fromLe, _ | .bytes .fromBe, _ => pure ret
    | _, a :: _ => pure a
    | _, _ => throwE (unsupported "a primitive operation with the wrong operands")
  let .int w signed _ := int | throwE (unsupported "a primitive operation with the wrong operands")
  let unsigned : RTy := .int w false
  let ity (w : Nat) (s : Bool) : IType := if w == 32 && !s then .u32 else .int w s
  let tmp (rt : RTy) (v : IValue) : LM IOperand := do
    let t ← liftM (temp rt)
    emit (.assign ⟨t, []⟩ v)
    pure (.read ⟨t, []⟩)
  -- `o` as the unsigned integer of its bits.
  let bitsOf (o : IOperand) : LM IOperand :=
    if !signed then pure o else tmp unsigned (.convert .wrapping o (ity w false))
  -- The unsigned value `v` as the integer of the operation's type.
  let ofBits (v : IValue) : LM IValue := do
    if !signed then return v
    let t ← tmp unsigned v
    pure (.convert .wrapping t (ity w signed))
  -- The bytes of the unsigned `u`, least significant first.
  let toBytes (u : IOperand) : LM (List IOperand) :=
    (List.range (w / 8)).mapM fun k => do
      let sh ← tmp unsigned (.prim .shr .wrapping u (.u32 (8 * k)))
      tmp (.int 8 false) (.convert .wrapping sh (ity 8 false))
  -- The unsigned value whose bytes, least significant first, are `bs`.
  let fromBytes (bs : List IOperand) : LM IValue := do
    let mut acc : Option IOperand := none
    for (b, k) in bs.zipIdx do
      let t ← tmp unsigned (.convert .wrapping b (ity w false))
      let sh ← tmp unsigned (.prim .shl .wrapping t (.u32 (8 * k)))
      acc ← match acc with
        | none => pure (some sh)
        | some a => pure (some (← tmp unsigned (.prim .or .checked a sh)))
    let some a := acc | throwE (unsupported "an integer with no byte")
    pure (.use a)
  let a :: rest := os | throwE (unsupported "a primitive operation with the wrong operands")
  match i with
  | .bits op => do
    let u ← bitsOf a
    match op with
    | .countOnes => pure (.count .ones u)
    | .countZeros => do
      let n ← tmp (.int 32 false) (.count .ones u)
      pure (.prim .sub .proved (.u32 w) n)
    | .leadingZeros => pure (.count .leadingZeros u)
    | .trailingZeros => pure (.count .trailingZeros u)
    | .rotateLeft | .rotateRight => do
      let [n] := rest | throwE (unsupported "a rotation with no count")
      -- `k = n % W` and `W - k`; shifts are exact, so a shift by `W` gives
      -- zero.
      let k ← tmp (.int 32 false) (.prim .mod .wrapping n (.u32 w))
      let j ← tmp (.int 32 false) (.prim .sub .proved (.u32 w) k)
      let (first, second) : IOp × IOp := if op == .rotateLeft then (.shl, .shr) else (.shr, .shl)
      let x ← tmp unsigned (.prim first .wrapping u k)
      let y ← tmp unsigned (.prim second .wrapping u j)
      ofBits (.prim .or .checked x y)
    | .swapBytes => do
      let bs ← toBytes u
      ofBits (← fromBytes bs.reverse)
  | .bytes op =>
    match op with
    | .toLe | .toBe => do
      let u ← bitsOf a
      let bs ← toBytes u
      pure (.array (if op == .toBe then bs.reverse else bs))
    | .fromLe | .fromBe => do
      -- The array in a temporary, read byte by byte.
      let t ← liftM (temp (.array (.int 8 false) (w / 8)))
      emit (.assign ⟨t, []⟩ (.use a))
      let bs := (List.range (w / 8)).map fun k => IOperand.read ⟨t, [.element (.literal k)]⟩
      ofBits (← fromBytes (if op == .fromBe then bs.reverse else bs))
  | _ => throwE (unsupported "a primitive operation with the wrong operands")

/-- The place a pointer operand points to. -/
def pointee : IOperand → LM IPlace
  | .read p => pure ⟨p.root, p.path ++ [.deref]⟩
  | _ => throwE (unsupported "a memory operation on a pointer that is not read from a place")

/-- A memory operation (RFC 0082 `mach.model`) at a concrete `T`: a load or
store through the pointer, or a byte copy, move or set of `n` values'
bytes. A `T` with no runtime part moves no data. -/
def memOp (op : MemOp) (ins : List Kernel.Ty) (os : List IOperand) : LM IValue := do
  let some (.ptr T) := ins.head? | throwE (unsupported "a memory operation without a pointer")
  let rt ← liftE (rty P T)
  if !rt.isRuntime then
    if let (.offset, [p, _]) := (op, os) then return (.use p)
    return (.use .unit)
  let t ← liftM (typeOf P rt)
  let bytes (n : IOperand) : LM IOperand := do
    let b ← liftM (temp (← liftM wordR))
    emit (.assign ⟨b, []⟩ (.prim .mul .wrapping n (.sizeOf t)))
    pure (.read ⟨b, []⟩)
  match op, os with
  | .load, [p] | .take, [p] => pure (.use (.read (← pointee p)))
  | .store, [p, v] => do
    emit (.assign (← pointee p) (.use v))
    pure (.use .unit)
  | .offset, [p, i] => do pure (.offset p (← bytes i))
  | .copy, [s, d, n] => do
    emit (.copyBytes d s (← bytes n))
    pure (.use .unit)
  | .move, [s, d, n] => do
    emit (.moveBytes d s (← bytes n))
    pure (.use .unit)
  | .writeBytes, [d, b, n] => do
    emit (.setBytes d b (← bytes n))
    pure (.use .unit)
  | _, _ => throwE (unsupported "a memory operation with the wrong operands")

/-- A block an operation always gives: the pointer `p` alone, since its other
parts have no run-time form. -/
def bareBlock (ret : Result KTm KTy) (p : IValue) : LM IValue := do
  let .owned (t@(.tuple parts _)) := ret | throwE (unsupported "an invalid block result")
  let some ptr := parts.find? (· matches .ptr _) | throwE (unsupported "a block without its pointer")
  let x ← liftM (temp (← liftE (rty P ptr)))
  emit (.assign ⟨x, []⟩ p)
  return .struct (← liftE (rty P t)).show [.read ⟨x, []⟩]

/-- Mark the storage of a `static mut` as held, giving whether it was free,
or as free again (`static.mut.handle`). Each is one atomic step, since other
threads may use the static (`static.mut.shared`). `mark` is the place of the
mark. -/
def markStatic (i : Intrinsic) (mark : IPlace) (ret : Result KTm KTy) : LM IValue := do
  if i matches .mem .staticUnmark then
    emit (.atomic .store .release none mark (some (.bool false)))
    return .use .unit
  let .owned t := ret | throwE (unsupported "an invalid mark")
  let held ← liftM (temp .bool)
  emit (.atomic .swap .acquire (some ⟨held, []⟩) mark (some (.bool true)))
  let free ← liftM (temp .bool)
  emit (.assign ⟨free, []⟩ (.not (.read ⟨held, []⟩)))
  return .struct (← liftE (rty P t)).show [.read ⟨free, []⟩]

/-- `&p` for a concrete place, as a typed pointer. -/
def addressOf (p : IPlace) (rt : RTy) : LM IPlace := do
  let tmp ← liftM (temp (.ptr rt))
  emit (.assign ⟨tmp, []⟩ (.address p))
  pure ⟨tmp, []⟩

/-- The address of a concrete place as a byte pointer. -/
def byteAddress (p : IPlace) : LM IOperand := do
  let it ← liftM (typeOf P bytePtr)
  let tmp ← liftM (temp bytePtr)
  emit (.assign ⟨tmp, []⟩ (.pointerCast (.read p) it))
  pure (.read ⟨tmp, []⟩)

/-- Setting or removing a tag preserves the pointer. Only extraction
of the numeric tag observes an integer address. -/
def tagWord (op : MemOp) (p w : IOperand) : LM IValue := do
  if op == .tagSet then return .pointerTag p w
  if op == .tagClear then return .pointerClear p w
  let addr ← liftM (temp (← liftM wordR))
  emit (.assign ⟨addr, []⟩ (.pointerAddress p))
  return .prim .and .checked (.read ⟨addr, []⟩) w

def wordStorage (p : IPlace) (rt : RTy) : LM IOperand := do
  byteAddress P (← addressOf p rt)

/-- The nullable enum and the transparent wrapper each contain exactly
one word. Neither needs a variant projection. -/
def tagStatic (op : MemOp) (ins : List Kernel.Ty) (ret : Result KTm KTy)
    (os : List IOperand) : LM IValue := do
  let ([src, _], .owned t, [p, n]) := (ins, ret, os) | throwE (unsupported "invalid pointer tag")
  let src ← liftE (rty P src)
  let input ← liftM (temp src)
  emit (.assign ⟨input, []⟩ (.use p))
  let tmp ← liftM (temp bytePtr)
  let raw ← wordStorage P ⟨tmp, []⟩ bytePtr
  let from_ ← wordStorage P ⟨input, []⟩ src
  let width := IOperand.sizeOf (← liftM (typeOf P bytePtr))
  emit (.copyBytes raw from_ width)
  let v ← tagWord op (.read ⟨tmp, []⟩) n
  if op == .tagBits then return v
  emit (.assign ⟨tmp, []⟩ v)
  let rt ← liftE (rty P t)
  let out ← liftM (temp rt)
  let dst ← wordStorage P ⟨out, []⟩ rt
  emit (.copyBytes dst raw width)
  return .use (.read ⟨out, []⟩)
/-- The order that a type is (`mach.atomic`). -/
def orderOf (t : Kernel.Ty) : LM Order := do
  let .named n .. := t | throwE (unsupported "an atomic step whose order is not known")
  match (P.structs.find? (·.name == n)).bind (·.order) with
  | some o => pure o
  | none => throwE (unsupported "an atomic step whose order is not one")

/-- An atomic step (`mach.atomic`) at the types `ins` of its parameters. The
first arguments are the pointer and the values; its orders are types, and
nothing after them has a run-time part. A `relaxed` fence does nothing. -/
def atomicStep (op : AtomicOp) (ins : List Kernel.Ty) (ret : Result KTm KTy) (as : List IArg) : LM IValue := do
  let orders ← ((ins.take op.own).drop (op.own - op.orders)).mapM (orderOf P)
  let .owned ret := ret | throwE (unsupported "an atomic step that returns places")
  let some order := orders.head? | throwE (unsupported "an atomic step without its order")
  let result (os : List IOperand) : LM IValue := do
    let rt ← liftE (rty P ret)
    match rt, os with
    | .erased, _ | .tuple [] .., _ => return .use .unit
    | .tuple .., _ | .named .., _ => return .struct rt.show os
    | _, [o] => return .use o
    | _, _ => throwE (unsupported "an atomic step with the wrong result")
  if op == .fence then
    if order != .relaxed then emit (.fence order)
    return ← result []
  let some (.ptr T) := ins.head? | throwE (unsupported "an atomic step without its place")
  let known := match T with
    | .int w .. => w ≤ 64
    | .bool => !(op matches .add | .sub | .min | .max)
    | .ptr _ => (op matches .load | .store | .swap | .compareExchange)
    | _ => false
  if !known then throwE (unsupported "an atomic step on a value of this type")
  -- a load neither leaves anything nor does a store take anything
  let loads (o : Order) := !(o matches .release | .acqRel)
  let fits := match op with
    | .load => loads order
    | .store => !(order matches .acquire | .acqRel)
    | .compareExchange => (orders.drop 1).all loads
    | _ => true
  if !fits then throwE (unsupported "an atomic step that has no such order")
  let os ← (as.take (1 + op.values)).mapM fun
    | .value o => pure o
    | .moved p => pure (.read p)
    | _ => throwE (unsupported "an atomic step on a borrowed place")
  let p :: vs := os | throwE (unsupported "an atomic step without its place")
  let at_ ← pointee p
  if op == .store then
    emit (.atomic op order none at_ vs.head?)
    return ← result []
  let old : IPlace := ⟨← liftM (temp (← liftE (rty P T))), []⟩
  if let (.compareExchange, [_, failed], [expected, new]) := (op, orders, vs) then
    let done : IPlace := ⟨← liftM (temp .bool), []⟩
    emit (.compareExchange order failed done old at_ expected new)
    return ← result [.read done, .read old]
  emit (.atomic op order (some old) at_ vs.head?)
  result [.read old]

/-- A primitive operation: its runtime arguments are its operands, and its
proofs, if any, are erased already (`core.check.prim`). An overflowing
operation gives the pair of its wrapped result and whether the exact one
did not fit: two machine operations, `wrapping` and `flag`, into
temporaries. -/
def intrinsic (i : Intrinsic) (ins : List Kernel.Ty) (ret : Result KTm KTy) (as : List IArg) : LM IValue := do
  -- `abort` (RFC 0080 D24) stops the run: nothing after it runs, so the
  -- call's value is never read.
  if i matches .abort then
    emit .abort
    return .use .unit
  if let .atomic op := i then return ← atomicStep P op ins ret as
  if i matches .mem .leaveInline | .mem .sliceBound then return .use .unit
  if i matches .mem .ptrAddress then
    if let [.shared p] := as then
      let l ← liftM (temp bytePtr)
      emit (.assign ⟨l, []⟩ (.sliceData p))
      return .pointerAddress (.read ⟨l, []⟩)
  if i matches .mem .staticMark | .mem .staticStorage | .mem .staticUnmark then
    let (some S, [.shared place]) := (ins.head?, as)
      | throwE (unsupported "a step on a static mut without its place")
    -- the key has no run-time part, and a stored type may have none
    let [_, (_, storage), _] ← liftE (structFields P S) | throwE (unsupported "an invalid static mut")
    let stored := (← liftE (rty P storage)).isRuntime
    let part (i : Nat) : IPlace := { place with path := place.path ++ [.field i, .payload 1 0] }
    if i matches .mem .staticStorage then
      return ← bareBlock P ret (if stored then .address (part 0) else .emptyPtr)
    return ← markStatic P i (part (if stored then 1 else 0)) ret
  if i matches .mem .cellAt then
    let ([.shared place], .owned (.ptr t)) := (as, ret) | throwE (unsupported "a cell's address without its place")
    if !(← liftE (rty P t)).isRuntime then return .emptyPtr
    return .address { place with path := place.path ++ [.field 0] }
  if i matches .mem .enterInline then
    -- a place without bytes is not passed
    let some T := ins.head? | throwE (unsupported "a mem block operation without its place")
    let [.mutable place] := as | return ← bareBlock P ret .emptyPtr
    let whole ← liftM (temp (.ptr (← liftE (rty P T))))
    emit (.assign ⟨whole, []⟩ (.address place))
    return ← bareBlock P ret (.pointerCast (.read ⟨whole, []⟩) (← liftM (typeOf P bytePtr)))
  let os ← as.mapM fun
    | .value o => pure o
    | .moved p => pure (.read p)
    | _ => throwE (unsupported "a primitive operation on a borrowed place")
  if i matches .mem .inlineBytes | .mem .inlineBlock then
    let ([p], .owned (.tuple parts _)) := (os, ret) | throwE (unsupported "a mem block operation without its pointer")
    let some ptr := parts.find? (· matches .ptr _) | throwE (unsupported "a block without its pointer")
    return ← bareBlock P ret (.pointerCast p (← liftM (typeOf P (← liftE (rty P ptr)))))
  if i matches .mem .cellNew then
    let .owned t := ret | throwE (unsupported "a cell without its type")
    let rt ← liftE (rty P t)
    return if rt.isRuntime then .struct rt.show os else .use .unit
  if i matches .mem .cellInto then
    let ([o], .owned t, some cell) := (os, ret, ins.head?) | return .use .unit
    if !(← liftE (rty P t)).isRuntime then return .use .unit
    let whole ← liftM (temp (← liftE (rty P cell)))
    emit (.assign ⟨whole, []⟩ (.use o))
    return .use (.read ⟨whole, [.field 0]⟩)
  if let .mem op := i then
    if op == .reserveSystem then
      let ([n, al], .owned (t@(.named _ [data@(.tuple parts _)] _ _))) := (os, ret)
        | throwE (unsupported "invalid System allocation")
      let some ptr := parts.find? (· matches .ptr _) | throwE (unsupported "a block without its pointer")
      let vs ← liftE (enumVariants P t)
      let some yes := vs.findIdx? (·.1 == "Some") | throwE (unsupported "missing Some")
      let some no := vs.findIdx? (·.1 == "None") | throwE (unsupported "missing None")
      let p ← liftM (temp (← liftE (rty P ptr)))
      emit (.assign ⟨p, []⟩ (.tryAlloc n al))
      let failed ← liftM (temp .bool)
      emit (.assign ⟨failed, []⟩ (.isNull (.read ⟨p, []⟩)))
      let rt ← liftE (rty P data)
      let payload ← liftM (temp rt)
      emit (.assign ⟨payload, []⟩ (.struct rt.show [.read ⟨p, []⟩]))
      let opt ← liftE (rty P t)
      let result ← liftM (temp opt)
      emit (.ite (.read ⟨failed, []⟩)
        (.assign ⟨result, []⟩ (.enum opt.show no []))
        (.assign ⟨result, []⟩ (.enum opt.show yes [.read ⟨payload, []⟩])))
      return .use (.read ⟨result, []⟩)
    if op == .returnSystem then
      let [p] := os | throwE (unsupported "invalid System deallocation")
      emit (.free p)
      return .use .unit
    if op == .freshEmpty then return ← bareBlock P ret .emptyPtr
    if op matches .tagSet | .tagClear | .tagBits then
      return ← tagStatic P op ins ret os
    if op == .ptrAddress then
      let [p] := os | throwE (unsupported "invalid pointer address")
      return .pointerAddress p
    if op == .ptrCast then
      let ([p], .owned t) := (os, ret) | throwE (unsupported "invalid pointer cast")
      return .pointerCast p (← liftM (typeOf P (← liftE (rty P t))))
    let value ← memOp P op ins os
    -- A load or take through a Corp's Share gives the Share back beside
    -- the value (`corp.trait`): a tuple whose other parts erase. One that
    -- gives just the value has the type that the pointer leads to, which may
    -- be a tuple too.
    let bare := match ins, ret with
      | .ptr t :: _, .owned r => t == r
      | _, _ => false
    if bare then return value
    match op, ret with
    | .load, .owned (.tuple (first :: rest) ..) | .take, .owned (.tuple (first :: rest) ..) =>
      for e in rest do
        if (← liftE (rty P e)).isRuntime then
          throwE (unsupported "a load that gives back a run-time value")
      let ft ← liftE (rty P first)
      let ops ← if ft.isRuntime then do
          let x ← liftM (temp ft)
          emit (.assign ⟨x, []⟩ value)
          pure [IOperand.read ⟨x, []⟩]
        else pure []
      let rt ← liftE (rty P (.tuple (first :: rest)))
      return .struct rt.show ops
    | _, _ => return value
  if i matches .bits _ | .bytes _ then
    let .owned r := ret | throwE (unsupported "a primitive operation that returns places")
    return ← bitsValue i ins r os
  let overflowing := match i with
    | .arith _ .overflowing | .neg .overflowing | .convert .overflowing => true
    | _ => false
  let (valueTy, pair) ← match overflowing, ret with
    | false, .owned t => pure (t, none)
    | true, .owned (.tuple [t, f] ..) => pure (t, some (.tuple [t, f] : Kernel.Ty))
    | _, _ => throwE (unsupported "an overflowing operation without a pair result")
  let op (flag : Bool) : LM IValue := match i, os with
    | .arith op mode, [a, b] => do
      let m := mode.mode flag
      let (op, m) := match op with
        | .add => (IOp.add, m) | .sub => (.sub, m) | .mul => (.mul, m)
        | .div => (.div, m) | .rem => (.mod, m)
        | .shl => (.shl, m) | .shr => (.shr, m)
        -- Bitwise operations never leave their type: the IR gives them no
        -- mode.
        | .and => (.and, .checked) | .or => (.or, .checked) | .xor => (.xor, .checked)
      pure (.prim op m a b)
    | .cmp op, [a, b] =>
      let op := match op with
        | .eq => IOp.eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge
      pure (.prim op .checked a b)
    | .charFrom, [a] | .charCode, [a] => pure (.charConversion a)
    | .floatBits, [a] => pure (.floatBits a)
    | .not, [a] => pure (.not a)
    | .neg mode, [a] => pure (.neg (mode.mode flag) a)
    -- `drop<T>` (`core.ctx.drop`) at the type erasure instantiates: the
    -- drop glue of that type. The core has no type that implements `Drop`
    -- yet, so the glue of every type is empty and the drop is no operation.
    | .drop, [_] => pure (.use .unit)
    | .convert mode, [a] =>
      match valueTy with
      | .int 32 false _ => pure (.convert (mode.mode flag) a .u32)
      | .int w s _ => pure (.convert (mode.mode flag) a (.int w s))
      | _ => throwE (unsupported "a conversion to a type not an integer")
    | _, _ => throwE (unsupported "a primitive operation with the wrong operands")
  let some pair := pair | op false
  let value ← op false
  let flag ← op true
  let v ← liftM (temp (← liftE (rty P valueTy)))
  emit (.assign ⟨v, []⟩ value)
  let f ← liftM (temp .bool)
  emit (.assign ⟨f, []⟩ flag)
  let pt ← liftE (rty P pair)
  pure (.struct pt.show [.read ⟨v, []⟩, .read ⟨f, []⟩])

/-- The address of the dynamic place an operand moves or copies. -/
def dynSource : Operand KTm KTy → LM Nat
  | .copy p | .move p => do
    match ← place P p with
    | .dyn l _ => pure l
    | _ => throwE (unsupported "a value of a generic type that is not a place")
  | _ => throwE (unsupported "a constant of a generic type")

/-- A runtime argument of a concrete type, as one operand. -/
def oneArg (t : Kernel.Ty) (a : Arg KTm KTy) : LM IOperand := do
  match ← arg P .val t a with
  | [.value o] => pure o
  | [.moved p] => pure (.read p)
  | _ => throwE (unsupported "an argument with no runtime value")

/-- A pointer of type `*rt` made from the byte pointer in `l`. -/
def typedPointer (l : Nat) (rt : RTy) : LM Nat := do
  let it ← liftM (typeOf P (.ptr rt))
  let tmp ← liftM (temp (.ptr rt))
  emit (.assign ⟨tmp, []⟩ (.pointerCast (.read ⟨l, []⟩) it))
  pure tmp

/-- A `Ptr<T>` argument at a type parameter `T`, as a byte pointer. In a
shared body a `Ptr<T>` is a value of a generic type like any other, so it
lives behind the address of its bytes: this reads the pointer out. -/
def ptrArg (T : Kernel.Ty) (a : Arg KTm KTy) (whole : Kernel.Ty := .ptr T) : LM IOperand := do
  let src ← match a with
    | .val (.copy p) | .val (.move p) => do
      match ← place P p with
      | .dyn l _ => pure (some l)
      | _ => pure none
    | _ => pure none
  let some l := src | oneArg P whole a
  let at_ ← typedPointer P l bytePtr
  let v ← liftM (temp bytePtr)
  emit (.assign ⟨v, []⟩ (.use (.read ⟨at_, [.deref]⟩)))
  pure (.read ⟨v, []⟩)

def writePointer (dest : Option IOperand) (v : IValue) : LM Unit := do
  let some (.read ⟨.local l, []⟩) := dest | throwE (unsupported "a pointer result without a local slot")
  let slot ← typedPointer P l bytePtr
  emit (.assign ⟨slot, [.deref]⟩ v)

/-- A memory operation (RFC 0082 `mach.model`) at a type parameter `T` in a
shared body: byte copies of `T`'s size from its record. A loaded value goes
to the dynamic place `dest`; a stored one comes from its dynamic place. -/
def memDyn (op : MemOp) (types : List Kernel.Ty) (ret : Result KTm KTy) (as : List (Arg KTm KTy))
    (dest : Option IOperand) : LM IValue := do
  if op == .sliceBound then return .use .unit
  if op matches .staticMark | .staticStorage | .staticUnmark then
    let .shr p :: _ := as | throwE (unsupported "a step on a static mut without its place")
    let .dyn l S ← place P p | throwE (unsupported "a step on a static mut of a known type")
    let [_, (storage, _), (mark, _)] ← liftE (structFields P S) | throwE (unsupported "an invalid static mut")
    if op == .staticStorage then
      let .dyn s slot ← dynField P l S storage | throwE (unsupported "a static mut without its storage")
      let .dyn at_ _ ← dynPayloadField P s slot 1 0 | throwE (unsupported "a static mut without its storage")
      writePointer P dest (.use (.read ⟨at_, []⟩))
      return .use .unit
    let .whole path _ ← dynField P l S mark | throwE (unsupported "a static mut without its mark")
    return ← markStatic P (.mem op) (path.then (.payload 1 0)).ir ret
  if op == .cellAt then
    let [.shr p] := as | throwE (unsupported "a cell's address without its place")
    let .dyn l _ ← place P p | throwE (unsupported "a cell of a known type")
    writePointer P dest (.use (.read ⟨l, []⟩))
    return .use .unit
  if op matches .tagSet | .tagClear | .tagBits then
    let ([T, _], [p, .val o]) := (types, as) | throwE (unsupported "invalid pointer tag")
    let src ← ptrArg P T p
    let some n ← operand P o | throwE (unsupported "missing tag or mask")
    let v ← tagWord op src n
    if op == .tagBits then return v
    writePointer P dest v
    return .use .unit
  if op == .ptrAddress then
    let ([T], [p]) := (types, as) | throwE (unsupported "invalid pointer address")
    return .pointerAddress (← ptrArg P T p)
  if op == .ptrCast then
    let ([T, U], [p]) := (types, as) | throwE (unsupported "invalid pointer cast")
    let src ← ptrArg P T p
    let rt ← liftE (abiRty P (.ptr U))
    let v := IValue.pointerCast src (← liftM (typeOf P rt))
    if !mentionsParam U then return v
    writePointer P dest v
    return .use .unit
  let [T] := types | throwE (unsupported "a memory operation without its type")
  if op == .viewStride then
    let .slice elem := T | return .use (← liftM (wordC 1))
    return .use (← liftM (witness P elem)).1
  let layoutTy := if op == .alignOf then (viewElement T).getD T else T
  let (size, align) ← liftM (witness P layoutTy)
  -- A layout query's result is a concrete `usize`, read from the record.
  if op matches .sizeOf | .alignOf then
    if dest.isSome then throwE (unsupported "a layout query into a generic place")
    return .use (if op == .sizeOf then size else align)
  let usize : Kernel.Ty := .int (← getThe Fx).word false true
  let bytes (n : Arg KTm KTy) : LM IOperand := do
    let b ← liftM (temp (← liftM (wordR)))
    emit (.assign ⟨b, []⟩ (.prim .mul .wrapping (← oneArg P usize n) size))
    pure (.read ⟨b, []⟩)
  let ptr := ptrArg P T
  match op, as with
  -- The shared path still sees any trailing Phantom arguments.
  -- Exec checks that they carry no runtime data.
  | .load, p :: _ | .take, p :: _ => do
    let some d := dest | throwE (unsupported "a generic result with nowhere to go")
    emit (.copyBytes d (← ptr p) size)
  | .store, p :: .val v :: _ => do
    let src ← dynSource P v
    emit (.copyBytes (← ptr p) (.read ⟨src, []⟩) size)
  -- a cell has the bytes of its content
  | .cellNew, [.val v] | .cellInto, [.val v] => do
    let some d := dest | throwE (unsupported "a generic result with nowhere to go")
    emit (.copyBytes d (.read ⟨← dynSource P v, []⟩) size)
  | .offset, [p, _, i] => do
    writePointer P dest (.offset (← ptr p) (← bytes i))
  | .copy, [s, d, n] => emit (.copyBytes (← ptr d) (← ptr s) (← bytes n))
  | .move, [s, d, n] => emit (.moveBytes (← ptr d) (← ptr s) (← bytes n))
  | .writeBytes, [d, b, n] => emit (.setBytes (← ptr d) (← oneArg P (.int 8 false false) b) (← bytes n))
  | _, _ => throwE (unsupported "a memory operation with the wrong operands")
  pure (.use .unit)

/-- A representation copy. In a shared body either end can have its
own layout witness. No typed load is performed at the source address.
An empty slice need not have even a first element. -/
def transmute (types : List Kernel.Ty) (as : List (Arg KTm KTy)) (dest : Option IOperand) : LM IValue := do
  let (a, b, src) ← match types, as with
    | [b], [] => pure ((.tuple [] [] : Kernel.Ty), b, none)
    | [b], [src] => pure ((.slice (.int 8 false false) : Kernel.Ty), b, some src)
    | [a, b], [src] | [a, b], [src, _] => pure (a, b, some src)
    | _, _ => throwE (unsupported "invalid representation operation")
  let (bytes, _) ← liftM (witness P b)
  let (dst, result) ← match dest with
    | some d => pure (d, IValue.use .unit)
    | none => do
      let rt ← liftE (rty P b)
      if !rt.isRuntime then return .use .unit
      let tmp ← liftM (temp rt)
      let addr ← addressOf ⟨tmp, []⟩ rt
      pure (← byteAddress P addr, IValue.use (.read ⟨tmp, []⟩))
  let some src := src | do
    emit (.setBytes dst (.integer 8 false 0) bytes)
    return result
  let p ← match src with
    | .shr p | .val (.move p) | .val (.copy p) => pure p
    | .val _ => do
      -- Constants have no place to take the address of.
      let rt ← liftE (rty P a)
      if rt.isRuntime then
        let tmp ← liftM (temp rt)
        emit (.assign ⟨tmp, []⟩ (.use (← oneArg P a src)))
        let addr ← addressOf ⟨tmp, []⟩ rt
        emit (.copyBytes dst (← byteAddress P addr) bytes)
      return result
    | _ => throwE (unsupported "invalid transmute source")
  if let [_, off] := as then
    let base ← match ← place P p with
      | .dyn l _ => pure (IOperand.read ⟨l, []⟩)
      | .whole path _ => wordStorage P path.ir (← liftE (rty P a))
      | .erased _ => return result
      | _ => throwE (unsupported "a split union")
    let i ← oneArg P (.int P.usize false true) off
    let from_ ← liftM (temp bytePtr)
    let address := IStmt.assign ⟨from_, []⟩ (.offset base i)
    if b matches .int _ false true then
      emit address
      -- Copy from a possibly unaligned field before observing its address.
      let slot ← liftM (temp bytePtr)
      emit (.copyBytes (← wordStorage P ⟨slot, []⟩ bytePtr) (.read ⟨from_, []⟩) bytes)
      let v := IValue.pointerAddress (.read ⟨slot, []⟩)
      if dest.isNone then return v
      let n ← liftM (temp (← liftM wordR))
      emit (.assign ⟨n, []⟩ v)
      emit (.copyBytes dst (← wordStorage P ⟨n, []⟩ (← liftM wordR)) bytes)
    else
      -- For zero bytes even an out-of-bounds offset is vacuous.
      let empty ← liftM (temp .bool)
      emit (.assign ⟨empty, []⟩ (.prim .eq .checked bytes (← liftM (wordC 0))))
      emit (.ite (.read ⟨empty, []⟩) (.block []) (.block [
        address, .copyBytes dst (.read ⟨from_, []⟩) bytes]))
    return result
  match ← place P p with
  | .dyn l _ => emit (.copyBytes dst (.read ⟨l, []⟩) bytes)
  | .erased _ => pure ()
  | .whole path _ =>
    if let .slice (.int 8 false false) := a then
      let empty ← liftM (temp .bool)
      emit (.assign ⟨empty, []⟩ (.prim .eq .checked bytes (← liftM (wordC 0))))
      let ptr ← liftM (temp bytePtr)
      let src := (path.then (.element (.literal 0))).ir
      emit (.ite (.read ⟨empty, []⟩) (.block []) (.block [
        .assign ⟨ptr, []⟩ (.address src), .copyBytes dst (.read ⟨ptr, []⟩) bytes]))
    else
      let addr ← addressOf path.ir (← liftE (rty P a))
      emit (.copyBytes dst (← byteAddress P addr) bytes)
  | _ => throwE (unsupported "transmute of a split place")
  return result

/-- A valid byte pointer for a value of a logical type, which has no bytes:
the address of a byte of the frame. -/
def noBytes : LM IOperand := do
  let b ← liftM (temp (.int 8 false))
  let p ← addressOf ⟨b, []⟩ (.int 8 false)
  byteAddress P p

/-- An argument for a parameter of the shared ABI. -/
def sharedArg (mode : Mode) (t : Kernel.Ty) (a : Arg KTm KTy) : LM (List IArg) := do
  if !mentionsParam t then return ← arg P mode t a
  let l ← match a with
    | .val o => dynSource P o
    | .shr p | .mut p => do
      match ← place P p with
      | .dyn l _ => pure l
      | _ => throwE (unsupported "lending a place of a generic type")
    | _ => throwE (unsupported "a tuple of places of a generic type")
  pure [.value (.read ⟨l, []⟩)]

/-- The address of the member table of trait `I` at concrete type `t`. -/
def staticTable (k : Table) (t : Kernel.Ty) (pointee : RTy) (e : Option Kernel.Ev := none) :
    LM IOperand := do
  liftM (addTable k t e.toList)
  let tmp ← liftM (temp (.ptr pointee))
  emit (.assign ⟨tmp, []⟩ (.address ⟨.static (← liftE (k.staticName P t e.toList)), []⟩))
  pure (.read ⟨tmp, []⟩)

def tableAddress (b : Kernel.Bound) (t : Kernel.Ty) (e : Option Kernel.Ev := none) : LM IOperand :=
  staticTable P (.members b) t (.table b.trait) e

/-- The record of the concrete type `t` (a static), as a byte pointer. -/
def staticRecord (t : Kernel.Ty) : LM IOperand := do
  let a ← staticTable P .record t (.record 0)
  let it ← liftM (typeOf P bytePtr)
  let tmp ← liftM (temp bytePtr)
  emit (.assign ⟨tmp, []⟩ (.pointerCast a it))
  pure (.read ⟨tmp, []⟩)

/-- The record of `t` for a call: a concrete type's static in a body at
closed types; else as a shared body has it (`record`). -/
def recordOf (t : Kernel.Ty) : LM IOperand := do
  if let .param n := t then
    if let some w := (← getThe Fx).opened.lookup n then return .read ⟨w.record, []⟩
  if (← getThe Fx).shared.isNone then
    if mentionsParam t then throwE (unsupported "a trait value")
    return ← staticRecord P t
  liftM (record P t)

def boundTable (name I : String) (args : List Kernel.Ty) : LM (Option Nat) := do
  let fx ← getThe Fx
  if let some w := fx.opened.lookup name then return if args.isEmpty then w.tables.lookup I else none
  pure (fx.shared.bind fun sh => sh.tables.lookup (name, I, args))

/-- What the shared body `g` needs as the member `m` of `I`. -/
def givenTo (I m g : String) : Except String Given := do
  pure (if (← traitDecl P I).defaults.lookup m == some g then .receiver else .implementation)

/-- The field of the member tables of `I` that leads to those arguments. -/
def Given.field (I : String) (need : Given) : Except String Nat := do
  let records := recordWords * (← traitDecl P I).assocs.length
  pure ((← runtimeMembers P I).length + records + (if need == .receiver then 1 else 0))

/-- The shared body that implements the member `m` of `I` at a receiver of
evidence `e` and the trait's arguments `args`, if one entry can call it at
every type of that implementation, and what it needs: a default can ask more of its receiver than the trait
does, and whether a type meets that is known only there. -/
def commonEntry (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (I m : String)
    (args : List Kernel.Ty) (e : Kernel.Ev) : Option (String × Option Given) := do
  let .impl name types _ reqs := e | none
  let d ← (traitDecl P I).toOption
  let (_, msig) ← d.members.find? (·.1 == m)
  let i ← P.implNamed name
  let (g, lead, given, evs) ← match i.members.lookup m with
    | some g => pure (g, i.typeParams, (types.take i.typeParams.length).map (normTy P), reqs)
    | none => do pure (← d.defaults.lookup m, d.lead, args, [e])
  let sig ← runtimeSig P g
  let own := msig.typeParams
  if sig.typeParams.length != lead.length + own.length || !shares g given evs then none
  -- One body can't borrow a `Merged` whose parts lie apart.
  if borrowsMerged P sig then none
  let tables := fun p => (boundRefs P p).map fun b => (b.trait, b.args)
  let same := fun (a, b) => TyParam.name a == TyParam.name b && tables a == tables b
  -- Each table is passed on in the place of the same trait's.
  let fits := fun (a, b) =>
    let of := (tables a).map (·.1)
    of.eraseDups.length == of.length && of == (tables b).map (·.1)
  if ((sig.typeParams.take lead.length).zip lead).all same &&
      ((sig.typeParams.drop lead.length).zip own).all fits then
    if lead.isEmpty then pure (g, none) else pure (g, some (← (givenTo P I m g).toOption))
  else none

/-- What the block of type arguments of the member table of `b` at `t` leads
to: the records of the types, then the member tables of their bounds, which
is how the shared bodies take them. `evs` is the evidence of the table. -/
def blockOf (b : Kernel.Bound) (t : Kernel.Ty) (evs : List Kernel.Ev) (need : Given) :
    Except String (List (Table × Kernel.Ty × List Kernel.Ev)) := do
  let (params, types, es) ← match need, evs with
    | .receiver, _ => do pure ((← traitDecl P b.trait).lead, t :: b.args, evs)
    | .implementation, .impl name types _ reqs :: _ => do
      let some i := P.implNamed name
        | throw (unsupported "a table of an implementation that is not declared")
      pure (i.typeParams, (types.take i.typeParams.length).map (normTy P), reqs)
    | .implementation, _ => throw (unsupported "a table without its implementation")
  let s ← bindTypes' params types
  let byParam := evidenceFor params es
  let tables := (params.zip types).flatMap fun (p, u) => (boundRefs P p).map fun r =>
    let e := broughtEv P p ((byParam.lookup p.name).getD []) r
    let r := boundAt P r params s byParam
    -- The table that leads here: its bound may be written with other indices.
    if need == .receiver && r.trait == b.trait && r.args == b.args then (Table.members b, u, evs)
    else (.members r, u, e.toList)
  pure (types.map (Table.record, ·, []) ++ tables)

/-- Like a static member table, except that an open witness supplies the
records and premises here. The table lives only for this call. -/
partial def tableOf (b : Kernel.Bound) (u : Kernel.Ty) (e : Option Kernel.Ev := none) : LM IOperand := do
  let .param name := u | do
    if mentionsParam u || b.args.any mentionsParam then
      throwE (unsupported "a bound at a type argument that is not a parameter")
    return ← tableAddress P b u e
  if let some table ← boundTable name b.trait b.args then return .read ⟨table, []⟩
  let some ev := e | throwE (unsupported "a bound the caller does not have")
  let I := b.trait
  let rt := RTy.table I
  let table ← liftM (temp rt)
  let addr ← addressOf ⟨table, []⟩ rt
  let members ← liftE (runtimeMembers P I)
  let mut used := []
  for ((m, _), k) in members.zipIdx do
    let some (g, need) := commonEntry P (fun g _ _ => !(forcedSpecialize P).contains g) I m (u :: b.args) ev
      | throwE (unsupported "a member that needs the concrete type of an opened witness")
    used := need.toList ++ used
    let key := s!"{I}.{m}<{g}><entry>"
    modifyThe Fx fun fx => if fx.callees.any (·.key == key) then fx else
      { fx with callees := fx.callees.push { name := g, types := [], key, kind := .entry I m } }
    emit (.assign ⟨table, [.field k]⟩ (.use (.function key)))
  let assocs := (← liftE (traitDecl P I)).assocs
  for (a, k) in assocs.zipIdx do
    let t := normTy P (.assoc I a (u :: b.args) [] [ev])
    let r ← recordOf P t
    let rp ← liftM (temp (.ptr (.record 0)))
    emit (.assign ⟨rp, []⟩ (.pointerCast r (← liftM (typeOf P (.ptr (.record 0))))))
    for j in [:recordWords] do
      emit (.assign ⟨table, [.field (members.length + recordWords*k+j)]⟩ (.use (.read ⟨rp, [.deref, .field j]⟩)))
  for given in [Given.implementation, .receiver] do
    let mut words := #[]
    if used.contains given then
      for (kind, t, es) in ← liftE (blockOf P b u [ev] given) do
        match kind with
        | .record => words := words.push (← recordOf P t)
        | .enum => throwE (unsupported "an enum's layout among type arguments")
        | .members goal =>
          let arg ← if given == .receiver && goal == b && t == u then pure (.read addr)
            else tableOf goal t es.head?
          let x ← liftM (temp bytePtr)
          emit (.assign ⟨x, []⟩ (.pointerCast arg (← liftM (typeOf P bytePtr))))
          words := words.push (.read ⟨x, []⟩)
    let word ← if words.isEmpty then noBytes P else do
      let block := RTy.array bytePtr words.size
      let tmp ← liftM (temp block)
      for (w, k) in words.toList.zipIdx do
        emit (.assign ⟨tmp, [.element (.literal k)]⟩ (.use w))
      byteAddress P (← addressOf ⟨tmp, []⟩ block)
    emit (.assign ⟨table, [.field (← liftE (Given.field P I given))]⟩ (.use word))
  pure (.read addr)

/-- What a call of the shared ABI passes: its arguments, and each lent place
with the part of a tuple made for the call that it gets its value from
afterwards. -/
structure SharedArgs where
  args : List IArg := []
  putBack : List (IPlace × IPlace) := []

def SharedArgs.push (a : SharedArgs) (o : IOperand) : SharedArgs :=
  { a with args := a.args ++ [.value o] }

/-- Copy back what a call wrote to the tuples made for it. -/
def putBackAll (parts : List (IPlace × IPlace)) : LM Unit := do
  for (part, field) in parts do
    emit (.assign part (.use (.read field)))

/-- The value of a call of the shared ABI made by `mk` from `args`, for a
callee whose result is declared `decl` and closed at `ret`: where `decl` is
generic, the result is written through an address passed last, `dest`
when the result is dynamic, else a temporary's. -/
def sharedResult (decl ret : Result KTm KTy) (dest : Option IOperand) (args : SharedArgs)
    (mk : List IArg → IValue) : LM IValue := do
  let (.owned decl, .owned ty) := (decl, ret)
    | throwE (unsupported "a value of a call that yields places")
  let as := args.args
  if !mentionsParam decl then
    if args.putBack.isEmpty then return mk as
    let r ← liftM (temp (← liftE (resultRty P ret)))
    emit (.assign ⟨r, []⟩ (mk as))
    putBackAll args.putBack
    return .use (.read ⟨r, []⟩)
  if ← liftM (isDyn ty) then
    let some d := dest | throwE (unsupported "a generic result with nowhere to go")
    let as := as ++ [.value d]
    if args.putBack.isEmpty then return mk as
    let u ← liftM (temp (.tuple []))
    emit (.assign ⟨u, []⟩ (mk as))
    putBackAll args.putBack
    return .use .unit
  let rt ← liftE (rty P ty)
  let (a, value) ← if rt.isRuntime then do
      -- A concrete result written through its address.
      let r ← liftM (temp rt)
      let ptr ← addressOf ⟨r, []⟩ rt
      pure (← byteAddress P ptr, IOperand.read ⟨r, []⟩)
    else pure (← noBytes P, .unit)
  let u ← liftM (temp (.tuple []))
  emit (.assign ⟨u, []⟩ (mk (as ++ [.value a])))
  putBackAll args.putBack
  pure (.use value)

/-- The parts of a tuple of places that lie apart. -/
def partsOf : PlaceL → LM (List Bind)
  | .group bs _ => pure bs
  | .split ps (.tuple ts ..) => pure ((ps.zip ts).map fun
    | (some p, t) => .place p t
    | (none, t) => .erased t)
  | _ => throwE (unsupported "lending a place that is not whole")

/-- A lent place of a concrete type, as a part of a tuple of places. -/
def partOf (p : PlaceL) : LM Bind := do
  match p with
  | .whole q t => do
    if (← liftE (rty P t)).isRuntime then pure (.place q t) else pure (.erased t)
  | .erased t => pure (.erased t)
  | .group _ t | .split _ t => do pure (.group (← partsOf p) t)
  | _ => throwE (unsupported "a non-concrete leaf of a borrowed tuple")

def Bind.ty : Bind → Kernel.Ty
  | .place _ t | .group _ t | .split _ t | .erased t | .dyn _ t => t

/-- One tuple of type `t` with the values of `parts`. Where they are lent
`&mut`, the call's caller copies them back. -/
def gather (mode : Mode) (parts : List Bind) (t : Kernel.Ty) (out : SharedArgs) :
    LM (IPlace × SharedArgs) := do
  let whole ← match ← readGroup P parts t with
    | some (.read whole) => pure whole
    | some o => do
      let whole : IPlace := ⟨← liftM (temp (.tuple [])), []⟩
      emit (.assign whole (.use o))
      pure whole
    | none => throwE (unsupported "a borrowed tuple without storage")
  pure (whole, if mode == .mut then { out with putBack := out.putBack ++ groupLeaves parts whole }
    else out)

/-- Nested tuples of places, without the proofs that their types take. -/
partial def grouped : Grouped KTm Bind → Bind
  | .leaf place => place
  | .node parts _ =>
    let parts := parts.map grouped
    .group parts (.tuple (parts.map Bind.ty))

/-- An argument for a parameter declared at type `decl` and closed at `t`,
of the shared ABI: as `arg` where `decl` is concrete; by address where it
is generic, a concrete argument spilled to a temporary first when passed
by value.

A lent tuple is one place per component, and the shared body takes the
address of one tuple. Each is copied into a tuple of its own and, where lent
`&mut`, copied back after the call. -/
def declaredArg (mode : Mode) (decl t : Kernel.Ty) (a : Arg KTm KTy) (out : SharedArgs) :
    LM SharedArgs := do
  let a := dropped mode a
  if !mentionsParam decl then return { out with args := out.args ++ (← arg P mode t a) }
  if ← liftM (isDyn t) then return { out with args := out.args ++ (← sharedArg P mode t a) }
  let rt ← liftE (rty P t)
  if !rt.isRuntime then return out.push (← noBytes P)
  let (q, out) ← match a with
    | .mem .. | .memAt .. | .part .. | .addr .. =>
      throwE (unsupported "an operand of an instruction for a function")
    | .val o => do
      let some v ← operand P o | throwE (unsupported "a value of a generic type with no content")
      let tmp ← liftM (temp rt)
      emit (.assign ⟨tmp, []⟩ (.use v))
      pure (IPlace.mk (.local tmp) [], out)
    | .shr p | .mut p => do
      match ← place P p with
      | .whole q _ => pure (q.ir, out)
      | apart =>
        if partless t then return out.push (← noBytes P)
        gather P mode (← partsOf apart) t out
    | .shrs ps | .muts ps _ => do
      gather P mode (← ps.mapM fun p => do partOf P (← place P p)) t out
    | .group ps shape proofs => do
      let leaves ← ps.mapM fun p => do partOf P (← place P p)
      let some (.group parts _) := (groupPlaces shape proofs leaves).map grouped
        | throwE (unsupported "a tuple of places of another shape")
      gather P mode parts t out
  let ptr ← addressOf q rt
  pure (out.push (← byteAddress P ptr))

/-- The end of the dynamic value at the address in `l`, of type `t`
(`core.ctx.drop`): a call of the drop entry of `t`'s record. -/
def dropDyn (l : Nat) (t : Kernel.Ty) : LM IValue := do
  let r ← liftM (record P t)
  let rp ← liftM (temp (.ptr (.record 0)))
  let it ← liftM (typeOf P (.ptr (.record 0)))
  emit (.assign ⟨rp, []⟩ (.pointerCast r it))
  pure (.callPtr (.read ⟨rp, [.deref, .field 2]⟩) [.value r, .value (.read ⟨l, []⟩)])

/-- The end of each part `ts`, at offsets `offs` in the dynamic value at the
address in `x`, that may have cleanup, in order. -/
def dropParts (x : Nat) (ts : List Kernel.Ty) (offs : List (Option IOperand)) : LM (List IStmt) := do
  let mut out := []
  for (u, off) in ts.zip offs do
    let some off := off | continue
    let skip ← if ← liftM (isDyn u) then pure (isPlain P u) else do pure !(← liftM (cleanup P u))
    if skip then continue
    let step : LM IStmt := do
      let value ← match ← dynPart P x off u with
        | .dyn p u => dropDyn P p u
        | .whole q u => do pure (IValue.call (← liftM (glue P u)) [.mutable q.ir])
        | _ => throwE "erasure: a part is dynamic or whole"
      let tmp ← liftM (temp (.tuple []))
      pure (.assign ⟨tmp, []⟩ value)
    let (s, pre) ← liftM (step.run #[])
    out := out ++ pre.toList ++ [s]
  pure out

def setName (x : String) (b : Bind) : LM Unit :=
  modifyThe Fx fun fx => { fx with names := (x, b) :: fx.names }

/-- The arguments of `f`, a shared `drop`, that lend what it
borrows besides the value, `lent`, none of which has a permission in it. -/
def lendNothings (f : String) (lent : List (Mode × Kernel.Ty)) : LM (List IArg) := do
  let some sig := sharedSig P f
    | throwE (unsupported "a call of a function the program does not declare")
  let mut out := []
  for ((_, _, decl), (mode, t), i) in (sig.params.drop 1).zip lent.zipIdx do
    if mentionsParam decl then out := out ++ [.value (← noBytes P)]
    else
      let x := s!"$dropped{i + 1}"
      setName x (nothingOf t)
      out := out ++ (← arg P mode t (if mode == .mut then .mut (.loc x) else .shr (.loc x)))
  return out

/-- The shared glue's work on the dynamic value at the address in `x`, of
type `t`: its `Drop` implementation's function, through its shared body;
else the end of each part that may have cleanup, in order; for an enum,
those of the variant it holds. -/
def glueDyn (x : Nat) (t : Kernel.Ty) : LM IStmt := do
  if let some (f, args, es) := dropFn P t then
    let some sig := runtimeSig P f
      | throwE (unsupported "a call of a function the program does not declare")
    let mut out := []
    for u in args do
      out := out ++ [IArg.value (← liftM (record P u))]
    -- The drop takes the type's own parameters with its bounds
    -- (`core.check.drop-def`), whose tables the glue loaded.
    let subst ← liftE (bindTypes' sig.typeParams args)
    for (p, u) in sig.typeParams.zip args do
      for b in boundRefs P p do
        let .param name := u | throwE (unsupported "a bound at a type argument that is not a parameter")
        let some table := (← liftM (sh)).tables.lookup (name, b.trait,
            (boundAt P b [] subst [] (← getThe Fx).scope).args)
          | throwE (unsupported "a bound the caller does not have")
        out := out ++ [.value (.read ⟨table, []⟩)]
    out := out ++ [.value (.read ⟨x, []⟩)]
    let some lent := dropsFreely P f args es (← getThe Fx).scope | return .block []
    let (lentArgs, pre) ← liftM ((lendNothings P f lent).run #[])
    let g ← liftM (sharedCallee f)
    let u ← liftM (temp (.tuple []))
    let call := IStmt.assign ⟨u, []⟩ (.call g (out ++ lentArgs))
    return if pre.isEmpty then call else .block (pre.toList ++ [call])
  -- The length selects the glue. The record supplies the stride and
  -- drop entry of the element, even when its size is zero.
  if let .array elem (.lit n) := t then
    let (stride, _) ← liftM (witness P elem)
    return ← liftM (arrayLoop n fun i => do
      let off ← temp (← wordR)
      let step := IStmt.assign ⟨off, []⟩ (.prim .mul .proved (.read ⟨i, []⟩) stride)
      let (work, _) ← (dropParts P x [elem] [some (.read ⟨off, []⟩)]).run #[]
      return .block (step :: work))
  let ly ← liftM (layout P t)
  match t with
  | .tuple ts .. => return .block (← dropParts P x ts ly.fields)
  | .named n _ _ _ =>
    if P.structs.any (·.name == n) then
      let fs ← liftE (structFields P t)
      return .block (← dropParts P x (fs.map (·.2)) ly.fields)
    -- A union stores no tag, so no program can end one that may need cleanup
    -- (`types.union`). Its type's record still has an entry.
    if P.enums.any fun d => d.name == n && d.union then return .block []
    let vs ← liftE (enumVariants P t)
    let (tag, pre) ← liftM ((dynTag P x ly).run #[])
    let mut arms := []
    for ((_, ts), vi) in vs.zipIdx do
      arms := arms ++ [(vi, IStmt.block (← dropParts P x ts ly.variants[vi]!))]
    -- The last arm is the `else` of a test of each other's tag.
    let mut chain := match arms.getLast? with
      | some (_, a) => a
      | none => .block []
    for (vi, arm) in arms.dropLast.reverse do
      let is ← liftM (temp .bool)
      chain := .block [.assign ⟨is, []⟩ (.prim .eq .checked (.read ⟨tag, []⟩) (ly.tagValue vi)),
        .ite (.read ⟨is, []⟩) arm chain]
    return .block (pre.toList ++ [chain])
  | _ => throwE (unsupported "the drop of a value of this generic type")

/-- A layout that uses an opened witness belongs at the call, after the
opening loads the record. Give the computation a private prologue and
discard its caches at scope exit, also in a specialized caller. -/
def atOpening {α : Type} (compute : FxM α) : LM α := do
  let fx ← getThe Fx
  let base : Shared := fx.shared.getD {
    params := [], records := [], tables := [], out := none, mark := 0, result := .tuple [] }
  let records := fx.opened.map (fun (n, w) => (n, w.record)) ++ base.records
  modifyThe Fx fun f => { f with shared := some { base with records, prologue := #[], layouts := [], spares := [], built := [] } }
  let value ← liftM compute
  let localCode := (← liftM sh).prologue
  modifyThe Fx fun f => { f with shared := fx.shared }
  for stmt in localCode do emit stmt
  pure value

/-- In a specialized caller the opening supplies records only at the call
site. Build the compound record in the caller's frame for this call alone.
A package that can escape must still carry static or forwarded records. -/
partial def callRecord (t : Kernel.Ty) : LM IOperand := do
  let fx ← getThe Fx
  let opened := anyComponent (fun | .param n => (fx.opened.lookup n).isSome | _ => false) t
  if (fx.shared.isSome && !opened) || (t matches .param _) then return ← liftM (record P t)
  if !mentionsParam t then return ← staticRecord P t
  let all ← match t with
    | .named _ args .. => pure args
    | .tuple ts .. => pure ts
    | .array elem _ => pure [elem]
    | .ptr _ => pure []
    | _ => throwE (unsupported "a compound record containing an opened type")
  let (size, align) ← atOpening (witness P t)
  let mut recs := []
  for u in all.filter (!·.isConst) do
    recs := recs ++ [← callRecord u]
  let s := ((declParams P t).map (·.name)).zip all
  let held := match t with | .named _ _ _ es => es | _ => []
  let es := evidenceFor (declParams P t) (← liftM (held.mapM (closeEv P)))
  for (p, u) in (declParams P t).zip all do
    for b in boundRefs P p do
      let e := broughtEv P p ((es.lookup p.name).getD []) b
      let b := boundAt P b (declParams P t) s es (← getThe Fx).scope
      let table ← tableOf P b u e
      let x ← liftM (temp bytePtr)
      emit (.assign ⟨x, []⟩ (.pointerCast table (← liftM (typeOf P bytePtr))))
      recs := recs ++ [.read ⟨x, []⟩]
  let drop ← liftM (recordDropDyn P t)
  let spare := (← atOpening (spares P t)) ++ [← liftM (integerWord P t)]
  let rt := RTy.record recs.length
  let rec ← liftM (temp rt)
  for (value, i) in ([size, align, drop] ++ spare).zipIdx do
    emit (.assign ⟨rec, [.field i]⟩ (.use value))
  if !recs.isEmpty then emit (.assign ⟨rec, [.field recordWords]⟩ (.array recs))
  byteAddress P (← addressOf ⟨rec, []⟩ rt)

/-- The address of the words of the enum `t`, for a shared body. -/
def enumArg (t : Kernel.Ty) : LM IOperand := do
  let words ← liftE (enumWordsRty P t)
  if !mentionsParam t then return ← staticTable P .enum t words
  let fx ← getThe Fx
  if let some l := fx.shared.bind (·.enums.lookup (tyKey t)) then return .read ⟨l, []⟩
  let address : FxM IOperand := do
    let .computed table .. := (← layout P t).tag
      | throw (EraseError.of (unsupported "an enum with a declared tag"))
    let to ← temp (.ptr words)
    entry (.assign ⟨to, []⟩ (.address table))
    pure (.read ⟨to, []⟩)
  if fx.shared.isSome && fx.opened.isEmpty then liftM address else atOpening address

/-- The arguments of a call of `sig`'s shared body at `types`: their
records, their bounds' member tables, then the arguments by the declared
types. Also `sig`'s result closed at `types`. -/
def sharedFnArgs (sig : FnSig KTm KTy) (types : List Kernel.Ty) (as : List (Arg KTm KTy))
    (evs : List Kernel.Ev := []) : LM (Result KTm KTy × SharedArgs) := do
  let s ← liftE (bindTypes sig.typeParams types)
  let byParam := evidenceFor sig.typeParams evs
  let scope := (← getThe Fx).scope
  let (params, ret) := closeSigEv P sig sig.typeParams s byParam scope
  let mut out : SharedArgs := {}
  for t in types do
    out := out.push (← callRecord P t)
  for (p, t) in sig.typeParams.zip types do
    for b in boundRefs P p do
      let e := broughtEv P p ((byParam.lookup p.name).getD []) b
      out := out.push (← tableOf P (boundAt P b sig.typeParams s byParam scope) t e)
  for t in sharedEnums P sig do
    out := out.push (← enumArg P (normTy { P with scope } (P.substTyEv s [] byParam sig.typeParams t)))
  if params.length != as.length then
    throwE (unsupported "a call with the wrong number of arguments")
  -- The shared body's ABI follows the declared types: a parameter of
  -- generic type comes by address, even where this call's argument is of a
  -- concrete type.
  for (((_, _, decl), (_, mode, t)), a) in (sig.params.zip params).zip as do
    out ← declaredArg P mode decl t a out
  pure (ret, out)

/-- The value of a call of the shared body of `g`, declared `sig`, at
`types` and the evidence `evs` for its bounds there. -/
def callSharedFn (g : String) (sig : FnSig KTm KTy) (types : List Kernel.Ty) (evs : List Kernel.Ev)
    (as : List (Arg KTm KTy)) (dest : Option IOperand) : LM IValue := do
  let (ret, out) ← sharedFnArgs P sig types as evs
  let id ← liftM (sharedCallee g)
  sharedResult P sig.ret ret dest out (.call id)

/-- One place yielded through the shared ABI, as its caller sees it: a
typed pointer to it, a byte pointer where its type is dynamic for the
caller, or nothing where it has no bytes. -/
inductive Yielded where
  | typed (l : Nat)
  | dyn (l : Nat)
  | erased

/-- The places a shared body yielded into `r` (of `sharedPlacesRty` at
`decl`), each as seen at its type `closed` in the caller. -/
def yielded (r : Nat) (decl closed : List (Bool × Kernel.Ty)) : LM (List Yielded) := do
  let mut runtime := []
  for (_, d) in decl do
    -- `rty` only at a concrete type: a generic one is always present.
    let present ← if mentionsParam d then pure true else do pure (← liftE (rty P d)).isRuntime
    runtime := runtime ++ [present]
  let several := (runtime.filter id).length != 1
  let mut out := []
  let mut i := 0
  for (((_, d), (_, t)), present) in (decl.zip closed).zip runtime do
    if !present then
      out := out ++ [Yielded.erased]
      continue
    let field : IPlace := if several then ⟨r, [.field i]⟩ else ⟨r, []⟩
    i := i + 1
    if !mentionsParam d then
      let rt ← liftE (rty P t)
      let l ← liftM (temp (.ptr rt))
      emit (.assign ⟨l, []⟩ (.use (.read field)))
      out := out ++ [Yielded.typed l]
      continue
    let b ← liftM (temp bytePtr)
    emit (.assign ⟨b, []⟩ (.use (.read field)))
    if ← liftM (isDyn t) then
      out := out ++ [Yielded.dyn b]
      continue
    let rt ← liftE (rty P t)
    if rt.isRuntime then out := out ++ [Yielded.typed (← typedPointer P b rt)]
    else out := out ++ [Yielded.erased]
  pure out

/-- Drop a payload in the scope of its witnesses. Each dependent field
uses the same records. Closed fields keep their ordinary glue. -/
partial def payloadDrop (t : Kernel.Ty) (p : Place KTm KTy) : LM IValue := do
  unless ← liftM (cleanup P t) do return .use .unit
  if !mentionsParam t then
    let .whole q _ ← place P p | throwE (unsupported "a drop of a place that is not whole")
    return .call (← liftM (glue P t)) [.mutable q.ir]
  if let some (g, args, es) := dropFn P t then
    let some d := sharedSig P g
      | throwE (unsupported "a call of a function the program does not declare")
    let (_, out) ← sharedFnArgs P d args [.mut p] es
    return .call (← liftM (sharedCallee g)) out.args
  if let .array elem len := t then
    let .lit n := len | throwE (unsupported "an unsubstituted const parameter")
    let .whole path _ ← place P p | throwE (unsupported "a drop of a place that is not whole")
    let loopStmt ← liftM (arrayLoop n fun i => do
      let names := (← get).names
      let key := s!"$element{i}"
      let atIndex := path.then (.element (.local i))
      modify fun fx => { fx with names := (key, .place atIndex elem) :: names }
      let (call, pre) ← (payloadDrop elem (.loc key)).run #[]
      modify fun fx => { fx with names }
      let x ← temp (.tuple [])
      return .block (pre.toList ++ [.assign ⟨x, []⟩ call]))
    emit loopStmt
    return .use .unit
  if let .named n .. := t then
    if P.enums.any (·.name == n) then
      let .whole path _ ← place P p | throwE (unsupported "a drop of an enum without a place")
      let mut arms := []
      for ((v, fields), vi) in (← liftE (enumVariants P t)).zipIdx do
        let mut work : List IStmt := []
        for (field, i) in fields.zipIdx do
          if ← liftM (cleanup P field) then
            let part := Place.field (.payload p v) (toString i)
            let (call, pre) ← liftM ((payloadDrop field part).run #[])
            let u ← liftM (temp (.tuple []))
            work := work ++ pre.toList ++ [.assign ⟨u, []⟩ call]
        arms := arms ++ [(vi, IStmt.block work)]
      emit (.casePlace path.ir arms)
      return .use .unit
  let fields ← match t with
    | .tuple ts .. => pure (ts.zipIdx.map fun (u, i) => (toString i, u))
    | .named .. => liftE (structFields P t)
    | _ => throwE (unsupported "a drop of an opened payload")
  for (f, u) in fields do
    if ← liftM (cleanup P u) then
      let call ← payloadDrop u (.field p f)
      let x ← liftM (temp (.tuple []))
      emit (.assign ⟨x, []⟩ call)
  return .use .unit

/-- A call that the shared ABI carries: at dynamic type arguments, or of a
member through a bound. Nothing for any other call. `dest` is where a
dynamic result goes. -/
def callShared (f : Target KTm KTy) (as : List (Arg KTm KTy)) (dest : Option IOperand) :
    LM (Option IValue) := do
  let fx ← getThe Fx
  if fx.shared.isNone && fx.opened.isEmpty then return none
  let types ← f.types.mapM fun t => liftM (closeTy P t)
  match f.callee with
  | .member I targs m _ => do
    let targs ← targs.mapM fun t => liftM (closeTy P t)
    let some (.param name) := targs.head? | return none
    if fx.shared.isNone && !types.isEmpty then throwE (unsupported "a trait value")
    let ev ← f.evidence.head?.mapM fun e => liftM (closeEv P e)
    let .read ⟨.local table, []⟩ ← tableOf P {trait := I, args := targs.tail} (.param name) ev
      | throwE (unsupported "a member call through a bound not declared")
    let members ← liftE (runtimeMembers P I)
    let some k := members.findIdx? (·.1 == m)
      | throwE (unsupported "a member its trait does not declare")
    let some (_, msig) := members[k]? | throwE (unsupported "a member its trait does not declare")
    let own ← liftE (bindTypes msig.typeParams types)
    let s := (← liftE (traitSubst P I targs)) ++ own
    let own ← (f.ownEvidence msig.typeParams).mapM fun e => liftM (closeEv P e)
    let byParam := evidenceFor msig.typeParams own
    let scope := (← getThe Fx).scope
    let (params, ret) := closeSigEv P msig msig.typeParams s byParam scope
    -- The table, then the member's own type arguments: records, then tables.
    let mut out : SharedArgs := SharedArgs.push {} (.read ⟨table, []⟩)
    for u in types do
      out := out.push (← callRecord P u)
    for (p, u) in msig.typeParams.zip types do
      for b in boundRefs P p do
        let e := broughtEv P p ((byParam.lookup p.name).getD []) b
        out := out.push (← tableOf P (boundAt P b msig.typeParams s byParam scope) u e)
    if params.length != as.length then
      throwE (unsupported "a call with the wrong number of arguments")
    for (((_, _, d), (_, mode, t)), a) in (msig.params.zip params).zip as do
      out ← declaredArg P mode d t a out
    let entry : IOperand := .read ⟨table, [.deref, .field k]⟩
    pure (some (← sharedResult P msig.ret ret dest out (.callPtr entry)))
  | .fn g => do
    if !types.any mentionsParam then return none
    -- An erased call has no shared ABI even at an open type argument.
    -- Leave it to targetEv, as for a call at a concrete type (fn.erase).
    let some sig := sharedSig P g | return none
    if fx.shared.isNone && sig.intrinsic.isSome then
      -- After a move out of Any, the payload dies separately. Its
      -- destructor receives the records loaded by that opening.
      if sig.intrinsic matches some .drop then
        if let ([t], [.val (.move p)]) := (types, as) then
          if ← liftM (isDyn t) then
            if let .dyn l _ ← place P p then return some (← dropDyn P l t)
          return some (← payloadDrop P t p)
      throwE (unsupported "a primitive operation on an opened type")
    -- `drop<T>(move p)` (`core.ctx.drop`): the drop entry of `T`'s record
    -- on `p`.
    if sig.intrinsic matches some .drop then
      let ([t], [.val o]) := (types, as) | throwE (unsupported "a drop of other than one value")
      let l ← dynSource P o
      return some (← dropDyn P l t)
    if let some (.mem op) := sig.intrinsic then
      if op == .common || op == .transmute || op == .coerce || op == .zeroed then return some (← transmute P types as dest)
      -- The pointer selects the layout, independently of the extra
      -- type arguments for the Corp and its stake.
      if op matches .load | .take | .store | .offset then
        let s ← liftE (bindTypes sig.typeParams types)
        let (params, _) := closeSig P sig s fx.scope
        let some (_, _, .ptr t) := params.head?
          | throwE (unsupported "a memory operation without a pointer")
        return some (← memDyn P op [t] sig.ret as dest)
      return some (← memDyn P op types sig.ret as dest)
    if sig.intrinsic.isSome then throwE (unsupported "a primitive operation at a type parameter")
    let evs ← f.evidence.mapM fun e => liftM (closeEv P e)
    pure (some (← callSharedFn P g sig types evs as dest))

def call (f : Target KTm KTy) (as : List (Arg KTm KTy)) : LM (Option IValue) := do
  if let some v ← callShared P f as none then return some v
  let some (g, types, evs, params, ret, i) ← targetEv P f | pure none
  if (← getThe Fx).shares g types evs then
    let some sig := sharedSig P g
      | throwE (unsupported "a call of a function the program does not declare")
    return some (← callSharedFn P g sig types evs as none)
  -- `drop<T>(move p)` at a concrete `T` (`core.ctx.drop`): a call of `T`'s
  -- drop glue on `p`, or nothing for a type with no cleanup. The `drop` of a
  -- type that is `Discard` is that too: what it is lent has no parts, and it
  -- gives as many units as the member's result has parts.
  if i == some .drop || g == Kernel.discardDropName then
    let ([t], .val (.move p) :: _) := (types, as)
      | throwE (unsupported "a drop of something other than a moved place")
    let value ← if !(← liftM (cleanup P t)) then pure (.use .unit) else do
      let .whole path _ ← place P p | throwE (unsupported "a drop of a place that is not whole")
      pure (.call (← liftM (glue P t)) [.mutable path.ir])
    let .owned R := ret | throwE (unsupported "a drop that yields a place")
    let .tuple us@(_ :: _) .. := R | return some value
    let done ← liftM (temp (.tuple []))
    emit (.assign ⟨done, []⟩ value)
    return some (.struct (← liftE (rty P R)).show (us.map fun _ => .unit))
  -- `size_of<T>()`, `align_of<T>()` (`mach.value`): constants of `T`'s
  -- layout; a type with no runtime part has size 0 and alignment 1.
  if let some (.mem op) := i then
    if op == .common || op == .transmute || op == .coerce || op == .zeroed then return some (← transmute P types as none)
    if op == .sameType then
      let [a, b] := types | throwE (unsupported "a type comparison needs two types")
      let some x := TypeKey.genc ktmKeys a | throwE (unsupported "the first type has no key")
      let some y := TypeKey.genc ktmKeys b | throwE (unsupported "the second type has no key")
      return some (.use (.bool (x == y)))
    if op matches .sizeOf | .alignOf | .viewStride then
      let [t] := types | throwE (unsupported "a layout query without its type")
      if op == .viewStride && (viewElement t).isNone then return some (.use (← liftM (wordC 1)))
      let layoutTy := if op == .sizeOf then t else (viewElement t).getD t
      let op := if op == .viewStride then MemOp.sizeOf else op
      let rt ← liftE (rty P layoutTy)
      if !rt.isRuntime then return some (.use (← liftM (wordC (if op == .sizeOf then 0 else 1))))
      let it ← liftM (typeOf P rt)
      return some (.use (if op == .sizeOf then .sizeOf it else .alignOf it))
  let (as, back) ← callArgs P g params as
  if let some i := i then return some (← intrinsic P i (params.map (·.2.2)) ret as)
  let result := IValue.call (← liftM (callee P g types evs)) as
  pure (some (← writtenBack result (← liftE (resultRty P ret)) back))

/-- The one value of a type whose values exist only in checking. -/
def zero (t : Kernel.Ty) : LM (Option IValue) := do
  let rt ← liftE (rty P t)
  match rt, t with
  | .erased, _ => pure none
  | .tuple [] .., _ => pure (some (.use .unit))
  | .tuple _ .., _ => pure (some (.struct rt.show []))
  | .named .., .named n _ _ _ =>
    if P.structs.any (·.name == n) then
      let fs ← liftE (structFields P t)
      if fs.any (fun f => match rty P f.2 with | .ok r => r.isRuntime | _ => false) then
        throwE (unsupported "an erased call whose result has runtime fields")
      pure (some (.struct rt.show []))
    else throwE (unsupported "an erased call with a runtime result")
  | _, _ => throwE (unsupported "an erased call with a runtime result")

/-- A closed struct and its common payload have distinct nominal IR
types even when all their fields agree. Rebuild enclosing tuples too. -/
partial def packageBody (body : Kernel.Ty) (v : IOperand) : LM IOperand := do
  if !mentionsParam body then return v
  let rt ← liftE (rty P body)
  if body matches .ptr (.param _) then
    let it ← liftM (typeOf P rt)
    let tmp ← liftM (temp rt)
    emit (.assign ⟨tmp, []⟩ (.pointerCast v it))
    return .read ⟨tmp, []⟩
  if let .array elem len := body then
    let .lit n := len | throwE (unsupported "an unsubstituted const parameter")
    let .read path := v | throwE (unsupported "a compound payload without a place")
    let dst ← liftM (temp rt)
    let loopStmt ← liftM (arrayLoop n fun i => do
      let ix := Proj.element (.local i)
      let src := IOperand.read { path with path := path.path ++ [ix] }
      let (part, pre) ← (packageBody elem src).run #[]
      return .block (pre.toList ++ [.assign ⟨dst, [ix]⟩ (.use part)]))
    emit loopStmt
    return .read ⟨dst, []⟩
  if let .named n .. := body then
    if P.enums.any (·.name == n) then
      let .read path := v | throwE (unsupported "an enum payload without a place")
      let dst ← liftM (temp rt)
      let mut arms := []
      for ((_, fields), vi) in (← liftE (enumVariants P body)).zipIdx do
        let mut parts : List IOperand := []
        let mut work : List IStmt := []
        for field in fields do
          if (← liftE (rty P field)).isRuntime then
            let src := IOperand.read { path with path := path.path ++ [.payload vi parts.length] }
            let (part, pre) ← liftM ((packageBody field src).run #[])
            work := work ++ pre.toList
            parts := parts ++ [part]
        let arm := IStmt.block (work ++ [.assign ⟨dst, []⟩ (.enum rt.show vi parts)])
        arms := arms ++ [(vi, arm)]
      emit (.casePlace path arms)
      return .read ⟨dst, []⟩
  let fields ← match body with
    | .named .. => do pure ((← liftE (structFields P body)).map Prod.snd)
    | .tuple ts .. => pure ts
    | _ => throwE (unsupported "a compound payload containing an opened type")
  let .read path := v | throwE (unsupported "a compound payload without a place")
  let mut parts : List IOperand := []
  for field in fields do
    if (← liftE (rty P field)).isRuntime then
      let p : IPlace := ⟨path.root, path.path ++ [.field parts.length]⟩
      parts := parts ++ [← packageBody field (.read p)]
  let tmp ← liftM (temp rt)
  emit (.assign ⟨tmp, []⟩ (.struct rt.show parts))
  return .read ⟨tmp, []⟩

/-- The variants of an enum of nothing and one pointer, by their positions:
the one of nothing, the other, and the pointer's type. -/
def pointerVariants (t : Kernel.Ty) : Except String (Nat × Nat × RTy) := do
  let vs ← enumVariants P t
  let (some none_, some some_) := (vs.findIdx? (·.2.isEmpty), vs.findIdx? (!·.2.isEmpty))
    | throw (unsupported "a pointer of a type that is none")
  pure (none_, some_, ← rty P ((vs[some_]?.bind (·.2.head?)).getD (.tuple [])))

def value (r : RVal KTm KTy) (t : Kernel.Ty) : LM (Option IValue) := do
  match r with
  | .term _ => return none
  | .use o => return (← operand P o).map IValue.use
  -- `logic.transport` changes only logical indices: the value is `o`'s
  | .transport o _ _ => return (← operand P o).map IValue.use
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
    match pt with
    | .fnPtr modes params _ =>
      let ps := (modes.zip params).map fun (m, t) => ("", m, t)
      pure (some (.callPtr fp (← args P ps as)))
    | .externFn modes params ret => do
      let (as, back) ← pointerArgs P (modes.zip params) as
      let call := IValue.call (← liftM (foreignCallee P pt)) (.value fp :: as)
      pure (some (← writtenBack call (← liftE (rty P ret)) back))
    | _ => throwE (unsupported "a call through a value not a function pointer")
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
    -- a Phantom struct has no runtime value (`erase.phantom`)
    if !rt.isRuntime then return none
    pure (some (.struct rt.show ops))
  | .variant ty v fields _ => do
    let ty ← liftM (closeTy P ty)
    if !(← liftE (rty P ty)).isRuntime then return none
    let vs ← liftE (enumVariants P ty)
    let some vi := vs.findIdx? (·.1 == v)
      | throwE (unsupported "a variant its enum does not declare")
    let ops ← operands P fields
    let rt ← liftE (rty P ty)
    pure (some (.enum rt.show vi ops))
  | .tuple elems .. => do
    let rt ← liftE (rty P t)
    -- a dependent tuple's logical components are in its type but not
    -- among its operands
    if rt matches .tuple [] then pure (some (.use .unit))
    else pure (some (.struct rt.show (← operands P elems)))
  | .array _ elems => return some (.array (← operands P elems))
  | .repeated o _ => do
    match ← operand P o with
    | some o =>
      -- The producer is a preceding statement. At length zero keep
      -- that statement and emit the same literal as for [].
      if (← liftE (rty P t)) matches .array _ 0 then pure (some (.array []))
      else pure (some (.arrayRepeat o))
    | none => throwE (unsupported "an array of logical values")
  | .addr q => do
    let some l := (← getThe Fx).pointers.lookup q | throwE (unsupported "the address of a place")
    pure (some (.pointerAddress (.read ⟨l, []⟩)))
  | .addrOf p => do
    let .whole path t ← place P p | throwE (unsupported "the address of a pointer in a split place")
    let p := path.ir
    if t matches .ptr _ then return some (.pointerAddress (.read p))
    let (none_, some_, held) ← liftE (pointerVariants P t)
    let q ← liftM (temp held)
    let out ← liftM (temp (.int 64 false))
    emit (.case (.read p) [(some_, [q], .assign ⟨out, []⟩ (.pointerAddress (.read ⟨q, []⟩))),
      (none_, [], .assign ⟨out, []⟩ (.use (.integer 64 false 0)))])
    pure (some (.use (.read ⟨out, []⟩)))
  -- an enum of nothing and a pointer is nothing at 0 (`core.rval.ptr`)
  | .ptr _ p _ _ => do
    let some o ← operand P (.copy p) | throwE (unsupported "a pointer from no number")
    let t ← liftM (closeTy P t)
    if t matches .ptr _ then return some (.addressPointer o)
    let (none_, some_, held) ← liftE (pointerVariants P t)
    let rt ← liftE (rty P t)
    let p ← liftM (temp held)
    let null ← liftM (temp .bool)
    let out ← liftM (temp rt)
    emit (.assign ⟨p, []⟩ (.addressPointer o))
    emit (.assign ⟨null, []⟩ (.isNull (.read ⟨p, []⟩)))
    emit (.ite (.read ⟨null, []⟩) (.assign ⟨out, []⟩ (.enum rt.show none_ []))
      (.assign ⟨out, []⟩ (.enum rt.show some_ [.read ⟨p, []⟩])))
    pure (some (.use (.read ⟨out, []⟩)))
  | .len p => do
    let .whole path source ← place P p
      | throwE (unsupported "the length of a place that is not whole")
    if let .array _ (.lit n) := source then
      return some (.use (← liftM (wordC n)))
    let .int w _ _ := t | throwE (unsupported "a length that is not an integer")
    pure (some (.len path.ir w))
  | .replace p o => do
    -- `core.check.replace`: `o` first, then the old cells out and `o`'s in.
    let v ← operand P o
    match ← place P p with
    | .whole path _ => do
      let old ← liftM (temp (← liftE (rty P t)))
      emit (.assign ⟨old, []⟩ (.use (.read path.ir)))
      if let some v := v then emit (.assign path.ir (.use v))
      pure (some (.use (.read ⟨old, []⟩)))
    | .split parts pt => do
      -- a split tuple: the old components gathered, then `o`'s written
      -- into them one by one, as a write to the split place does
      let rt ← liftE (rty P pt)
      -- the unit value has no cells to exchange
      if rt matches .tuple [] then return some (.use .unit)
      let ins := parts.filterMap id
      let old ← liftM (temp rt)
      emit (.assign ⟨old, []⟩ (.struct rt.show (ins.map fun q => IOperand.read q.ir)))
      if let some v := v then
        let tmp ← liftM (temp rt)
        emit (.assign ⟨tmp, []⟩ (.use v))
        for (part, i) in ins.zipIdx do
          emit (.assign part.ir (.use (.read ⟨tmp, [.field i]⟩)))
      pure (some (.use (.read ⟨old, []⟩)))
    | .group bs pt => do
      let some old ← readGroup P bs pt | pure none
      if let some v := v then
        let tmp ← liftM (temp (← liftE (rty P pt)))
        emit (.assign ⟨tmp, []⟩ (.use v))
        for (leaf, field) in groupLeaves bs ⟨tmp, []⟩ do
          emit (.assign leaf (.use (.read field)))
      pure (some (.use old))
    | .erased _ => pure none
    | _ => throwE (unsupported "replacing a place that is not whole")
  | .anyMk T ws _ evs o =>
    if t.isLogical then return none
    let rt ← liftE (rty P t)
    let .package payloadTy groups := rt | throwE (unsupported "a trait value")
    -- a Phantom payload has no field (`erase.phantom`): the package is its
    -- witnesses alone
    let mut fields := []
    if payloadTy.isRuntime then
      let some payload ← operand P o | throwE (unsupported "a trait value")
      let .any _ _ body := t | throwE (unsupported "a trait value")
      fields := [← packageBody P body payload]
    -- each binder's evidence, one per bound it declares (`core.any.dyn`)
    let binders := match T with
      | .any bs _ _ => (P.inAny bs).scope.drop P.scope.length
      | _ => []
    let evs ← liftM (evs.mapM (closeEv P))
    let (perBinder, _) := binders.foldl (fun (acc, rest) p =>
      (acc ++ [rest.take p.bounds.length], rest.drop p.bounds.length)) (([] : List (List Kernel.Ev)), evs)
    for ((w, group), k) in (ws.zip groups).zipIdx do
      let u ← liftM (closeTy P w)
      let recPtr ← match u with
        | .param n => do
          let some opened := (← getThe Fx).opened.lookup n | throwE (unsupported "a trait value")
          pure (IOperand.read ⟨opened.record, []⟩)
        | _ => staticRecord P u
      fields := fields ++ [recPtr]
      for i in group do
        let e := match binders[k]?, perBinder[k]? with
          | some p, some es => broughtEv P p es { trait := i }
          | _, _ => none
        if let .param n := u then
          if (← boundTable n i []).isNone then throwE (unsupported "repacking an opened witness with a new bound")
        fields := fields ++ [← tableOf P { trait := i } u e]
    return some (.struct rt.show fields)

/-- Write operand `o` of type `t` at `off` bytes past the address in `l`. -/
def writePart (l : Nat) (off : IOperand) (t : Kernel.Ty) (o : Operand KTm KTy) : LM Unit := do
  if ← liftM (isDyn t) then
    let src ← dynSource P o
    let dst ← offsetL l off (.int 8 false)
    let (size, _) ← liftM (witness P t)
    emit (.copyBytes (.read ⟨dst, []⟩) (.read ⟨src, []⟩) size)
  else if let some v ← operand P o then
    let rt ← liftE (rty P t)
    let dst ← offsetL l off rt
    emit (.assign ⟨dst, [.deref]⟩ (.use v))

/-- `p := r` where `p` is dynamic, its address in `l`. -/
def assignDyn (l : Nat) (t : Kernel.Ty) : RVal KTm KTy → LM Unit
  | .use o | .transport o _ _ => do
    let src ← dynSource P o
    let (size, _) ← liftM (witness P t)
    emit (.copyBytes (.read ⟨l, []⟩) (.read ⟨src, []⟩) size)
  | .struct _ fields _ => do
    let decl ← liftE (structFields P t)
    let ly ← liftM (layout P t)
    for ((name, ft), i) in decl.zipIdx do
      let some off := ly.fields[i]! | continue
      let some o := fields.lookup name
        | throwE (unsupported "a struct value missing a runtime field")
      writePart P l off ft o
  | .variant _ v fields _ => do
    let vs ← liftE (enumVariants P t)
    let some vi := vs.findIdx? (·.1 == v)
      | throwE (unsupported "a variant its enum does not declare")
    let ly ← liftM (layout P t)
    writeTag P l ly vi
    -- the operands are the run-time components' (`core.syntax.rvalues`)
    for ((ft, j), o) in (vs[vi]!.2.zipIdx.filter fun e => !e.1.isLogical).zip fields do
      if let some off := ly.variants[vi]![j]! then writePart P l off ft o
  | .tuple elems .. => do
    let .tuple ts .. := t | throwE (unsupported "a tuple value of another type")
    let ly ← liftM (layout P t)
    for ((et, i), o) in (ts.zipIdx.filter fun e => !e.1.isLogical).zip elems do
      if let some off := ly.fields[i]! then writePart P l off et o
  | .call f as _ _ _ => do
    -- An erased result has no bytes even when the destination type
    -- mentions a parameter (fn.erase, erase.phantom).
    if let .fn g := f.callee then
      if (runtimeSig P g).isNone then return ()
    let some v ← callShared P f as (some (.read ⟨l, []⟩))
      | throwE (unsupported "a call with a generic result at a concrete type")
    let unit ← liftM (temp (.tuple []))
    emit (.assign ⟨unit, []⟩ v)
  | .replace p o => do
    -- `core.check.replace`: `o` first, then the old bytes out and `o`'s in.
    let src ← dynSource P o
    let .dyn dst _ ← place P p | throwE (unsupported "replacing a place of another type")
    let (size, _) ← liftM (witness P t)
    emit (.copyBytes (.read ⟨l, []⟩) (.read ⟨dst, []⟩) size)
    emit (.copyBytes (.read ⟨dst, []⟩) (.read ⟨src, []⟩) size)
  | _ => throwE (unsupported "this value of a generic type in a shared body")

def assign (p : Place KTm KTy) (r : RVal KTm KTy) : LM Unit := do
  let dest ← place P p
  if let .dyn l t := dest then return ← assignDyn P l t r
  let t ← match dest with
    | .group _ t | .whole _ t | .split _ t | .erased t => pure t
    | .payload .. | .dynPayload .. => throwE (unsupported "writing a whole payload")
    | .dyn .. => throwE "erasure: handled above"
  let some v ← value P r t | pure ()
  match dest with
  | .whole path _ => emit (.assign path.ir v)
  | .split parts t => do
    let rt ← liftE (rty P t)
    let tmp ← liftM (temp rt)
    emit (.assign ⟨tmp, []⟩ v)
    for (part, i) in (parts.filterMap id).zipIdx do
      emit (.assign part.ir (.use (.read ⟨tmp, [.field i]⟩)))
  | .group bs t => do
    let tmp ← liftM (temp (← liftE (rty P t)))
    emit (.assign ⟨tmp, []⟩ v)
    for (leaf, field) in groupLeaves bs ⟨tmp, []⟩ do
      emit (.assign leaf (.use (.read field)))
  | _ => do
    let tmp ← liftM (temp (.tuple []))
    emit (.assign ⟨tmp, []⟩ v)

def bindLocal (x : String) (t : Kernel.Ty) : LM (Option Nat) := do
  if let .param n := t then
    if ((← getThe Fx).opened.lookup n).isSome then
      let (size, align) ← liftM (witness P t)
      let l ← liftM (newLocal x bytePtr)
      let mark ← liftM (temp (← liftM wordR))
      emit (.assign ⟨mark, []⟩ .slotMark)
      emit (.assign ⟨l, []⟩ (.slot size align))
      modifyThe Fx fun fx => { fx with names := (x, .dyn l t) :: fx.names, openedMarks := fx.openedMarks ++ [mark] }
      return none
  liftM (bindStatic x t)
where
 bindStatic (x : String) (t : Kernel.Ty) : FxM (Option Nat) := do
    if ← isDyn t then
      let l ← dynSlot P x t
      modify fun fx => { fx with names := (x, .dyn l t) :: fx.names }
      return none
    let rt ← rtyM P t
    if !rt.isRuntime then
      modify fun fx => { fx with names := (x, .erased t) :: fx.names }
      return none
    let l ← newLocal x rt
    modify fun fx => { fx with names := (x, .place ⟨l, []⟩ t) :: fx.names }
    return some l

def newLabel : LM Nat := do
  let fx ← getThe Fx
  set { fx with nextLabel := fx.nextLabel + 1 }
  pure fx.nextLabel

/-- Runs `m` with `name` meaning the label `id`. Afterwards it means what it
did before. -/
def withLabel {α : Type} (name : String) (id : Nat) (m : LM α) : LM α := do
  let outer := (← getThe Fx).labels
  modifyThe Fx fun fx => { fx with labels := (name, id, fx.openedMarks.length) :: fx.labels }
  let a ← m
  modifyThe Fx fun fx => { fx with labels := outer }
  pure a

def releaseOpenedSlots (depth : Nat) : LM Unit := do
  if let some mark := (← getThe Fx).openedMarks[depth]? then
    emit (.slotRelease (.read ⟨mark, []⟩))

def findLabel (name : String) : LM Nat := do
  match (← getThe Fx).labels.lookup name with
  | some (l, depth) => do releaseOpenedSlots depth; pure l
  | none => throwE (unsupported "a jump to a label not in scope")

/-- An index fixed where it is evaluated: a literal or a fresh temporary. -/
def fixed : Index → LM Index
  | .literal n => pure (.literal n)
  | .local l => do
    let tmp ← liftM (wordR >>= temp)
    emit (.assign ⟨tmp, []⟩ (.use (.read ⟨l, []⟩)))
    pure (.local tmp)
  | .deref l => do
    let tmp ← liftM (wordR >>= temp)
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
      pure (Bind.place path t)
    | .group bs t => pure (.group bs t)
    | .split parts t => pure (.split parts t)
    | .erased t => pure (.erased t)
    | .payload .. | .dynPayload .. => throwE (unsupported "holding a whole payload")
    | .dyn l t => pure (.dyn l t)
  setName x b

/-- At a view, only the description of a place changes. A descriptor
is built from the address of its elements, never from that of the
two-word descriptor itself. -/
def viewOrigin (p : Place KTm KTy) (a : Kernel.Ty) : LM (Nat × IOperand) := do
  let path ← place P p
  let zero ← liftM (wordC 0)
  let out ← liftM (temp bytePtr)
  match path with
  | .erased _ =>
    emit (.assign ⟨out, []⟩ .emptyPtr)
    return (out, zero)
  | .dyn l _ =>
    emit (.assign ⟨out, []⟩ (.use (.read ⟨l, []⟩)))
    return (out, (← liftM (witness P a)).1)
  | .whole path _ =>
    if let some elem := viewElement a then
      return ← sliceStorage P path elem
    let addr ← addressOf path.ir (← liftE (rty P a))
    let b ← liftM (typeOf P bytePtr)
    emit (.assign ⟨out, []⟩ (.pointerCast (.read addr) b))
    return (out, (← liftM (witness P a)).1)
  | _ => throwE (unsupported "a view of a split place")

def holdView (x : String) (types : List Kernel.Ty) (as : List (Arg KTm KTy)) : LM Unit := do
  let [a, b] := types | throwE (unsupported "a view without its target")
  let p ← match as with
    | [.shr p] | [.mut p] => pure p
    | _ => throwE (unsupported "a view without its source")
  let (addr, bytes) ← viewOrigin P p a
  if let some elem := viewElement b then
    let ptr ← typedPointer P addr (← liftE (rty P elem))
    let n ← liftM (temp (← liftM wordR))
    let stride := (← liftM (witness P elem)).1
    emit (.assign ⟨n, []⟩ (.prim .div .proved bytes stride))
    let desc ← liftM (temp (← liftE (rty P b)))
    emit (.assign ⟨desc, []⟩ (.range ⟨ptr, []⟩ (.literal 0) (.local n)))
    setName x (.place ⟨desc, []⟩ b)
  else if mentionsParam b then
    setName x (.dyn addr b)
  else
    let rt ← liftE (rty P b)
    if rt.isRuntime then
      let ptr ← typedPointer P addr rt
      setName x (.place ⟨ptr, [.deref]⟩ b)
    else
      setName x (.erased b)

/-- Locate the only runtime field in each transparent wrapper around
text or a slice. Project both descriptors, never the storage they point at. -/
partial def descriptorPath (path : Path) (T : Kernel.Ty) : LM (Path × Kernel.Ty) := do
  if let some elem := viewElement T then return (path, elem)
  let some (name, _) := Run.payload P T | throwE (unsupported "a non-transparent descriptor")
  let .whole p U ← field P path T name | throwE (unsupported "an erased descriptor")
  descriptorPath p U

def holdCoerce (x : String) (types : List Kernel.Ty) (as : List (Arg KTm KTy)) : LM Unit := do
  let [a, b] := types | throwE (unsupported "coerce without a target")
  unless ← liftE (descriptor P a) do return ← holdView P x types as
  let p ← match as with
    | [.shr p] | [.mut p] => pure p
    | _ => throwE (unsupported "coerce without a source")
  let .whole src _ ← place P p | throwE (unsupported "a split descriptor")
  let (src, _) ← descriptorPath P src a
  let desc ← liftM (temp (← liftE (rty P b)))
  let (dst, elem) ← descriptorPath P ⟨desc, []⟩ b
  let len ← liftM (temp (← liftM wordR))
  emit (.assign ⟨len, []⟩ (.len src.ir (← getThe Fx).word))
  if let some (join, stride) ← liftE (Run.regroup P a b) then
    let op := if join then IOp.mul else IOp.div
    emit (.assign ⟨len, []⟩ (.prim op .proved (.read ⟨len, []⟩) (← liftM (wordC stride))))
  let addr ← liftM (temp bytePtr)
  emit (.assign ⟨addr, []⟩ (.sliceData src.ir))
  let ptr ← typedPointer P addr (← liftE (rty P elem))
  emit (.assign dst.ir (.range ⟨ptr, []⟩ (.literal 0) (.local len)))
  setName x (.place ⟨desc, []⟩ b)
/-- `hold x = g(..)` by a call of the shared body of `g`, declared `sig`,
each yielded place bound by the pointer it comes back as. -/
def holdSharedFn (x g : String) (sig : FnSig KTm KTy) (types : List Kernel.Ty) (evs : List Kernel.Ev)
    (as : List (Arg KTm KTy)) : LM Unit := do
  let .places decl := sig.ret | throwE (unsupported "a hold of a call that yields no place")
  let (ret, callArgs) ← sharedFnArgs P sig types as evs
  let .places comps := ret | throwE (unsupported "a hold of a call that yields no place")
  let r ← liftM (temp (← liftE (sharedPlacesRty P decl)))
  let id ← liftM (sharedCallee g)
  emit (.assign ⟨r, []⟩ (.call id callArgs.args))
  putBackAll callArgs.putBack
  let ys ← yielded P r decl comps
  match ys, comps with
  | [.typed p], [(_, t)] => setName x (.place ⟨p, [.deref]⟩ t)
  | [.dyn l], [(_, t)] => setName x (.dyn l t)
  | [.erased], [(_, t)] => setName x (.erased t)
  | _, _ => do
    let whole : Kernel.Ty := .tuple (comps.map (·.2))
    -- Only a group holds a place of a generic type.
    if ys.any (· matches .dyn _) then
      let parts := (ys.zip comps).map fun
        | (.typed p, (_, t)) => Bind.place ⟨p, [.deref]⟩ t
        | (.dyn l, (_, t)) => .dyn l t
        | (.erased, (_, t)) => .erased t
      setName x (.group parts whole)
    else
      let parts := ys.map fun
        | .typed p => some (Path.mk p [.deref])
        | _ => none
      setName x (.split parts whole)

/-- `hold x = f(..)` in a shared body, where `f` is called at dynamic type
arguments (`holdSharedFn`). False for any other hold. -/
def holdShared (x : String) (f : Target KTm KTy) (as : List (Arg KTm KTy)) : LM Bool := do
  if (← getThe Fx).shared.isNone && (← getThe Fx).opened.isEmpty then return false
  let types ← f.types.mapM fun t => liftM (closeTy P t)
  let g ← match f.callee with
    | .member _ targs _ _ => do
      let targs ← targs.mapM fun t => liftM (closeTy P t)
      if targs.any mentionsParam then
        throwE (unsupported "a trait member that returns places, through a bound")
      return false
    | .fn g => if types.any mentionsParam then pure g else return false
  let some sig := sharedSig P g
    | throwE (unsupported "a call of a function the program does not declare")
  if sig.intrinsic matches some (.mem .coerceRef) | some (.mem .coerceMut) then
    holdCoerce P x types as
    return true
  if sig.intrinsic matches some (.mem .view) | some (.mem .viewMut) then
    holdView P x types as
    return true
  -- `via`, `via_mut` at a type parameter: the dynamic place at the pointer.
  if sig.intrinsic matches some (.mem .via) | some (.mem .viaMut) then
    let (T :: _, p :: _) := (types, as) | throwE (unsupported "via without its pointer")
    let r ← liftM (temp bytePtr)
    emit (.assign ⟨r, []⟩ (.use (← ptrArg P T p)))
    setName x (.dyn r T)
    return true
  if sig.intrinsic matches some (.mem .staticGet) then
    let ([T], [h]) := (types, as) | throwE (unsupported "a static's place without its address")
    if T matches .slice _ then throwE (unsupported "a slice of a generic type, shared")
    let r ← liftM (temp bytePtr)
    emit (.assign ⟨r, []⟩ (.use (← ptrArg P T h (.static T))))
    setName x (.dyn r T)
    return true
  -- a cell has the bytes of its content
  if sig.intrinsic matches some (.mem .cellGet) | some (.mem .cellGetMut) then
    let (T :: _, .shr c :: _) := (types, as) | throwE (unsupported "a cell's content without its place")
    let .dyn l _ ← place P c | throwE (unsupported "a cell of a known type")
    setName x (.dyn l T)
    return true
  let evs ← f.evidence.mapM fun e => liftM (closeEv P e)
  holdSharedFn P x g sig types evs as
  pure true

/-- `hold x = f(..)` of an erased accessor (`fn.erase`): the call is
removed, and `x` names places that have no run-time part. False where `f`
is not erased. -/
def holdErased (x : String) (f : Target KTm KTy) : LM Bool := do
  let types ← f.types.mapM fun t => liftM (closeTy P t)
  let evs ← f.evidence.mapM fun e => liftM (closeEv P e)
  let (g, types, evs) ← match f.callee with
    | .fn g => pure (g, types, evs)
    | .member I args m _ => do
      let args ← args.mapM fun t => liftM (closeTy P t)
      -- A bound's member has no implementation chosen in a shared body.
      if args.any mentionsParam then return false
      liftE (memberFn P I args m types evs)
  let some sig := P.fnSig g | return false
  if !sig.erased then return false
  let s ← liftE (bindTypes sig.typeParams types)
  let (_, ret) := closeSigEv P sig sig.typeParams s (evidenceFor sig.typeParams evs) (← getThe Fx).scope
  let .places comps := ret | throwE (unsupported "a hold of a call that yields no place")
  for (_, t) in comps do
    if (← liftE (rty P t)).isRuntime then throwE (unsupported "an erased accessor of a runtime place")
  setName x (match comps with
    | [(_, t)] => .erased t
    | _ => .split (comps.map fun _ => none) (.tuple (comps.map (·.2))))
  return true

def holdCall (x : String) (f : Target KTm KTy) (as : List (Arg KTm KTy)) : LM Unit := do
  if ← holdErased P x f then return
  if ← holdShared P x f as then return
  let some (g, types, evs, params, ret, i) ← targetEv P f
    | throwE (unsupported "a call of a function the program does not declare")
  -- the place of a shared static, known here (`static.shared`)
  if let some (.mem (.sharedStatic s)) := i then
    let some d := P.statics.find? (·.name == s)
      | throwE (unsupported "the place of a static the program does not declare")
    setName x (if (← liftE (staticStorage P d)).isRuntime then .place ⟨.static s, []⟩ d.ty else .erased d.ty)
    return
  if (← getThe Fx).shares g types evs then
    let some sig := sharedSig P g
      | throwE (unsupported "a call of a function the program does not declare")
    return ← holdSharedFn P x g sig types evs as
  if i matches some (.mem .coerceRef) | some (.mem .coerceMut) then
    return ← holdCoerce P x types as
  if i matches some (.mem .view) | some (.mem .viewMut) then
    return ← holdView P x types as
  let .places comps := ret | throwE (unsupported "a hold of a call that yields no place")
  let (as, back) ← callArgs P g params as
  unless back.isEmpty do throwE (unsupported "a borrow from a copy of a tuple")
  let rt ← liftE (resultRty P ret)
  let tmp ← liftM (temp rt)
  -- `via`, `via_mut` (RFC 0082 `place.via`): the place is at the pointer.
  -- `static_get`: it is at the address, or the address and length of a slice.
  let v ← if i matches some (.mem .via) | some (.mem .viaMut) | some (.mem .staticGet) then
      match as with
      | .value p :: _ => pure (IValue.use p)
      | .moved p :: _ => pure (IValue.use (.read p))
      | _ => throwE (unsupported "via without its pointer")
    -- the content of a cell: a place with bytes is passed
    else if i matches some (.mem .cellGet) | some (.mem .cellGetMut) then
      match as with
      | .shared p :: _ => pure (.address { p with path := p.path ++ [.field 0] })
      | _ => pure (.use .unit)
    else
      pure (.call (← liftM (callee P g types evs)) as)
  emit (.assign ⟨tmp, []⟩ v)
  match comps with
  | [(_, t)] =>
    setName x (.place ⟨tmp, if ← liftE (descriptor P t) then [] else [.deref]⟩ t)
  | _ => do
    let mut parts := []
    let mut i := 0
    for (_, t) in comps do
      if (← liftE (rty P t)).isRuntime then
        let path : List Proj :=
          if ← liftE (descriptor P t) then [.field i] else [.field i, .deref]
        parts := parts ++ [some (Path.mk tmp path)]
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
      if ← liftE (descriptor P t) then
        let tmp ← liftM (temp rt)
        emit (.assign ⟨tmp, []⟩ (.use (.read path.ir)))
        addrs := addrs ++ [(tmp, rt)]
      else
        let tmp ← liftM (temp (.ptr rt))
        emit (.assign ⟨tmp, []⟩ (.address path.ir))
        addrs := addrs ++ [(tmp, .ptr rt)]
    | .erased _ => pure ()
    -- A dynamic place in a shared body: its address, as bytes.
    | .dyn l _ => addrs := addrs ++ [(l, bytePtr)]
    | _ => throwE (unsupported "yielding a split place or a payload")
  let o ← match addrs with
    | [(one, _)] => pure (IOperand.read ⟨one, []⟩)
    | [] => throwE (unsupported "a struct value of a type that is not a struct")
    | _ => do
      let rt := RTy.tuple (addrs.map (·.2))
      let tmp ← liftM (temp rt)
      emit (.assign ⟨tmp, []⟩ (.struct rt.show (addrs.map fun a => .read ⟨a.1, []⟩)))
      pure (.read ⟨tmp, []⟩)
  -- Yielded places are rooted in the arguments, never in the slots a
  -- shared body makes on entry.
  if let some s := (← getThe Fx).shared then emit (.slotRelease (.read ⟨s.mark, []⟩))
  else releaseOpenedSlots 0
  emit (.ret o)

/-- `return o` in a shared body: a dynamic result is copied out; the slots
made on entry are freed. -/
def retShared (o : Operand KTm KTy) : LM Unit := do
  let s ← liftM (sh)
  let result ← match s.out with
    | some (dst, t) => do
      let src ← dynSource P o
      let (size, _) ← liftM (witness P t)
      emit (.copyBytes (.read ⟨dst, []⟩) (.read ⟨src, []⟩) size)
      pure IOperand.unit
    | none => do
      match ← operand P o with
      -- Kept in a temporary: the slots it may read are freed below.
      | some v =>
        if s.result.isRuntime then
          let tmp ← liftM (temp s.result)
          emit (.assign ⟨tmp, []⟩ (.use v))
          pure (.read ⟨tmp, []⟩)
        else pure .unit
      | none => pure .unit
  emit (.slotRelease (.read ⟨s.mark, []⟩))
  emit (.ret result)

/-- The name of the lowest `b` bits of a general register of `arch`
(`asm.instr.text`). -/
def partName (arch name : String) (b : Nat) : Option String :=
  match arch with
  | "x86_64" =>
    -- `r8` to `r15`, then the eight with names of their own
    if (name.drop 1).all Char.isDigit then
      match b with
      | 64 => some name
      | 32 => some (name ++ "d")
      | 16 => some (name ++ "w")
      | 8 => some (name ++ "b")
      | _ => none
    else
      let x := (name.drop 1).toString
      match b with
      | 64 => some name
      | 32 => some ("e" ++ x)
      | 16 => some x
      | 8 => some (if x.endsWith "x" then (x.dropEnd 1).toString ++ "l" else x ++ "l")
      | _ => none
  | "aarch64" =>
    match b with
    | 64 => some name
    | 32 => some ("w" ++ (name.drop 1).toString)
    | _ => none
  | "riscv64" => if b == 64 then some name else none
  | _ => none

/-- An operand as the text of an instruction may name it: `{x}`, and, for a
register that is not an input, `{x:32}` and the like (`asm.instr.text`). -/
structure Written where
  text : String
  part : Nat → Option String := fun _ => none

/-- The text of an instruction with `{x}` replaced by the operand of its
parameter `x` (`asm.instr`). -/
def instructionLine (text : String) (operands : List (String × Written)) : Except String String := do
  let first :: rest := text.splitOn "{" | pure text
  let parts ← rest.mapM fun part => do
    let [x, after] := part.splitOn "}" | .error (unsupported "a brace in an instruction's text")
    let written ← match x.splitOn ":" with
      | [x] => pure ((operands.lookup x).map Written.text)
      | [x, bits] => pure ((operands.lookup x).bind fun o => bits.toNat?.bind fun b =>
          if b < 64 then o.part b else none)
      | _ => .error (unsupported "an instruction's text that names no operand")
    let some o := written | .error (unsupported "an instruction's text that names no operand")
    pure (o ++ after)
  pure (first ++ String.join parts)

/-- The register that a local of an asm block is in. -/
def registerOf (x : String) : LM Register := do
  let .whole _ t ← place P (.loc x) | throwE (unsupported "a register that is not whole")
  let some r := Kernel.registerOf P t | throwE (unsupported "a register of no register's type")
  pure r

/-- Where a register's local stores what the register holds: the one payload
of its union with a runtime field (`asm.reg`). -/
def registerPayload (x : String) : LM IPlace := do
  let .whole _ t ← place P (.loc x) | throwE (unsupported "a register that is not whole")
  let vs ← liftE (enumVariants P t)
  let some (v, _) := vs.find? (fun v => v.2.any fun t => (rty P t).toOption.any RTy.isRuntime)
    | throwE (unsupported "a register that holds nothing")
  let .whole path _ ← place P (.field (.payload (.loc x) v) "0")
    | throwE (unsupported "a register that holds nothing")
  pure path.ir

/-- The type of a place, whatever its indices are. -/
def typeAt (p : Place KTm KTy) : LM Kernel.Ty := do
  let rec go : Place KTm KTy → LM Kernel.Ty
    | .elemAt p _ _ => do
      match ← go p with
      | .array U _ | .slice U => pure U
      | .str => pure (.int 8 false false)
      | _ => throwE (unsupported "an element of a place that has none")
    | .field p f => do
      let some fs := Kernel.fieldsOf P (← go p) | throwE (unsupported "a field of a place that has none")
      let some U := fs.lookup f | throwE (unsupported s!"no field {f}")
      pure U
    | p => do
      match ← place P p with
      | .whole _ t => pure t
      | _ => throwE (unsupported "an operand in memory that is not whole")
  go p

/-- An address as the assembler of `arch` writes it (`core.asm.mem.at`). -/
def addressText (arch : String) (a : AddrSum KTm KTy) : LM String := do
  let name : Operand KTm KTy → LM String
    | .copy p => do
      let some x := p.registerRoot | throwE (unsupported "a part of an address that is no register")
      pure (← registerOf P x).name
    | _ => throwE (unsupported "a part of an address that is no register")
  let b ← name a.base
  let i ← a.index.mapM fun (o, k) => do pure (← name o, k)
  match arch, i with
  | "x86_64", i =>
    if let some (_, 16) := i then throwE (unsupported "a scale of 16 on x86-64")
    let index := (i.map fun (x, k) => s!" + {x}*{k}").getD ""
    let sign := if a.disp < 0 then "-" else "+"
    pure s!"[{b}{index}{if a.disp == 0 then "" else s!" {sign} {a.disp.natAbs}"}]"
  | "aarch64", none => pure (if a.disp == 0 then s!"[{b}]" else s!"[{b}, #{a.disp}]")
  | "aarch64", some (x, k) =>
    if a.disp != 0 then throwE (unsupported "an index and a constant in one address on aarch64")
    pure (if k == 1 then s!"[{b}, {x}]" else s!"[{b}, {x}, lsl #{Nat.log2 k}]")
  | "riscv64", none => pure s!"{a.disp}({b})"
  | _, _ => throwE (unsupported "an address of this architecture")

/-- Name the address of the place `p`, which the program uses at run time,
for the pointer `q`. A slice's is that of its elements. -/
def namePointer (q : String) (p : Place KTm KTy) : LM Unit := do
  if (← getThe Fx).asm.isSome then throwE (unsupported "an address taken in asm code")
  let .whole path t ← place P p | throwE (unsupported "the address of a place that is not whole")
  let (path, t) ← match t with
    | .slice U | .array U _ => pure (path.then (.element (.literal 0)), U)
    | .str => pure (path.then (.element (.literal 0)), .int 8 false false)
    | t => pure (path, t)
  let l ← liftM (temp (.ptr (← liftE (rty P t))))
  emit (.assign ⟨l, []⟩ (.address path.ir))
  modifyThe Fx fun fx => { fx with pointers := (q, l) :: fx.pointers }

/-- Name the pointers of its parameters that a function's signature names
and the body `s` uses at run time (`core.place.ptr.param`). -/
def nameSignaturePointers (needs : List (NeedsParam KTy)) (s : Stmt KTm KTy) : FxM (Array IStmt) := do
  let go : LM Unit := for need in needs do
    if let some (x, way) := need.place then
      if usesAddress need.name s then namePointer P need.name (way.foldl .field (.loc x))
  return (← go.run #[]).2

/-- How often `q`, of the type `X` of forms, is only taken apart by a `match`
whose arm for `Memory` leaves out the address. -/
def formsNotRead (X q : String) : KTm → Nat
  | .app f a =>
    let taken := match f with
      | .app (.app (.app (.app (.const r _) _) _) (.lam _ m)) _ => a == KTm.var q && r == X ++ ".rec" && !m.boundBelow 1 0
      | _ => false
    formsNotRead X q f + formsNotRead X q a + taken.toNat
  | .lam d b | .pi d b => formsNotRead X q d + formsNotRead X q b
  | .letE A v b => formsNotRead X q A + formsNotRead X q v + formsNotRead X q b
  | _ => 0

/-- Whether an instruction asks for the address of its operand `x`
(`core.asm.form.home`): whether something in its contract reads the form of `x`
as more than a register, a place or a constant. This goes by how the contract
is written, so it can say yes where a conversion would show that the address
does not matter. -/
def asksForAddress (sig : FnSig KTm KTy) (x : String) : Bool :=
  let read (X q : String) (A : KTy) : Bool :=
    A.vars.count q != (match A with | .ty A => formsNotRead X q A | _ => 0)
  sig.needs.any fun e => match e.form, e.ty with
    | some y, .ty (.const X _) => y == x && (sig.needs.map (·.ty) ++ sig.gives.map (·.2)).any (read X e.name)
    | _, _ => false

/-- An operand as the assembler writes it: a register's name, or a constant
in decimal (`asm.operand`), or a place in memory by its number
(`IMemory`). With `home`, the instruction asks for its address. -/
def asmOperand (home : Bool) : Arg KTm KTy → LM Written
  | .mut (.loc x) | .shr (.loc x) => do
    let r ← registerOf P x
    pure { text := r.name, part := if r.flag then fun _ => none else partName r.arch r.name }
  | .part U p _ => do
    let some x := p.registerRoot | throwE (unsupported "an operand of an instruction")
    let r ← registerOf P x
    let .int b _ _ := U | throwE (unsupported "a part of a register")
    -- on aarch64 the parts of 8 and 16 bits are named as those of 32
    -- and on riscv64 no part has a name of its own
    let bits := match r.arch with | "aarch64" => max b 32 | "riscv64" => 64 | _ => b
    let some text := partName r.arch r.name bits
      | throwE (unsupported "a part of a register")
    pure { text }
  | .addr a => do
    let some b := (← getThe Fx).asm | throwE (unsupported "an address outside asm code")
    pure { text := ← addressText P b.arch a }
  | .val (.const c) => do
    let c ← liftE (constant c)
    -- the sign of a constant fills the bits above the 12 that an instruction
    -- of riscv64 has
    if ((← getThe Fx).asm.map AsmBlock.arch) == some "riscv64" then
      let signed (b : Nat) (n : Int) : LM Written :=
        pure { text := toString (if 2 * n < 2 ^ b then n else n - 2 ^ b) }
      return ← match c with
        | .u32 n => signed 32 n
        | .integer b false n => signed b n
        | _ => throwE (unsupported "an operand of an instruction")
    match c with
    | .u32 n | .char n => pure { text := toString n }
    | .integer _ _ n => pure { text := toString n }
    | .bool b => pure { text := if b then "1" else "0" }
    | _ => throwE (unsupported "an operand of an instruction")
  | .val (.copy p) => do
    let some x := p.registerRoot | throwE (unsupported "an operand of an instruction")
    pure { text := (← registerOf P x).name }
  | .mem m p => do
    let .whole path _ ← place P p | throwE (unsupported "an operand in memory that is not whole")
    let some b := (← getThe Fx).asm | throwE (unsupported "an operand in memory outside asm code")
    let written := m == .mut
    let same := fun | .place p .. => p == path.ir | .address .. => false
    match b.memory.findIdx? same with
    | some n =>
      let memory := b.memory.modify n fun
        | .place p w h => .place p (w || written) (h || home)
        | m => m
      modifyThe Fx fun fx => { fx with asm := some { b with memory } }
      pure { text := s!"\{{n}}" }
    | none =>
      -- a part of a listed place would be an operand of its own
      let overlaps := fun
        | .place p .. => p.partOf path.ir || path.ir.partOf p
        | .address .. => false
      if b.memory.any overlaps then
        throwE (unsupported "a place in memory and a part of it in one block")
      let memory := b.memory ++ [.place path.ir written home]
      modifyThe Fx fun fx => { fx with asm := some { b with memory } }
      pure { text := s!"\{{b.memory.length}}" }
  | .memAt _ p a => do
    let some b := (← getThe Fx).asm | throwE (unsupported "an operand in memory outside asm code")
    let t ← typeAt P p
    let text ← addressText P b.arch a.toAddrSum
    let memory := b.memory ++ [.address text (← liftM (typeOf P (← liftE (rty P t))))]
    modifyThe Fx fun fx => { fx with asm := some { b with memory } }
    pure { text := s!"\{{b.memory.length}}" }
  | _ => throwE (unsupported "an operand of an instruction")

/-- The number of the label at place `n`, which the assembler reads as a
label that may be defined again, since a block can be copied. A number of
zeros and ones alone would be read as a binary one, as in `10b`. -/
def labelNumber (n : Nat) : String := toString (20000 + n)

/-- The line of an instruction's call in the asm block around it, and of a
jump to the label `to`. -/
def asmLine (b : AsmBlock) (sig : FnSig KTm KTy) (i : Instruction) (as : List (Arg KTm KTy))
    (to : Option String := none) : LM Unit := do
  let operands ← (as.zip sig.params).mapM fun (a, x, _) => asmOperand P (asksForAddress sig x) a
  -- the operands may have named new places in memory
  let b := { b with memory := ((← getThe Fx).asm.map AsmBlock.memory).getD [] }
  let target ← match i.jump, to with
    | some x, some l => do
      let some n := b.labels.lookup l | throwE (unsupported "a jump to a label of no block")
      pure [(x, { text := labelNumber n ++ (if b.piece.order < n then "f" else "b") })]
    | none, none => pure []
    | _, _ => throwE (unsupported "a jump that goes nowhere")
  let line ← liftE (instructionLine i.text ((sig.params.map (·.1)).zip operands ++ target))
  let changed := as.filterMap fun a => match a with | .mut (.loc x) => some x | _ => none
  let asm := { b with piece := { b.piece with lines := b.piece.lines ++ [line] }, changed := b.changed ++ changed }
  modifyThe Fx fun fx => { fx with asm := some asm }

/-- The label that a way in arrives at (`Stmt.branch`): what stands before
it runs nothing. -/
def wayInto : Stmt KTm KTy → Option String
  | .jump l _ => some l
  | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s
  | .address _ _ _ s | .clear _ s | .hold _ _ _ _ s | .release _ _ s | .endE _ s | .var _ _ s | .assign _ (.term _) s => wayInto s
  | _ => none

/-- Where `end asm` is in a block's code (`AsmBlock.route`). -/
partial def asmRoute : Stmt KTm KTy → Option (List Nat)
  | .endAsm .. => some []
  | .labels ls s =>
    match asmRoute s with
    | some r => some (0 :: r)
    | none => ls.zipIdx.findSome? fun ((_, b), i) => (asmRoute b).map ((i + 1) :: ·)
  | .letE _ _ _ s | .bind _ _ s | .unpack _ s | .destruct _ s | .pack _ _ s | .select _ _ _ _ s
  | .address _ _ _ s | .clear _ s | .hold _ _ _ _ s | .release _ _ s | .endE _ s | .var _ _ s | .assign _ _ s
  | .branch _ _ _ s => asmRoute s
  | _ => none

/-- The lines of a block in the order of its text. Each piece has to go on
into the one that follows it, since the block runs no line that the
program does not have (`asm.exact`). -/
def asmLines (b : AsmBlock) : LM (List String) := do
  let pieces := b.done.mergeSort fun p q => p.order ≤ q.order
  let mut out := []
  for (p, i) in pieces.zipIdx do
    if p.order != i then throwE (unsupported "a label out of its place")
    let next := pieces[i + 1]?
    let fits := match p.exit, next with
      | some (.falls l), some q => q.label == l
      | some .never, _ => true
      | some .ends, none => true
      | _, _ => false
    if !fits then throwE (unsupported "asm code that goes on into another label than the program says")
    if i != 0 then out := out ++ [labelNumber i ++ ":"]
    out := out ++ p.lines
  pure out

/-- The piece the chain is in is done. -/
def endPiece (exit : AsmExit) : LM Unit := do
  let some b := (← getThe Fx).asm | throwE (unsupported "asm code outside its block")
  let asm := { b with done := b.done ++ [{ b.piece with exit := some exit }] }
  modifyThe Fx fun fx => { fx with asm := some asm }

/-- The statement of an asm block at its end. Its flags are only what the
block changes, so they are no registers of it. -/
def endAsm (gone : List String) : LM Unit := do
  let some b := (← getThe Fx).asm | throwE (unsupported "the end of asm code outside it")
  if (← get).size != b.start then throwE (unsupported "something that runs in asm code")
  let mut registers := []
  for x in b.inputs ++ b.new do
    let r ← registerOf P x
    if r.flag then continue
    let input ← if b.inputs.contains x then some <$> registerPayload P x else pure none
    let changed := b.changed.contains x
    let output ← if changed && !gone.contains x then some <$> registerPayload P x else pure none
    if input.isSome || changed then
      -- compilers keep the frame pointer to themselves
      if ["rbp", "x29", "s0"].contains r.name then
        throwE (unsupported s!"asm code that uses `{r.name}`")
      registers := registers ++ [{ name := r.name, input, output, changed }]
  emit (.asm b.arch (← asmLines b) registers b.memory)
  for l in b.ended.eraseDups do emit (.endE l)
  modifyThe Fx fun fx => { fx with asm := none }

/-- The names in scope, kept across a branch. -/
def names : LM (List (String × Bind)) := do pure (← getThe Fx).names
def setNames (ns : List (String × Bind)) : LM Unit := modifyThe Fx fun fx => { fx with names := ns }

/-- An explicit opening and the final cleanup of a package read the same records. -/
def openPackage (p : Place KTm KTy) (types : List String) : LM Unit := do
  let .whole path t@(.any bs _ _) ← place P p | throwE (unsupported "a trait value")
  let .package payload _ ← liftE (rty P t) | throwE (unsupported "a trait value")
  let groups ← liftE (packageGroups P bs)
  let load := fun (i : Nat) (rt : RTy) => do
    let dst ← liftM (temp rt)
    emit (.assign ⟨dst, []⟩ (.use (.read (path.then (.field i)).ir)))
    pure dst
  -- the witnesses follow the payload, which a Phantom one lacks
  let mut offset := if payload.isRuntime then 1 else 0
  for (name, group) in types.zip groups do
    let record ← load offset bytePtr
    offset := offset + 1
    let mut tables := []
    for i in group do
      tables := (i, ← load offset (.ptr (.table i))) :: tables
      offset := offset + 1
    let layout ← liftM (temp (.ptr (.record 0)))
    let it ← liftM (typeOf P (.ptr (.record 0)))
    emit (.assign ⟨layout, []⟩ (.pointerCast (.read ⟨record, []⟩) it))
    modifyThe Fx fun fx => { fx with opened := (name, { record, layout, tables }) :: fx.opened }

/-- The names the statements of a body end with `end`, in every nested
chain: the `end` of a local may lie inside a loop or a branch outside its
declaration. A `var` of one of these names gets a `startE`. -/
partial def endedNames : Stmt KTm KTy → List String
  | .endE x rest => x :: endedNames rest
  | .case _ _ arms => arms.flatMap fun (_, _, s) => endedNames s
  | .casePlace _ _ _ arms => arms.flatMap fun (_, s) => endedNames s
  | .join _ _ _ body rest => endedNames body ++ endedNames rest
  | .loop _ _ _ _ _ _ body rest => endedNames body ++ endedNames rest
  | .openAny _ _ _ _ body => endedNames body
  | .var _ _ rest | .assign _ _ rest | .letE _ _ _ rest | .bind _ _ rest
      | .unpack _ rest | .destruct _ rest | .pack _ _ rest | .select _ _ _ _ rest
      | .selectVal _ _ _ _ _ rest | .clear _ rest | .hold _ _ _ _ rest
      | .holdCall _ _ _ _ _ _ rest | .release _ _ rest | .enter _ _ _ _ _ rest
      | .address _ _ _ rest | .asm _ _ _ rest | .endAsm _ rest =>
      endedNames rest
  | .labels ls rest => (ls.flatMap fun l => endedNames l.2) ++ endedNames rest
  | .branch _ _ body rest => endedNames body ++ endedNames rest
  | .goto _ body => endedNames body
  | .jump _ _ | .continue _ _ | .break _ _ | .ret _ _ | .retPlaces _ _
      | .absurd _ => []

mutual

/-- The statements of a block, up to the statement that ends it. -/
partial def block (s : Stmt KTm KTy) : FxM IStmt := do
  let opened := (← get).opened
  let openedMarks := (← get).openedMarks
  let ((), out) ← (chain s).run #[]
  modify fun fx => { fx with opened, openedMarks }
  pure (.block out.toList)

/-- The `i`th nested chain of a statement. -/
partial def nested (i : Nat) (s : Stmt KTm KTy) : LM IStmt :=
  tryCatch (liftM (block s)) fun e => throw (e.child i)

/-- The rest of a chain, its errors located in the chain. -/
partial def next (s : Stmt KTm KTy) : LM Unit :=
  tryCatch (chain s) fun e => throw e.next

partial def chain (s : Stmt KTm KTy) : LM Unit :=
  tryCatch (step s) fun e => throw e.here

/-- A jump, whose way into its label runs nothing. -/
partial def asmJump (r : RVal KTm KTy) (taken : Stmt KTm KTy) : LM Unit := do
  let some b := (← getThe Fx).asm | throwE (unsupported "a jump outside asm code")
  let .call f as .. := r | throwE (unsupported "a jump that is no instruction")
  let some sig := (match f.callee with | .fn g => P.sigs.lookup g | _ => none)
    | throwE (unsupported "a jump that is no instruction")
  let some i := sig.instruction | throwE (unsupported "a jump that is no instruction")
  let some l := wayInto taken | throwE (unsupported "a jump that goes nowhere")
  asmLine P b sig i as (some l)

partial def step : Stmt KTm KTy → LM Unit
  | .var x ty rest => do
    let t ← liftM (closeTy P ty)
    if let some l ← bindLocal P x t then
      -- A local that also ends gets a `startE` here, at its declaration,
      -- not at its first assignment: it may be written on two branches,
      -- and its `end` may lie in a loop or a branch outside the
      -- declaration. Shared bodies keep their own handling.
      if (← getThe Fx).shared.isNone && (← getThe Fx).ended.contains x then emit (.startE l)
    next rest
  | .assign p r rest => do
    -- `abort` (RFC 0080 D24) has type `!`: the block ends there, since
    -- nothing after it is reached
    let aborts : Bool := match r with
      | .call f .. => match f.callee with
        | .fn g => (P.fns.lookup g).any (·.intrinsic == some .abort)
        | _ => false
      | _ => false
    if aborts then return (← emit .abort)
    -- an instruction of an asm block (`asm.instr`)
    if let (some b, .call f as ..) := ((← getThe Fx).asm, r) then
      if let some sig := (match f.callee with | .fn g => P.sigs.lookup g | _ => none) then
        if let some i := sig.instruction then
          asmLine P b sig i as
          return (← next rest)
    assign P p r; next rest
  | .letE _ _ _ rest | .bind _ _ rest | .unpack _ rest | .destruct _ rest
  | .pack _ _ rest | .select _ _ _ _ rest | .clear _ rest => next rest
  | .address q _ p rest => do
    if usesAddress q rest then namePointer P q p
    next rest
  | .release x _ rest => do
    setNames ((← names).filter (·.1 != x))
    next rest
  | .endE x rest => do
    if let some (.place path _) := (← names).lookup x then
      if let (.local l, []) := (path.root, path.proj) then
        match (← getThe Fx).asm with
        | some b => modifyThe Fx fun fx => { fx with asm := some { b with ended := b.ended ++ [l] } }
        | none => emit (.endE l)
    next rest
  | .hold x _ p _ rest => do hold P x p; next rest
  | .holdCall x f as _ _ _ rest => do holdCall P x f as; next rest
  | .enter v f x args _ rest => do
    let some (params, .owned t) ← enterSig P f | throwE (unsupported "enter requires a runtime result")
    let _ ← liftM (bindLocal P v t)
    assign P (.loc v) (.call f ((if params.head?.any (fun p => p.2.1 == .mut) then .mut (.loc x) else .shr (.loc x)) :: args) [] [] [])
    next rest
  -- A checked empty case eliminates an uninhabited value (types.never).
  | .case o _ [] => emit .abort
  | .case o _ arms => do
    let scrut ← match o with
      | .copy p | .move p => do
        match ← place P p with
        | .whole _ t | .erased t | .group _ t | .split _ t => pure (Sum.inr t)
        | .dyn l t => pure (Sum.inl (l, t))
        | .payload .. | .dynPayload .. => throwE (unsupported "a case on a whole payload")
      | .const (.bool _) => pure (Sum.inr .bool)
      | _ => throwE (unsupported "a case on a constant")
    let t ← match scrut with
      | .inl (l, t) => do caseDyn l t arms; return
      | .inr t => pure t
    let some scrutinee ← operand P o | throwE (unsupported "a case on a logical value")
    let saved ← names
    match t with
    | .bool => do
      let arm := fun (n : String) => match arms.findIdx? (·.1 == n) with
        | some i => match arms[i]? with
          | some (_, _, s) => pure (i, s)
          | none => throwE (unsupported "a case on bool without both arms")
        | none => throwE (unsupported "a case on bool without both arms")
      let (i, yes) ← arm "true"
      let yes ← nested i yes
      setNames saved
      let (i, no) ← arm "false"
      let no ← nested i no
      setNames saved
      emit (.ite scrutinee yes no)
    | _ => do
      let vs ← liftE (enumVariants P t)
      let mut out := []
      for ((v, xs, body), i) in arms.zipIdx do
        let some vi := vs.findIdx? (·.1 == v)
          | throwE (unsupported "a variant its enum does not declare")
        let mut locals := []
        for (x, ft) in (xs.getD []).zip vs[vi]!.2 do
          if let some l ← bindLocal P x ft then locals := locals ++ [l]
        let body ← nested i body
        setNames saved
        out := out ++ [(vi, locals, body)]
      emit (.case scrutinee out)
  | .asm arch inputs new rest => do
    let start := (← get).size
    modifyThe Fx fun fx => { fx with asm := some { arch, inputs, new, start, route := asmRoute rest } }
    next rest
    -- control never leaves the block
    if let some b := (← getThe Fx).asm then
      if (asmRoute rest).isNone then
        endAsm P (b.inputs ++ b.new)
        emit .unreachable
  | .endAsm gone rest => do
    let some b := (← getThe Fx).asm | throwE (unsupported "the end of asm code outside it")
    if b.route.isNone then throwE (unsupported "asm code that ends in two places")
    endPiece .ends
    endAsm P gone
    next rest
  -- each child is a piece of the text. The one that has the end of the
  -- block comes last, since what follows the block follows it.
  | .labels ls rest => do
    let some b := (← getThe Fx).asm | throwE (unsupported "labels outside asm code")
    let last := b.route.bind List.head?
    let route := b.route.map (List.drop 1)
    let labels := ls.map (fun l => (l.1.name, l.1.order)) ++ b.labels
    let children := (0, b.piece, rest) ::
      ls.zipIdx.map fun ((h, s), i) => (i + 1, { order := h.order, label := h.name : AsmPiece }, s)
    let saved ← names
    for (i, piece, s) in children.filter (fun c => some c.1 != last) ++ children.filter (fun c => some c.1 == last) do
      modifyThe Fx fun fx => { fx with asm := fx.asm.map ({ · with
        piece, labels, route := if some i == last then route else none }) }
      setNames saved
      tryCatch (chain s) fun e => throw (e.child i)
  | .branch r _ taken rest => do
    asmJump r taken
    next rest
  | .goto r taken => do
    asmJump r taken
    endPiece .never
  -- `select o as V(x..)` by value: a union stores no tag, so each runtime
  -- component of its `V` payload moves into its local.
  | .selectVal o v _ _ xs rest => do
    let p ← match o with
      | .copy p | .move p => pure p
      | _ => throwE (unsupported "a select of a constant")
    let (_, t) ← match ← place P p with
      | .whole path t => pure (path, t)
      | _ => throwE (unsupported "a select of a place that is not whole")
    let vs ← liftE (enumVariants P t)
    let some (_, us) := vs.find? (·.1 == v)
      | throwE (unsupported "a variant its union does not declare")
    let runtime := (us.zipIdx).filter fun (u, _) => !u.isLogical
    for (x, (u, i)) in xs.zip runtime do
      let _ ← bindLocal P x u
      assign P (.loc x) (.use (.move (.field (.payload p v) (toString i))))
    next rest
  -- A checked empty case eliminates an uninhabited value (types.never).
  | .casePlace _ p _ [] => emit .abort
  | .casePlace _ p _ arms => do
    let (path, t) ← match ← place P p with
      | .whole path t => pure (path, t)
      | .dyn l t => do casePlaceDyn l t arms; return
      | _ => throwE (unsupported "a case on a place that is not whole")
    let saved ← names
    match t with
    | .bool => do
      let arm := fun (n : String) => match arms.findIdx? (·.1 == n) with
        | some i => match arms[i]? with
          | some (_, s) => pure (i, s)
          | none => throwE (unsupported "a case on bool without both arms")
        | none => throwE (unsupported "a case on bool without both arms")
      let (i, yes) ← arm "true"
      let yes ← nested i yes
      setNames saved
      let (i, no) ← arm "false"
      let no ← nested i no
      setNames saved
      emit (.ite (.read path.ir) yes no)
    | _ => do
      let vs ← liftE (enumVariants P t)
      let mut out := []
      for ((v, body), i) in arms.zipIdx do
        let some vi := vs.findIdx? (·.1 == v)
          | throwE (unsupported "a variant its enum does not declare")
        let body ← nested i body
        setNames saved
        out := out ++ [(vi, body)]
      emit (.casePlace path.ir out)
  | .join j _ _ body rest => do
    -- `j` names this join in `rest` alone, not in `body`.
    let l ← newLabel
    let saved ← names
    let after ← nested 0 body
    setNames saved
    let first ← withLabel j l (nested 1 rest)
    emit (.loop l first)
    emit after
  | .loop l _ _ _ _ _ body rest => do
    let id ← newLabel
    let saved ← names
    let inner ← withLabel l id (nested 0 body)
    setNames saved
    emit (.loop id inner)
    emit (← nested 1 rest)
  | .jump j _ => do
    -- in asm code, the text goes on into the label
    if (← getThe Fx).asm.isSome then return ← endPiece (.falls j)
    emit (.brk (← findLabel j))
  | .break l _ => do emit (.brk (← findLabel l))
  | .continue l _ => do emit (.cont (← findLabel l))
  | .ret o _ => do
    if (← getThe Fx).shared.isSome then return ← retShared P o
    let o := (← operand P o).getD .unit
    releaseOpenedSlots 0
    emit (.ret o)
  | .retPlaces ps _ => returnPlaces P ps
  -- Unreachable (its proof of `False`).
  | .absurd _ => do
    if (← getThe Fx).asm.isSome then return ← endPiece .never
    emit .unreachable
  -- A logical trait value has no witness data at runtime. Its
  -- continuation may still contain ordinary computations.
  | .openAny p ty types _ body => do
    if ty.isLogical then return ← next body
    openPackage P p types
    next body
  -- a step: nothing at run time

/-- `case o of ..` where `o` is dynamic, its address in `l`: an `if` on its
tag per arm, each arm's names bound to its payload's places. The arms are
exhaustive (`core.check.case`): the last is the `else` of a test of each
other's tag. -/
partial def caseDyn (l : Nat) (t : Kernel.Ty) (arms : List (String × Option (List String) × Stmt KTm KTy)) :
    LM Unit := do
  let vs ← liftE (enumVariants P t)
  let ly ← liftM (layout P t)
  let tag ← dynTag P l ly
  let saved ← names
  let mut lowered := []
  for ((v, xs, body), i) in arms.zipIdx do
    let some vi := vs.findIdx? (·.1 == v)
      | throwE (unsupported "a variant its enum does not declare")
    let bindArm : LM Unit := do
      for ((x, ft), j) in ((xs.getD []).zip vs[vi]!.2).zipIdx do
        let b ← match ly.variants[vi]![j]! with
          | none => pure (Bind.erased ft)
          | some off => do
            match ← dynPart P l off ft with
            | .dyn p t => pure (Bind.dyn p t)
            | .whole p t => pure (Bind.place p t)
            | _ => throwE "erasure: a payload part is a place"
        setName x b
    let ((), pre) ← liftM (bindArm.run #[])
    let body ← nested i body
    lowered := lowered ++ [(vi, IStmt.block (pre.toList ++ [body]))]
    setNames saved
  tagChain ly tag lowered

/-- `case p of ..` on a dynamic place whose address is in `l`, its arms
reaching the payload through `p` (`core.syntax.case-place`). -/
partial def casePlaceDyn (l : Nat) (t : Kernel.Ty) (arms : List (String × Stmt KTm KTy)) :
    LM Unit := do
  let vs ← liftE (enumVariants P t)
  let ly ← liftM (layout P t)
  let tag ← dynTag P l ly
  let saved ← names
  let mut lowered := []
  for ((v, body), i) in arms.zipIdx do
    let some vi := vs.findIdx? (·.1 == v)
      | throwE (unsupported "a variant its enum does not declare")
    let body ← nested i body
    setNames saved
    lowered := lowered ++ [(vi, body)]
  tagChain ly tag lowered

end

/-- A lowered function, its types still runtime types. -/
structure Lowered where
  name : String
  cAbi : Bool
  /-- It has no body and is what the address in its first parameter is of
  (`Kind.foreignCall`). -/
  through : Bool := false
  params : List (Nat × IMode)
  limits : List (Nat × Nat × Nat) := []
  result : RTy
  locals : List (String × RTy)
  body : Option IStmt
  callees : List Instance
  /-- The statics it refers to: member tables and type records, each at a
  concrete type. -/
  tables : List (Table × Kernel.Ty × List Kernel.Ev) := []
  /-- Runtime types named only by a size, an alignment or a cast. -/
  used : List RTy := []

partial def groupParam (x : String) (m : Mode) (t : Kernel.Ty) : FxM (Bind × List (Nat × IMode)) := do
  let rt ← rtyM P t
  if !rt.isRuntime then return (.erased t, [])
  if let .tuple (first :: rest) .. := t then
    let mut parts := []
    let mut out := []
    for (et, i) in (first :: rest).zipIdx do
      let (b, ps) ← groupParam s!"{x}.{i}" m et
      parts := parts ++ [b]
      out := out ++ ps
    return (.group parts t, out)
  let l ← newLocal x rt
  return (.place ⟨l, []⟩ t, [(l, IMode.ofMode m)])

/-- The IR parameters of core parameter `x` of a concrete type, `x` bound
to them: none for a logical one, one per runtime component for a lent
tuple. -/
def bindParam (x : String) (m : Mode) (t : Kernel.Ty) : FxM (List (Nat × IMode)) := do
  let rt ← rtyM P t
  if !rt.isRuntime then
    modify fun fx => { fx with names := (x, .erased t) :: fx.names }
    return []
  match m, t with
  | .shr, .tuple elems .. | .mut, .tuple elems .. => do
    if elems.any (fun e => match e with | .tuple (_ :: _) .. => true | _ => false) then
      let (b, args) ← groupParam P x m t
      modify fun fx => { fx with names := (x, b) :: fx.names }
      return args
    let mut out := []
    let mut parts := []
    for (et, i) in elems.zipIdx do
      let ert ← rtyM P et
      if ert.isRuntime then
        let l ← newLocal s!"{x}.{i}" ert
        out := out ++ [(l, IMode.ofMode m)]
        parts := parts ++ [some (Path.mk l [])]
      else parts := parts ++ [none]
    modify fun fx => { fx with names := (x, .split parts t) :: fx.names }
    pure out
  | _, _ => do
    let l ← newLocal x rt
    modify fun fx => { fx with names := (x, .place ⟨l, []⟩ t) :: fx.names }
    pure [(l, IMode.ofMode m)]

/-- A parameter that crosses as one address. -/
def bindAddress (x : String) (m : Mode) (t : Kernel.Ty) : FxM (List (Nat × IMode)) := do
  let rt ← rtyM P t
  let l ← newLocal x (if rt.isRuntime then rt else .tuple [])
  let bound := if rt.isRuntime then Bind.place ⟨l, []⟩ t else .erased t
  modify fun fx => { fx with names := (x, bound) :: fx.names }
  pure [(l, IMode.ofMode m)]

/-- [`bindParam`] of a function whose declaration gives the parameter the type
`declared`. One that foreign code calls gets one address for a parameter for
which `oneAddress` says so. -/
def bindDeclared (cAbi : Bool) (declared : Kernel.Ty) (x : String) (m : Mode) (t : Kernel.Ty) :
    FxM (List (Nat × IMode)) := do
  if cAbi && oneAddress m declared then bindAddress P x m t else bindParam P x m t

/-- The arguments that pass on each parameter as it came. -/
def ownArgs (params : List (String × Mode × Kernel.Ty)) : List (Arg KTm KTy) :=
  params.map fun (x, mode, _) =>
    match mode with
    | .val => .val (.move (.loc x))
    | .shr => .shr (.loc x)
    | .mut => .mut (.loc x)

/-- The value of the closed type `t` whose address is in `l`. -/
def atAddress (l : Nat) (t : Kernel.Ty) : LM Bind := do
  let rt ← liftE (rty P t)
  if !rt.isRuntime then return .erased t
  pure (.place ⟨← typedPointer P l rt, [.deref]⟩ t)

/-- A number, or the value of an unsigned variable plus a number. Numbers of
more than 128 bits are left out. -/
partial def limitSide (t : KTm) : Option (Option String × Nat) := do
  let (x, n) ← match t with
    | .nat n => some (none, n)
    | .app (.const "Nat.succ" _) t => (limitSide t).map fun (x, n) => (x, n + 1)
    | .app (.app (.app (.const "PSigma.fst" _) (.const "Nat" _)) _) (.var x) => some (some x, 0)
    | _ => none
  if n < 2 ^ 128 then some (x, n) else none

/-- The values of `x` from `limits` that `fact` leaves. Only `<`, `<=` and
`&&` are read, as written: any other fact is skipped. -/
partial def narrow (x : String) (limits : Nat × Nat) (fact : KTm) : Nat × Nat :=
  let (least, most) := limits
  match fact with
  | .app (.app (.const "And" _) p) q => narrow x (narrow x limits p) q
  | .app (.app (.const "Nat.le" _) a) b =>
    match limitSide a, limitSide b with
    | some (some y, plus), some (none, n) =>
      if y != x then limits else if plus ≤ n then (least, min most (n - plus)) else (1, 0)
    | some (none, n), some (some y, plus) =>
      if y != x then limits else (max least (n - plus), most)
    | _, _ => limits
  | _ => limits

/-- The least and the greatest value that `needs` allows the parameter `x`,
where they are some of its type's values but not all. -/
def paramLimits (sig : FnSig KTm KTy) (x : String) (t : RTy) : Option (Nat × Nat) := do
  let some w := (match t with | .int w false | .size w false => some w | _ => none) | none
  -- A `needs` that takes the name again hides the parameter.
  if sig.needs.any (·.name == x) then none
  let all := (0, 2 ^ w - 1)
  let (least, most) := sig.needs.foldl (init := all) fun limits q => match q.ty with
    | .ty fact => narrow x limits fact
    | _ => limits
  if least ≤ most && (least, most) != all then some (least, most) else none

def finish (fx : Fx) (name : String) (cAbi : Bool) (params : List (Nat × IMode)) (result : RTy)
    (body : Option IStmt) : Lowered :=
  { name, cAbi, params, result, locals := fx.locals.toList, body, callees := fx.callees.toList
    tables := fx.tables.toList, used := fx.used.toList }

/-- Lower one specialized instance. -/
def lowerSpecialized (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let some sig := runtimeSig P inst.name
    | .error (EraseError.of (unsupported "a call of a function the program does not declare"))
  let s ← bindTypes sig.typeParams inst.types
  let evs := evidenceFor sig.typeParams inst.evidence
  let (params, ret) := closeSigEv P sig sig.typeParams s evs
  let go : FxM (List (Nat × IMode) × List (Nat × Nat × Nat) × RTy × Option IStmt) := do
    let mut out := []
    let mut limits := []
    for ((x, m, t), _, _, declared) in params.zip sig.params do
      let ps ← bindDeclared P sig.cAbi declared x m t
      if let ([(l, .value)], some (least, most)) := (ps, paramLimits sig x (← rtyM P t)) then
        limits := limits ++ [(l, least, most)]
      out := out ++ ps
    let result ← liftM (resultRty P ret)
    let body ← match P.bodyOf inst.name with
      | some b => do
          modify fun fx => { fx with ended := endedNames b }
          let named ← nameSignaturePointers P sig.needs b
          let body ← block P b
          pure (some (if named.isEmpty then body else .block (named.toList ++ [body])))
      | none => pure none
    pure (out, limits, result, body)
  let ((ps, limits, result, body), fx) ← go.run
    { types := s, word, shares, params := sig.typeParams, evidence := evs }
  let name := if inst.types.isEmpty then inst.name else inst.key
  -- foreign code calls the function that converts the result
  let cAbi := sig.cAbi && !(body.isSome && (← convertsResult P sig))
  pure { finish fx name cAbi ps result body with limits }

/-- Move the value of the enum `t` into the struct that C sees: the
statements and the struct. Bytes of the union that the variant doesn't use stay
unset, as they do in C. -/
partial def convertResult (value : Nat) (t : RTy) : FxM (List IStmt × Nat) := do
  let out ← temp (.cResult t)
  let mut arms := []
  let mut member := 0
  for ((_, ts), v) in (← liftM (enumVariants P t.toTy)).zipIdx do
    let mut arm := [IStmt.assign ⟨out, [.field 0]⟩ (.use (.integer 8 false v))]
    let mut binds := []
    for held in ts do
      let held ← rtyM P held
      if !held.isRuntime then continue
      let mut x ← temp held
      binds := binds ++ [x]
      if held == .tuple [] then continue
      if ← liftM (isCStruct P held) then
        let (inner, y) ← convertResult x held
        arm := arm ++ inner
        x := y
      arm := arm ++ [.assign ⟨out, [.field 1]⟩
        (.enum (RTy.cPayload t).show member [.read ⟨x, []⟩])]
      member := member + 1
    arms := arms ++ [(v, binds, .block arm)]
  pure ([.case (.read ⟨value, []⟩) arms], out)

/-- The function that foreign code calls for one that returns such a value: it
calls that one with the same arguments, and converts what it returns. -/
def lowerCResult (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let some sig := runtimeSig P inst.name
    | .error (EraseError.of (unsupported "a call of a function the program does not declare"))
  let s ← bindTypes sig.typeParams inst.types
  let evs := evidenceFor sig.typeParams inst.evidence
  let (closed, ret) := closeSigEv P sig sig.typeParams s evs
  let go : FxM (List (Nat × IMode) × RTy × IStmt) := do
    let mut params := []
    for ((x, m, t), _, _, declared) in closed.zip sig.params do
      params := params ++ (← bindDeclared P sig.cAbi declared x m t)
    let args := params.map fun (l, m) => match m with
      | .value => IArg.value (.read ⟨l, []⟩)
      | .shared => .shared ⟨l, []⟩
      | .mutable => .mutable ⟨l, []⟩
    let result ← liftM (resultRty P ret)
    let value ← temp result
    let g ← callee P inst.name inst.types inst.evidence
    let (ss, out) ← convertResult P value result
    pure (params, .cResult result,
      .block ([.assign ⟨value, []⟩ (.call g args)] ++ ss ++ [.ret (.read ⟨out, []⟩)]))
  let ((ps, result, body), fx) ← go.run { types := s, word, params := sig.typeParams, evidence := evs }
  let name := if inst.types.isEmpty then inst.name ++ cResultSuffix else inst.key
  pure (finish fx name true ps result (some body))

/-- The function that calls through a pointer of an `extern fn` type: it takes
the address, then what the pointer's type takes. -/
def lowerForeignCall (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let [t@(.externFn modes params ret)] := inst.types
    | .error (EraseError.of (unsupported "a call through a value not a function pointer"))
  let go : FxM (List (Nat × IMode) × RTy) := do
    let mut out ← bindParam P "$function" .val t
    for ((m, t), i) in (modes.zip params).zipIdx do
      let x := s!"${i}"
      out := out ++ (← if ← liftM (addressBehind P m t) then bindAddress P x m t else bindParam P x m t)
    pure (out, ← rtyM P ret)
  let ((ps, result), fx) ← go.run { types := [], word }
  pure { finish fx inst.key true ps result none with through := true }

/-- The shared body of a generic function: its type parameters stay
parameters, each given by witnesses and member tables at run time. -/
def lowerShared (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let some sig := sharedSig P inst.name
    | .error (EraseError.of (unsupported "a call of a function the program does not declare"))
  let go : FxM (List (Nat × IMode) × RTy × IStmt) := do
    let mut params := []
    let mut records := []
    let mut tables := []
    for p in sig.typeParams do
      let r ← newLocal s!"{p.name}.record" bytePtr
      params := params ++ [(r, IMode.value)]
      records := records ++ [(p.name, r)]
    for p in sig.typeParams do
      for b in boundRefs P p do
        let l ← newLocal s!"{p.name}.{b.trait}" (.ptr (.table b.trait))
        params := params ++ [(l, IMode.value)]
        tables := tables ++ [((p.name, b.trait, b.args), l)]
    let mut enums := []
    for (t, i) in (sharedEnums P sig).zipIdx do
      let l ← newLocal s!"enum{i}" (.ptr (← liftM (enumWordsRty P t)))
      params := params ++ [(l, IMode.value)]
      enums := enums ++ [(tyKey t, l)]
    let mut dynParams := []
    for (x, m, t) in sig.params do
      if mentionsParam t then
        let l ← newLocal x bytePtr
        params := params ++ [(l, IMode.value)]
        dynParams := dynParams ++ [(x, l, t)]
      else
        params := params ++ (← bindParam P x m t)
    let (out, result) ← match sig.ret with
      | .owned ret =>
        if mentionsParam ret then do
          let l ← newLocal "out" bytePtr
          params := params ++ [(l, IMode.value)]
          pure (some (l, ret), RTy.tuple [])
        else do pure (none, ← liftM (resultRty P sig.ret))
      -- An accessor: a pointer per place, a byte pointer where generic.
      | .places cs => do pure (none, ← liftM (sharedPlacesRty P cs))
    let mark ← newLocal "mark" (← wordR)
    modify fun fx => { fx with shared := some { params := [], records, tables, enums, out, mark, result } }
    entry (.assign ⟨mark, []⟩ .slotMark)
    for (name, r) in records do
      loadWitness P name r
    for (x, l, t) in dynParams do
      modify fun fx => { fx with names := (x, .dyn l t) :: fx.names }
    let some b := P.bodyOf inst.name | throw (EraseError.of (unsupported "a bodiless generic function, shared"))
    let named ← nameSignaturePointers P sig.needs b
    let body ← block P b
    pure (params, result, .block ((← sh).prologue.toList ++ named.toList ++ [body]))
  let ((ps, result, body), fx) ← go.run { types := [], word, shares, scope := sig.typeParams }
  pure (finish fx s!"{inst.name}<shared>" false ps result (some body))

/-- The shared glue of a constructor, `fn(record: *u8, value: *u8)`: the
drop entry of the records made in a shared body for its dynamic types
(issues/witness-table-dictionaries.md, R1). Its type parameters' records
are the record's arguments. -/
def lowerSharedGlue (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let [t] := inst.types | throw (EraseError.of (unsupported "shared glue of other than one type"))
  let names ← match t with
    | .array (.param name) _ => pure [name]
    | .named _ as _ _ | .tuple as .. => pure (as.filterMap fun | .param n => some n | _ => none)
    | _ => throw (EraseError.of (unsupported "shared glue of this type"))
  let go : FxM (List (Nat × IMode) × IStmt) := do
    let record ← newLocal "record" bytePtr
    let x ← newLocal "x" bytePtr
    let mark ← newLocal "mark" (← wordR)
    let state : Shared := { params := [], records := [], tables := [], out := none, mark, result := .tuple [] }
    modify fun fx => { fx with shared := some state }
    entry (.assign ⟨mark, []⟩ .slotMark)
    let n := names.length
    let bounds := (declParams P t).flatMap fun p => (boundRefs P p).map (p.name, ·)
    let rp ← temp (.ptr (.record (n + bounds.length)))
    let it ← typeOf P (.ptr (.record (n + bounds.length)))
    entry (.assign ⟨rp, []⟩ (.pointerCast (.read ⟨record, []⟩) it))
    for (p, i) in names.zipIdx do
      let r ← newLocal s!"{p}.record" bytePtr
      entry (.assign ⟨r, []⟩ (.use (.read ⟨rp, [.deref, .field recordWords, .element (.literal i)]⟩)))
      modifySh fun s => { s with records := s.records ++ [(p, r)] }
      loadWitness P p r
    -- The member tables of the declared bounds, after the records.
    for ((p, b), j) in bounds.zipIdx do
      let tp : RTy := .ptr (.table b.trait)
      let tid ← typeOf P tp
      let l ← newLocal s!"{p}.{b.trait}" tp
      let ent ← entryRead ⟨rp, [.deref, .field recordWords, .element (.literal (n + j))]⟩ bytePtr
      entry (.assign ⟨l, []⟩ (.pointerCast ent tid))
      modifySh fun s => { s with tables := s.tables ++ [((p, b.trait, b.args), l)] }
    let (work, pre) ← (glueDyn P x t).run #[]
    let body := pre.toList ++ [work, .slotRelease (.read ⟨mark, []⟩), .ret .unit]
    pure ([(record, .value), (x, .value)], .block ((← sh).prologue.toList ++ body))
  let ((ps, body), fx) ← go.run { types := [], word }
  pure (finish fx inst.key false ps (.tuple []) (some body))


/-- A generic function at concrete type arguments, of the instance's own
signature: a call of its shared body. It stands where the function is not
called directly, as for its address. -/
def lowerAdapter (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) :
    Except EraseError Lowered := do
  let some sig := sharedSig P inst.name
    | .error (EraseError.of (unsupported "a call of a function the program does not declare"))
  let s ← bindTypes sig.typeParams inst.types
  let evs := evidenceFor sig.typeParams inst.evidence
  -- its associated types close by the instance's evidence
  let (closed, closedRet) := closeSigEv P sig sig.typeParams s evs
  let go : LM (List (Nat × IMode) × RTy) := do
    let mut params := []
    for (x, m, t) in closed do
      params := params ++ (← liftM (bindParam P x m t))
    let resultRt ← liftE (resultRty P closedRet)
    if let .places comps := closedRet then
      -- An accessor: the shared body's pointers, typed at this instance's
      -- types.
      let held := "$held"
      holdSharedFn P held inst.name sig inst.types inst.evidence (ownArgs sig.params)
      returnPlaces P (match comps with
        | [_] => [.loc held]
        | _ => (List.range comps.length).map fun i => .field (.loc held) (toString i))
    else
      let value ← callSharedFn P inst.name sig inst.types inst.evidence (ownArgs sig.params) none
      let r ← liftM (temp resultRt)
      emit (.assign ⟨r, []⟩ value)
      emit (.ret (.read ⟨r, []⟩))
    pure (params, resultRt)
  let (((ps, result), body), fx) ← (go.run #[]).run
    { types := s, word, shares, params := sig.typeParams, evidence := evs }
  pure (finish fx inst.key false ps result (some (.block body.toList)))

/-- The evidence of type parameters for their own bounds: those bounds. -/
def ownBoundEvs (params : List Kernel.TyParam) : List Kernel.Ev :=
  params.flatMap fun p => p.bounds.zipIdx.map fun (_, k) => .bound (.param p.name) k []

/-- The table that an entry was read from comes first (`thunkAbi`). -/
def tableParam (I : String) : LM Nat := liftM (newLocal "table" (.ptr (.table I)))

/-- The record of each type parameter of an entry, and the tables of their
bounds: (type parameter, trait, type arguments). -/
structure Witnesses where
  records : List (String × Nat) := []
  tables : List ((String × String × List Kernel.Ty) × Nat) := []

/-- The member's own type parameters follow it, as in a shared body: their
records, then the tables of their bounds, each bound as `at'` gives it. -/
def witnessParams (own : List Kernel.TyParam) (at' : Kernel.Bound → Kernel.Bound) :
    LM (List (Nat × IMode) × Witnesses) := do
  let mut params := []
  let mut w : Witnesses := {}
  for p in own do
    let r ← liftM (newLocal s!"{p.name}.record" bytePtr)
    params := params ++ [(r, IMode.value)]
    w := { w with records := w.records ++ [(p.name, r)] }
  for p in own do
    for b in boundRefs P p do
      let l ← liftM (newLocal s!"{p.name}.{b.trait}" (.ptr (.table b.trait)))
      params := params ++ [(l, IMode.value)]
      w := { w with tables := w.tables ++ [((p.name, b.trait, (at' b).args), l)] }
  pure (params, w)

/-- What an entry was called with, for a call of the function behind it,
whose type parameters stay parameters. -/
structure Passed where
  params : List (Nat × IMode)
  args : List (Arg KTm KTy)
  binds : List (String × Bind)
  /-- Where a result that the member declares generic goes. -/
  out : Option Nat
  /-- The result of that function. -/
  ret : Kernel.Ty
  /-- The runtime result of the entry. -/
  result : RTy

/-- The values an entry takes. `sig` is the member's signature, and `closed`
and `closedRet` are that of the function behind it: the entry has the
member's ABI, and an override may spell a type of it concretely. -/
def passed (sig : FnSig KTm KTy) (closed : List (String × Mode × Kernel.Ty))
    (closedRet : Result KTm KTy) : LM Passed := do
  let mut params := []
  let mut binds : List (String × Bind) := []
  for ((x, mode, decl), (_, _, ct)) in sig.params.zip closed do
    if !mentionsParam decl then
      params := params ++ (← liftM (bindParam P x mode ct))
      continue
    let l ← liftM (newLocal x bytePtr)
    params := params ++ [(l, IMode.value)]
    binds := binds ++ [(x, ← if mentionsParam ct then pure (.dyn l ct) else atAddress P l ct)]
  let (.owned declRet, .owned ret) := (sig.ret, closedRet)
    | throwE (unsupported "a trait member that returns places, through a bound")
  let args := ownArgs sig.params
  if mentionsParam declRet then
    let l ← liftM (newLocal "out" bytePtr)
    pure { params := params ++ [(l, .value)], args, binds, out := some l, ret, result := .tuple [] }
  else pure { params, args, binds, out := none, ret, result := ← liftE (resultRty P closedRet) }

/-- Start an entry with these witnesses. -/
def beginEntry (result : RTy) (w : Witnesses) : LM Unit := do
  let mark ← liftM (wordR >>= newLocal "mark")
  modifyThe Fx fun fx => { fx with
    shared := some { params := [], records := w.records, tables := w.tables, out := none, mark, result } }
  liftM (entry (.assign ⟨mark, []⟩ .slotMark))

/-- Pass on what an entry was called with by `call`, given the arguments and
where a dynamic result goes. -/
def passOn (p : Passed) (call : List (Arg KTm KTy) → Option IOperand → LM IValue) : LM Unit := do
  for (x, b) in p.binds do
    modifyThe Fx fun fx => { fx with names := (x, b) :: fx.names }
  let value ← match p.out, mentionsParam p.ret with
    | some o, false => do
      -- A concrete result, written through the address it came with.
      let v ← call p.args none
      let dst ← typedPointer P o (← liftE (rty P p.ret))
      emit (.assign ⟨.local dst, [.deref]⟩ v)
      pure none
    | some o, true => do
      let v ← call p.args (some (.read ⟨.local o, []⟩))
      let u ← liftM (temp (.tuple []))
      emit (.assign ⟨.local u, []⟩ v)
      pure none
    | none, _ => do
      let v ← call p.args none
      let r ← liftM (temp p.result)
      emit (.assign ⟨.local r, []⟩ v)
      pure (some r)
  emit (.slotRelease (.read ⟨.local (← liftM sh).mark, []⟩))
  emit (.ret (match value with | some r => .read ⟨.local r, []⟩ | none => .unit))

/-- The entry of a member table for a generic member: its own type
parameters stay parameters, given by records and tables as in a shared
body, and the implementation's function is called through its shared body
at the implementation's arguments and those parameters. -/
def lowerGenericThunk (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) (I m : String) (sig : FnSig KTm KTy) : Except EraseError Lowered := do
  let s ← traitSubst P I inst.types
  let lead := (← traitDecl P I).lead
  let evs := evidenceFor lead inst.evidence
  let (closed, closedRet) := closeSigEv P sig lead s evs
  let go : LM (List (Nat × IMode) × RTy × List IStmt) := do
    let table ← tableParam I
    let (own, w) ← witnessParams P sig.typeParams (boundAt P · lead s evs)
    let p ← passed P sig closed closedRet
    beginEntry p.result w
    for (name, r) in w.records do
      liftM (loadWitness P name r)
    let types : List Kernel.Ty := sig.typeParams.map fun p => .param p.name
    -- the member's own type parameters meet their bounds by those bounds
    let some (g, types, evs, _, _, _) ← targetEv P
        { callee := .member I inst.types m, types, evidence := inst.evidence ++ ownBoundEvs sig.typeParams }
      | throwE (unsupported "a runtime member implemented by a logical function")
    let call : Target KTm KTy := { callee := .fn g, types, evidence := evs }
    passOn P p fun args dest => do
      let some v ← callShared P call args dest
        | throwE (unsupported "a call of a function that is not generic")
      pure v
    pure ((table, .value) :: own ++ p.params, p.result, (← liftM sh).prologue.toList)
  let (((ps, result, prologue), body), fx) ← (go.run #[]).run { types := s, word, shares, params := lead, evidence := evs }
  pure (finish fx inst.key false ps result (some (.block (prologue ++ body.toList))))

/-- Read the records of the type parameters `need`, and the tables of their
bounds, from the block at this field of the member table (`blockOf`). -/
def givenWitnesses (table field : Nat) (need : List Kernel.TyParam) : LM Unit := do
  let scope := (← getThe Fx).scope
  let bounds := need.flatMap fun p =>
    (boundRefs P p).map fun b => (p.name, boundAt P b [] [] [] scope)
  let words := need.length + bounds.length
  if words == 0 then return
  let cast (v : IOperand) (pointee : RTy) : FxM Nat := do
    let it ← typeOf P (.ptr pointee)
    let l ← temp (.ptr pointee)
    entry (.assign ⟨l, []⟩ (.pointerCast v it))
    pure l
  let block ← liftM (entryRead ⟨table, [.deref, .field field]⟩ bytePtr)
  let block ← liftM (cast block (.array bytePtr words))
  let word (i : Nat) := entryRead ⟨block, [.deref, .element (.literal i)]⟩ bytePtr
  for (p, i) in need.zipIdx do
    let .read ⟨.local l, _⟩ ← liftM (word i) | throwE "erasure: a word that is not a temporary"
    liftM (modifySh fun s => { s with records := s.records ++ [(p.name, l)] })
  for ((p, b), i) in bounds.zipIdx do
    let l ← liftM (do cast (← word (need.length + i)) (.table b.trait))
    liftM (modifySh fun s => { s with tables := s.tables ++ [((p, b.trait, b.args), l)] })

/-- The entry of member tables that runs the shared body of `inst`'s
function, at any type: it finds the type arguments of the implementation in
the table (`Given`). -/
def lowerEntry (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) (I m : String) :
    Except EraseError Lowered := do
  let g := inst.name
  let some (_, sig) := (← runtimeMembers P I).find? (·.1 == m)
    | throw (EraseError.of (unsupported "a member its trait does not declare"))
  let some callee := sharedSig P g
    | throw (EraseError.of (unsupported "a call of a function the program does not declare"))
  let lead := callee.typeParams.length - sig.typeParams.length
  let go : LM (List (Nat × IMode) × RTy × List IStmt) := do
    let table ← tableParam I
    let ownBound := fun b => boundAt P b [] [] [] callee.typeParams
    let (own, w) ← witnessParams P (callee.typeParams.drop lead) ownBound
    let p ← passed P sig callee.params callee.ret
    beginEntry p.result w
    let field ← liftE (do (← givenTo P I m g).field P I)
    givenWitnesses P table field (callee.typeParams.take lead)
    for p in callee.typeParams do
      let some r := (← liftM sh).records.lookup p.name
        | throwE (unsupported "a type parameter without its record")
      liftM (loadWitness P p.name r)
    let types : List Kernel.Ty := callee.typeParams.map fun p => .param p.name
    passOn P p (callSharedFn P g callee types (ownBoundEvs callee.typeParams))
    pure ((table, .value) :: own ++ p.params, p.result, (← liftM sh).prologue.toList)
  let (((ps, result, prologue), body), fx) ←
    (go.run #[]).run { types := [], word, shares, scope := callee.typeParams }
  pure (finish fx inst.key false ps result (some (.block (prologue ++ body.toList))))

/-- The entry of a member table: member `member` of trait `I` at the
concrete type `inst.types[0]`, taking and giving values of type `Self` by
address. -/
def lowerThunk (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) (I : String) (member : Nat) : Except EraseError Lowered := do
  let members ← runtimeMembers P I
  let some (m, sig) := members[member]? | throw (EraseError.of (unsupported "a member its trait does not declare"))
  if !sig.typeParams.isEmpty then return ← lowerGenericThunk P shares word inst I m sig
  let s ← traitSubst P I inst.types
  let lead := (← traitDecl P I).lead
  let evs := evidenceFor lead inst.evidence
  let (closed, closedRet) := closeSigEv P sig lead s evs
  let go : LM (List (Nat × IMode) × RTy) := do
    let mut params := [(← tableParam I, IMode.value)]
    for ((x, mode, t), (_, _, ct)) in sig.params.zip closed do
      if !mentionsParam t then
        params := params ++ (← liftM (bindParam P x mode t))
        continue
      let l ← liftM (newLocal x bytePtr)
      params := params ++ [(l, IMode.value)]
      setName x (← atAddress P l ct)
    let .owned ret := sig.ret | throwE (unsupported "a trait member that returns places, through a bound")
    let some value ← call P { callee := .member I inst.types m, evidence := inst.evidence } (ownArgs sig.params)
      | throwE (unsupported "a runtime member implemented by a logical function")
    let retRt ← liftE (resultRty P closedRet)
    if mentionsParam ret then
      let out ← liftM (newLocal "out" bytePtr)
      params := params ++ [(out, IMode.value)]
      let dst ← typedPointer P out retRt
      emit (.assign ⟨dst, [.deref]⟩ value)
      emit (.ret .unit)
      pure (params, RTy.tuple [])
    else
      let r ← liftM (temp retRt)
      emit (.assign ⟨r, []⟩ value)
      emit (.ret (.read ⟨r, []⟩))
      pure (params, retRt)
  let (((ps, result), body), fx) ← (go.run #[]).run { types := s, word, shares, params := lead, evidence := evs }
  pure (finish fx inst.key false ps result (some (.block body.toList)))

/-- A call of the `Drop` implementation's function `f` on the value at `p`,
of the closed type `t`: it ends what of the value is left
(`core.check.drop-def`). Nothing calls the glue of a type whose `drop` borrows
or gives something (`values.drop.discard`), so that has no work. -/
def dropOwn (p : IPlace) (t : Kernel.Ty) (f : String × List Kernel.Ty × List Kernel.Ev) :
    FxM IStmt := do
  let (g, types, evidence) := f
  let some lent := dropsFreely P g types evidence (← get).scope | return .block []
  let go : LM Unit := do
    setName "$dropped0" (.place ⟨p.root, p.path⟩ t)
    let mut args := [Arg.mut (.loc "$dropped0")]
    for ((mode, t), i) in lent.zipIdx do
      let x := s!"$dropped{i + 1}"
      setName x (nothingOf t)
      args := args ++ [if mode == .mut then .mut (.loc x) else .shr (.loc x)]
    let some v ← call P { callee := .fn g, types, evidence } args
      | throwE (unsupported "a drop with an erased function")
    let u ← liftM (newLocal s!"$u{(← getThe Fx).locals.size}" (.tuple []))
    emit (.assign ⟨u, []⟩ v)
  let ((), out) ← go.run #[]
  pure (match out.toList with
    | [one] => one
    | all => .block all)

/-- The drop glue of a concrete type: `fn(x: &mut T)`, its body
`dropOwn` or `glueBody` followed by a return. -/
def lowerGlue (shares : String → List Kernel.Ty → List Kernel.Ev → Bool) (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let [t] := inst.types | throw (EraseError.of (unsupported "drop glue of other than one type"))
  let go : FxM (List (Nat × IMode) × IStmt) := do
    let x ← newLocal "x" (← rtyM P t)
    if let .any bs _ payload := t then
      if mentionsParam payload then
        let run : LM Unit := do
          setName "x" (.place ⟨x, []⟩ t)
          let ps := (P.inAny bs).scope.drop P.scope.length
          openPackage P (.loc "x") (ps.map (·.name))
          let call ← payloadDrop P payload (.anyPayload (.loc "x"))
          let u ← liftM (temp (.tuple []))
          emit (.assign ⟨u, []⟩ call)
        let (_, stmts) ← run.run #[]
        return ([(x, IMode.mutable)], .block [.block stmts.toList, .ret .unit])
    let work ← match dropFn P t with
      | some f => dropOwn P ⟨x, []⟩ t f
      | none => glueBody P ⟨x, []⟩ t
    pure ([(x, IMode.mutable)], .block [work, .ret .unit])
  let ((ps, body), fx) ← go.run { types := [], word, shares }
  pure (finish fx inst.key false ps (.tuple []) (some body))

/-- The drop entry of a concrete type's record, `fn(record: *u8, value:
*u8)`: the type's drop glue on the value, or nothing for the entry of the
types with no cleanup. -/
def lowerRecordDrop (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let go : LM (List (Nat × IMode)) := do
    let record ← liftM (newLocal "record" bytePtr)
    let x ← liftM (newLocal "x" bytePtr)
    if let [t] := inst.types then
      let rt ← liftE (rty P t)
      let p ← typedPointer P x rt
      let g ← liftM (glue P t)
      let u ← liftM (temp (.tuple []))
      emit (.assign ⟨u, []⟩ (.call g [.mutable ⟨p, [.deref]⟩]))
    emit (.ret .unit)
    pure [(record, .value), (x, .value)]
  let ((ps, body), fx) ← (go.run #[]).run { types := [], word }
  pure (finish fx inst.key false ps (.tuple []) (some (.block body.toList)))

/-! ### The layout of an enum whose types only a run knows

One function of the program (`body/enum_layout.rs`), by the rule of
`Proverb.SpareValues`. It gets the number of variants and a table of `u64` words:
room for the result, then for each variant its header and `partWords` words for
each field. It writes the result, the header and, in the first word of a field,
its offset. -/
namespace EnumLayout

/-- An expression of `u64`, or of `bool` for a comparison. -/
inductive E where
  | var (x : Nat)
  | num (n : Nat)
  | op (op : IOp) (a b : E)
  /-- the word at this position of the table -/
  | word (at_ : E)
  deriving Inhabited

structure State where
  table : Nat
  labels : Nat := 0
  /-- The statements of the block being made. -/
  out : Array IStmt := #[]

abbrev CM := StateT State FxM

def put (st : IStmt) : CM Unit := modify fun s => { s with out := s.out.push st }
def fresh (rt : RTy := .int 64 false) : CM Nat := liftM (temp rt)

instance : Coe Nat E := ⟨.var⟩
def add (a b : E) : E := .op .add a b
def sub (a b : E) : E := .op .sub a b
def mul (a b : E) : E := .op .mul a b
def and (a b : E) : E := .op .and a b
def eq (a b : E) : E := .op .eq a b
def lt (a b : E) : E := .op .lt a b
def le (a b : E) : E := .op .le a b
def at_ (base i : Nat) : E := .word (add (.var base) (.num i))
/-- `n` rounded up to a multiple of `a`, a power of two. -/
def up (n a : E) : E := and (sub (add n a) (.num 1)) (sub (.num 0) a)

mutual
partial def eval : E → CM IOperand
  | .var x => pure (.read ⟨x, []⟩)
  | .num n => pure (u64C n)
  | .op op a b => do
    let a ← eval a
    let b ← eval b
    let compares := op matches .eq | .lt | .le
    let to ← fresh (if compares then .bool else .int 64 false)
    put (.assign ⟨to, []⟩ (.prim op (if compares || op == .and then .checked else .wrapping) a b))
    pure (.read ⟨to, []⟩)
  | .word i => do
    let p ← address i
    let to ← fresh
    put (.assign ⟨to, []⟩ (.use (.read ⟨p, [.deref]⟩)))
    pure (.read ⟨to, []⟩)

partial def address (i : E) : CM Nat := do
  let mut bytes ← eval (mul i (.num 8))
  if (← getThe Fx).word != 64 then
    let usize ← liftM (m := FxM) wordR
    let it ← liftM (m := FxM) (typeOf P usize)
    let to ← fresh usize
    put (.assign ⟨to, []⟩ (.convert .wrapping bytes it))
    bytes := .read ⟨to, []⟩
  let to ← fresh (.ptr (.int 64 false))
  put (.assign ⟨to, []⟩ (.offset (.read ⟨(← get).table, []⟩) bytes))
  pure to
end

def set (x : Nat) (e : E) : CM Unit := do
  let v ← eval P e
  put (.assign ⟨x, []⟩ (.use v))
def new (e : E) : CM Nat := do
  let x ← fresh
  set P x e
  pure x
def store (i e : E) : CM Unit := do
  let v ← eval P e
  let p ← address P i
  put (.assign ⟨p, [.deref]⟩ (.use v))
def block (body : CM Unit) : CM IStmt := do
  let outer := (← get).out
  modify fun s => { s with out := #[] }
  body
  let all := (← get).out
  modify fun s => { s with out := outer }
  pure (.block all.toList)
def either (c : E) (yes no : CM Unit) : CM Unit := do
  let c ← eval P c
  let yes ← block yes
  let no ← block no
  put (.ite c yes no)
def when' (c : E) (yes : CM Unit) : CM Unit := either P c yes (pure ())

/-- `body` for each number below `n`. -/
def each (n : E) (body : Nat → CM Unit) : CM Unit := do
  let label := (← get).labels
  modify fun s => { s with labels := s.labels + 1 }
  let i ← new P (.num 0)
  let body ← block do
    when' P (eq i n) (put (.brk label))
    body i
    set P i (add i (.num 1))
  put (.loop label body)

/-- `body` for each variant, with its position and that of its header. -/
def variants (n : Nat) (body : Nat → Nat → CM Unit) : CM Unit := do
  let h ← new P (.num resultWords)
  each P n fun v => do
    body v h
    set P h (add (add h (.num headerWords)) (mul (at_ h 0) (.num partWords)))

/-- Place the fields of a variant from `stop` on, which becomes their end.
`body` gets the position and the offset of each field. -/
def place (h stop : Nat) (body : Nat → Nat → CM Unit) : CM Unit :=
  each P (at_ h 0) fun i => do
    let f ← new P (add (add h (.num headerWords)) (mul i (.num partWords)))
    let here ← new P (up stop (at_ f 1))
    set P stop (add here (at_ f 0))
    body f here

def raise (x : Nat) (e : E) : CM Unit := do
  let e ← new P e
  when' P (lt x e) (set P x e)

/-- The ones of a number of this many bytes, and at most 64. -/
def mask (bytes : E) : CM Nat := do
  let bytes ← new P bytes
  let to ← new P (.num (2 ^ 64 - 1))
  when' P (lt bytes (.num 8)) do
    set P to (sub (.op .shl (.num 1) (mul bytes (.num 8))) (.num 1))
  pure to

/-- The spare values of a type in variables. -/
structure Spares where
  start : Nat
  bytes : Nat
  first : Nat
  last : Nat

/-- How many values are spare. For a number of 16 bytes it is what is left over
by 2^64. -/
def count (s : Spares) : CM Nat := do
  let m ← mask P s.bytes
  new P (and (sub (sub s.first s.last) (.num 1)) m)

/-- Whether `a` has more spare values than `b`, as 1 or 0. -/
def more (a b : Spares) : CM Nat := do
  let x ← count P a
  let y ← count P b
  let more ← new P (.num 0)
  when' P (lt y x) (set P more (.num 1))
  -- a number of 16 bytes has more than any other
  when' P (eq a.bytes (.num 16)) (when' P (lt b.bytes (.num 16)) (set P more (.num 1)))
  when' P (eq b.bytes (.num 16)) (when' P (lt a.bytes (.num 16)) (set P more (.num 0)))
  pure more

def newSpares (start bytes first last : E) : CM Spares := do
  pure { start := ← new P start, bytes := ← new P bytes, first := ← new P first, last := ← new P last }
def copy (to src : Spares) : CM Unit := do
  set P to.start src.start
  set P to.bytes src.bytes
  set P to.first src.first
  set P to.last src.last

/-- How far a number is from 0, as a signed one. -/
def far (x m : Nat) : CM Nat := do
  let far ← new P x
  let back ← new P (add (sub m x) (.num 1))
  when' P (lt back far) (set P far back)
  pure far

/-- The first of `n` spare numbers in a row, and what is left (`Spare.take`). -/
def take (s : Spares) (n : Nat) : CM (Nat × Spares) := do
  let m ← mask P s.bytes
  let before ← new P (and (sub s.first n) m)
  let after ← new P (and (add s.last (.num 1)) m)
  let stop ← new P (and (add s.last n) m)
  let front ← new P (.num 0)
  when' P (le s.first s.last) do
    either P (le s.first (sub m s.last))
      (when' P (le n s.first) (set P front (.num 1)))
      (when' P (le (.num 1) stop) (when' P (le stop s.last) (set P front (.num 1))))
  when' P (eq n (.num 1)) do
    -- all but the numbers 0 and 1
    let other ← new P (.num 1)
    when' P (eq s.first (.num 0)) (when' P (eq s.last (.num 1)) (set P other (.num 0)))
    when' P (eq other (.num 1)) do
      let x ← far P before m
      let y ← far P after m
      set P front (.num 0)
      when' P (le x y) (set P front (.num 1))
  let number ← new P after
  let left ← newSpares P s.start s.bytes s.first stop
  when' P (eq front (.num 1)) do
    set P number before
    set P left.first before
    set P left.last s.last
  pure (number, left)

/-- The whole function (`SpareValues.enum`). `integers` are the sizes of the
integers that are aligned to them. -/
def layout (n : Nat) (integers : List Nat) : CM Unit := do
  let zero : E := .num 0
  let one : E := .num 1
  -- the largest variant, the last of several
  let held ← new P zero
  let size ← new P zero
  let spare ← newSpares P zero zero zero zero
  let align ← new P one
  -- the smallest alignment of a variant's first field with bytes
  let lead ← new P (.num (2 ^ 64 - 1))
  -- the first and the last variant that can have values
  let low ← new P zero
  let high ← new P zero
  let never ← new P one
  -- the first two and the last two that are there
  let there ← new P zero
  let first1 ← new P zero
  let first2 ← new P zero
  let last1 ← new P zero
  let last2 ← new P zero
  variants P n fun v h => do
    let stop ← new P zero
    let most ← newSpares P zero zero zero zero
    let al ← new P one
    let first ← new P zero
    let lacks ← new P zero
    place P h stop fun f here => do
      let of ← newSpares P (add here (at_ f 2)) (at_ f 3) (at_ f 4) (at_ f 5)
      let more ← more P of most
      when' P (eq more one) (copy P most of)
      raise P al (at_ f 1)
      raise P lacks (at_ f 6)
      when' P (eq first zero) (when' P (lt zero (at_ f 0)) (set P first (at_ f 1)))
    let whole ← new P (up stop al)
    store P (add h one) whole
    store P (add h (.num 2)) al
    when' P (le size whole) do
      set P held v
      set P size whole
      copy P spare most
    raise P align al
    when' P (lt zero first) (when' P (lt first lead) (set P lead first))
    let is ← new P one
    either P (eq lacks zero)
      (do
        when' P (eq never one) (set P low v)
        set P high v
        set P never zero)
      (when' P (eq stop zero) (set P is zero))
    when' P (eq is one) do
      when' P (eq there zero) (set P first1 v)
      when' P (eq there one) (set P first2 v)
      set P last2 last1
      set P last1 v
      set P there (add there one)

  -- where no variant starts at its own place
  let start ← new P zero
  let inside ← new P zero
  let bytes ← new P zero
  let first ← new P zero
  let src ← new P zero
  let number ← new P zero
  let here ← new P zero
  let only ← new P first1
  when' P (lt one there) do
    -- with a number of its own
    set P start one
    when' P (le (.num 256) high) (set P start (.num 2))
    when' P (le (.num 65536) high) (set P start (.num 4))
    let stop ← new P zero
    variants P n fun _ h => do
      let all ← new P start
      place P h all fun _ _ => pure ()
      raise P stop all
    let al ← new P align
    raise P al start
    let wide ← new P start
    for bytes in integers do
      when' P (eq lead (.num bytes)) (raise P wide lead)
    let own ← newSpares P zero wide low high
    let whole ← new P (up stop al)

    -- or in the spare values of the largest variant
    let of ← new P first1
    when' P (eq of held) (set P of first2)
    let to ← new P last1
    when' P (eq to held) (set P to last2)
    let others ← new P (add (sub to of) one)
    let within ← new P (up size align)
    let free ← count P spare
    when' P (le others free) do
      set P inside one
      variants P n fun v h => do
        let moved ← new P zero
        either P (eq v held) (pure ()) do
          when' P (lt spare.start (at_ h 1)) do
            set P moved (up (add spare.start spare.bytes) (at_ h 2))
            when' P (lt within (add moved (at_ h 1))) (set P inside zero)
        store P (add h (.num 3)) moved
      let (taken, left) ← take P spare others
      let more ← more P left own
      when' P (lt whole within) (set P inside zero)
      when' P (eq whole within) (when' P (eq more zero) (set P inside zero))
      when' P (eq inside one) do
        set P here spare.start
        set P bytes spare.bytes
        set P first taken
        set P src of
        set P number others
        set P only held
        set P size within
        copy P spare left
    when' P (eq inside zero) do
      set P bytes wide
      set P number n
      set P only n
      set P size whole
      set P align al
      copy P spare own

  variants P n fun v h => do
    when' P (eq inside zero) (store P (add h (.num 3)) start)
    let stop ← new P (at_ h 3)
    place P h stop fun f here => store P f here
    let x ← new P (sub (add first v) src)
    let sign ← new P (sub zero (.op .shr x (.num 63)))
    for (half, i) in (if P.bigEndian then [sign, x] else [x, sign]).zipIdx do
      store P (add h (.num (numberWord + i))) half
    let stored ← new P bytes
    when' P (eq v only) (set P stored zero)
    store P (add h (.num numberBytesWord)) stored
  let ones ← mask P bytes
  for (x, i) in [size, align, spare.start, spare.bytes, spare.first, spare.last, never,
      here, bytes, ones, first, src, number, only].zipIdx do
    store P (.num i) x

end EnumLayout

/-- The function that computes the layouts of enums. -/
def lowerEnumLayout (word : Nat) (inst : Instance) : Except EraseError Lowered := do
  let go : FxM (Nat × Nat × EnumLayout.State) := do
    let n ← newLocal "variants" (.int 64 false)
    let table ← newLocal "table" bytePtr
    let integers := [2, 4, 8, 16].filter fun n => P.scalarAlign.int (8 * n) == n
    let (_, code) ← (EnumLayout.layout P n integers).run { table }
    pure (n, table, code)
  let ((n, table, code), fx) ← go.run { types := [], word }
  let body := code.out.toList ++ [.ret .unit]
  pure (finish fx inst.key false [(n, .value), (table, .value)] (.tuple []) (some (.block body)))

/-- Lower one instance: the work item. `policy` says whether a generic
function at its type arguments is an adapter to its shared body. -/
def lower (inst : Instance) (policy : Specialization) (forced : List String) (word : Nat) :
    Except EraseError Lowered :=
  let P := { P with lentAsTuple := true }
  let shares := sharesBody P policy forced
  match inst.kind with
  | .shared => lowerShared P shares word inst
  | .thunk I m => lowerThunk P shares word inst I m
  | .entry I m => lowerEntry P shares word inst I m
  | .glue => lowerGlue P shares word inst
  | .recordDrop => lowerRecordDrop P word inst
  | .enumLayout => lowerEnumLayout P word inst
  | .sharedGlue => lowerSharedGlue P word inst
  | .cResult => lowerCResult P word inst
  | .foreignCall => lowerForeignCall P word inst
  | .inst =>
    if shares inst.name inst.types inst.evidence then lowerAdapter P shares word inst
    else lowerSpecialized P shares word inst

end

/-! ## Linking -/

/-- The drop entry of the record of the concrete type `t`, of runtime type
`rt`: its drop glue, or the entry that does nothing when `t` has no
cleanup. -/
def recordDropInst (P : Kernel.Program) (t : Kernel.Ty) (rt : RTy) : Except String Instance := do
  if rt.isRuntime && !isPlain P t then
    pure { name := recordDropName, types := [t], key := ← closedName P recordDropName [t], kind := .recordDrop }
  else pure { name := recordDropNone, types := [], key := recordDropNone, kind := .recordDrop }


/-- Every runtime function with no type parameters, and every instance
they ask for, lowered and linked, each generic instance specialized or an
adapter to its function's shared body as `policy` says. -/
def link (P : Kernel.Program) (policy : Specialization := .alwaysSpecialize) :
    Except EraseError IProgram := do
  let word := P.usize
  let mut queue : Array Instance := #[]
  for (name, sig) in P.fns do
    if sig.erased || sig.intrinsic.isSome || !sig.typeParams.isEmpty then continue
    if queue.any (·.key == name) then throw (EraseError.of (unsupported "two functions of one name"))
    queue := queue.push { name, types := [], key := name }
    if (P.bodyOf name).isSome && (← convertsResult P sig) then
      queue := queue.push { name, types := [], key := name ++ cResultSuffix, kind := .cResult }
  let forced := forcedSpecialize P
  let mut next := 0
  let mut lowered : Array Lowered := #[]
  let shares := sharesBody P policy forced
  -- The member tables and records: their static's name, trait and type, the
  -- name of the entry of each runtime member, and the blocks of type
  -- arguments that a member table leads to: what each word leads to.
  let mut tables : Array
    (String × Table × Kernel.Ty × List Kernel.Ev × List String × List (Given × List String)) := #[]
  -- Each instance is lowered once; `queue` grows as instances ask for more.
  for _ in [0:100000] do
    if h : next < queue.size then
      let inst := queue[next]
      let l ← match lower P inst policy forced word with
        | .ok l => pure l
        | .error e => throw { e with message := s!"{inst.name}: {e.message}" }
      for c in l.callees do
        if !(queue.any (·.key == c.key)) then queue := queue.push c
      -- A table can lead to others, through a block of type arguments.
      let mut asked := l.tables.toArray
      let mut at' := 0
      while h : at' < asked.size do
        let (k, t, evs) := asked[at']
        at' := at' + 1
        let rt ← rty P t
        let name ← k.staticName P t evs
        if tables.any (·.1 == name) then continue
        let b ← match k with
          | .members b => pure b
          | .enum =>
            tables := tables.push (name, k, t, evs, [], [])
            continue
          | .record =>
            let inst ← recordDropInst P t rt
            if !(queue.any (·.key == inst.key)) then queue := queue.push inst
            tables := tables.push (name, k, t, evs, [inst.key], [])
            continue
        let I := b.trait
        let mut entries := []
        let mut need := []
        for ((m, _), k) in (← runtimeMembers P I).zipIdx do
          let inst : Instance ← match evs.head?.bind (commonEntry P shares I m (t :: b.args)) with
            | some (g, needs) =>
              if let some n := needs then if !need.contains n then need := need ++ [n]
              pure { name := g, types := [], key := s!"{I}.{m}<{g}><entry>", kind := .entry I m }
            | none =>
              let name := s!"{Print.bound b}.{m}"
              pure { name, types := t :: b.args, key := s!"{name}<{← shownAt P t evs}><thunk>", kind := .thunk I k, evidence := evs }
          if !(queue.any (·.key == inst.key)) then queue := queue.push inst
          entries := entries ++ [inst.key]
        -- The drop entry of each associated type's record.
        for a in (← traitDecl P I).assocs do
          let aty := normTy P (.assoc I a (t :: b.args) [] evs)
          let inst ← recordDropInst P aty (← rty P aty)
          if !(queue.any (·.key == inst.key)) then queue := queue.push inst
          entries := entries ++ [inst.key]
        let mut blocks := []
        for g in need do
          let words ← blockOf P b t evs g
          asked := asked ++ words.toArray
          blocks := blocks ++ [(g, ← words.mapM fun (k, t, es) => k.staticName P t es)]
        tables := tables.push (name, k, t, evs, entries, blocks)
      lowered := lowered.push l
      next := next + 1
    else break
  let mut functions := []
  let mut reg : Reg := { word }
  for l in lowered do
    let conv : RM IFunction := do
      let result ← needed (← itype P l.result)
      let locals ← l.locals.mapM fun (n, t) => do pure (n, ← needed (← itype P t))
      for t in l.used do let _ ← itype P t
      pure { name := l.name, cAbi := l.cAbi, through := l.through, params := l.params, limits := l.limits, result, locals, body := l.body }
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
    let stored ← staticStored P d
    let runtime := (← rty P stored).isRuntime || d.init matches .const (.str _)
    -- a `static mut` starts out free
    let init ← if d.mutable then do
        let full (x : IInit) : IInit := .variant 1 [x]
        let free := full (.value (.bool false))
        if runtime then pure (.parts [full (← datumInit P stored d.init), free]) else pure (.parts [free])
      else datumInit P stored d.init
    statics := statics ++ [(d.name, ty, init)]
  for (name, k, t, evs, entries, blocks) in tables do
    let conv : RM (IType × IInit × List (String × List String)) := do
      if k == .enum then
        let rt ← liftM (rty P t)
        let runtime (u : Kernel.Ty) : RM Bool := do pure (rt.isRuntime && (← liftM (rty P u)).isRuntime)
        let word ← match ← itype P rt with
          | some it => pure (IOperand.enumOf it)
          | none => pure fun _ => u64C 0
        -- where the next words of the type itself are, which has no fields
        -- without a runtime form
        let mut next := resultWords
        let mut words := (List.range resultWords).map word
        for (_, ts) in ← liftM (enumVariants P t) do
          words := words ++ (List.range headerWords).map (word <| next + ·)
          next := next + headerWords
          for u in ts do
            if ← runtime u then
              words := words ++ (List.range partWords).map (word <| next + ·)
              next := next + partWords
            else words := words ++ List.replicate partWords (u64C 0)
        unless rt.isRuntime do words := words.set 1 (u64C 1)
        return (.array (.int 64 false) words.length, .parts (words.map .value), [])
      let .members b := k | do
        -- `RTy.record 0`
        let ty ← needed (← itype P (.record 0))
        let integer := u64C (integerOf t)
        let (size, align, spare) := match ← itype P (← liftM (rty P t)) with
          | some it => (IOperand.sizeOf it, IOperand.alignOf it, (List.range 5).map (IOperand.spareOf it))
          | none => (usizeC word 0, usizeC word 1, noSpares)
        pure (ty, .parts (([size, align, .function entries[0]!] ++ spare ++ [integer]).map .value), [])
      let I := b.trait
      let ty ← needed (← itype P (.table I))
      let assocs := (← liftM (traitDecl P I)).assocs
      let members := entries.length - assocs.length
      let mut init := (entries.take members).map IOperand.function
      for (a, drop) in assocs.zip (entries.drop members) do
        let aty := normTy P (.assoc I a (t :: b.args) [] evs)
        let integer := [u64C (integerOf aty)]
        match ← itype P (← liftM (rty P aty)) with
        | some it => init := init ++ [.sizeOf it, .alignOf it, .function drop] ++ (List.range 5).map (IOperand.spareOf it) ++ integer
        | none => init := init ++ [usizeC word 0, usizeC word 1, .function drop] ++ noSpares ++ integer
      -- What no entry needs leads back to the table itself.
      let of ← liftM (shownAt P t evs)
      for g in [Given.implementation, .receiver] do
        init := init ++ [.address (if (blocks.lookup g).isSome then g.staticName b of else name)]
      pure (ty, .parts (init.map .value), blocks.map fun (g, words) => (g.staticName b of, words))
    let ((ty, init, blocks), r) ← conv.run reg
    reg := r
    statics := statics ++ [(name, ty, init)]
    for (name, words) in blocks do
      statics := statics ++ [(name, .array (.ptr (.int 8 false)) words.length,
        .parts (words.map fun w => .value (.address w)))]
  let byName {α : Type} (xs : List (String × α)) := xs.toArray.qsort (·.1 < ·.1) |>.toList
  pure { word, scalarAlign := P.scalarAlign, bigEndian := P.bigEndian, statics, structs := byName reg.structs, enums := byName reg.enums
         untagged := reg.untagged.toArray.qsort (· < ·) |>.toList, aligned := byName reg.aligned
         tags := byName reg.tags, tagValues := byName reg.tagValues, never := byName reg.never
         shared := reg.shared.toArray.qsort (· < ·) |>.toList, numbers := byName reg.numbers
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
  | .foreignFn => "foreignFn"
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
  | .foreignFn n => tagged "foreignFn" (toJson n)
  | .u32 n => tagged "u32" (toJson n)
  | .integer b s v => tagged "integer" (arr [toJson b, toJson s, toJson (toString v)])
  | .bool b => tagged "bool" (toJson b)
  | .char c => tagged "char" (toJson c)
  | .unit => "unit"
  | .sizeOf t => tagged "sizeOf" t.json
  | .alignOf t => tagged "alignOf" t.json
  | .offsetOf t i => tagged "offsetOf" (arr [t.json, toJson i])
  | .address x => tagged "address" (toJson x)
  | .enumOf t i => tagged "enumOf" (arr [t.json, toJson i])
  | .spareOf t i => tagged "spareOf" (arr [t.json, toJson (["at", "bytes", "first", "last", "never"][i]?)])

/-- The scalars of an initializer and the variants it picks, each in order:
its type says which part each one is. -/
partial def IInit.flat : IInit → List IOperand × List Nat
  | .value o => ([o], [])
  | .parts xs => all xs
  | .variant v xs => let (os, vs) := all xs; (os, v :: vs)
where
  all (xs : List IInit) : List IOperand × List Nat :=
    (xs.flatMap (IInit.flat · |>.1), xs.flatMap (IInit.flat · |>.2))

def IArg.json : IArg → Json
  | .value o => tagged "value" o.json
  | .moved p => tagged "moved" p.json
  | .shared p => tagged "shared" p.json
  | .mutable p => tagged "mutable" p.json

def IMemory.json : IMemory → Json
  | .place p written home => tagged "place" (arr [p.json, toJson written, toJson home])
  | .address text t => tagged "address" (arr [toJson text, t.json])

def IValue.json : IValue → Json
  | .use o => tagged "use" o.json
  | .call f as => tagged "call" (arr [toJson f, arr (as.map IArg.json)])
  | .callPtr o as => tagged "callPtr" (arr [o.json, arr (as.map IArg.json)])
  | .struct n os => tagged "struct" (arr [toJson n, arr (os.map IOperand.json)])
  | .enum n v os => tagged "enum" (arr [toJson n, toJson v, arr (os.map IOperand.json)])
  | .address p => tagged "address" p.json
  | .sliceData p => tagged "sliceData" p.json
  | .array os => tagged "array" (arr (os.map IOperand.json))
  | .arrayRepeat o => tagged "arrayRepeat" o.json
  | .range p lo hi => tagged "range" (arr [p.json, lo.json, hi.json])
  | .len p b => tagged "len" (arr [p.json, toJson b])
  | .prim op m a b => tagged "prim" (arr [toJson op.name, toJson m.name, a.json, b.json])
  | .charConversion o => tagged "charConversion" o.json
  | .floatBits o => tagged "floatBits" o.json
  | .not o => tagged "not" o.json
  | .count op o =>
    let op := match op with | .ones => "ones" | .leadingZeros => "leadingZeros" | .trailingZeros => "trailingZeros"
    tagged "count" (arr [toJson op, o.json])
  | .neg m o => tagged "neg" (arr [toJson m.name, o.json])
  | .convert m o t => tagged "convert" (arr [toJson m.name, o.json, t.json])
  | .offset a b => tagged "offset" (arr [a.json, b.json])
  | .slot a b => tagged "slot" (arr [a.json, b.json])
  | .slotMark => "slotMark"
  | .emptyPtr => "emptyPtr"
  | .tryAlloc n a => tagged "tryAlloc" (arr [n.json, a.json])
  | .isNull p => tagged "isNull" p.json
  | .nullPtr => "nullPtr"
  | .pointerTag p n => tagged "pointerTag" (arr [p.json, n.json])
  | .pointerClear p m => tagged "pointerClear" (arr [p.json, m.json])
  | .pointerAddress o => tagged "pointerAddress" o.json
  | .pointerCast o t => tagged "pointerCast" (arr [o.json, t.json])
  | .addressPointer o => tagged "addressPointer" o.json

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
  | .unreachable => "unreachable"
  | .abort => "abort"
  | .startE l => tagged "start" (toJson l)
  | .endE l => tagged "end" (toJson l)
  | .copyBytes a b n => tagged "copyBytes" (arr [a.json, b.json, n.json])
  | .moveBytes a b n => tagged "moveBytes" (arr [a.json, b.json, n.json])
  | .setBytes a b n => tagged "setBytes" (arr [a.json, b.json, n.json])
  | .free o => tagged "free" o.json
  | .slotRelease o => tagged "slotRelease" o.json
  | .asm arch lines registers memory => tagged "asm" (arr [toJson arch, toJson lines,
      arr (registers.map fun r => arr [toJson r.name, (r.input.map IPlace.json).getD .null,
        (r.output.map IPlace.json).getD .null, toJson r.changed]),
      arr (memory.map IMemory.json)])
  | .atomic op order old at_ v => tagged "atomic" (arr [toJson op, toJson order,
      match old with | some p => p.json | none => Json.null, at_.json,
      match v with | some o => o.json | none => Json.null])
  | .compareExchange order failed done old at_ e n => tagged "compareExchange" (arr [toJson order,
      toJson failed, done.json, old.json, at_.json, e.json, n.json])
  | .fence order => tagged "fence" (toJson order)

def IProgram.json (p : IProgram) : Json :=
  Json.mkObj [
    ("statics", arr (p.statics.map fun (n, t, init) =>
      let (os, vs) := init.flat
      arr [toJson n, t.json, arr (os.map IOperand.json), toJson vs])),
    ("structs", arr (p.structs.map fun (n, fs) =>
      arr [toJson n, arr (fs.map fun (f, t) => arr [toJson f, t.json])])),
    ("enums", arr (p.enums.map fun (n, vs) =>
      arr [toJson n, arr (vs.map fun (v, ts) => arr [toJson v, arr (ts.map IType.json)])])),
    ("untagged", arr (p.untagged.map toJson)),
    ("tagValues", toJson p.tagValues),
    ("tags", arr (p.tags.map fun (n, t) => arr [toJson n, t.json])),
    ("never", toJson p.never),
    ("aligned", arr (p.aligned.map fun (n, a) => arr [toJson n, toJson a])),
    ("shared", arr (p.shared.map toJson)),
    ("numbers", arr (p.numbers.map fun (n, fs) => arr [toJson n, arr (fs.map fun (i, range) =>
      arr (toJson i :: match range with
        | some (first, last) => [toJson (toString first), toJson (toString last)]
        | none => []))])),
    ("functions", arr (p.functions.map fun f => Json.mkObj [
      ("name", toJson f.name), ("cAbi", toJson f.cAbi), ("through", toJson f.through),
      ("params", arr (f.params.map fun (l, m) => arr ([toJson l, toJson m.name] ++
        match f.limits.lookup l with
        | some (least, most) => [toJson (toString least), toJson (toString most)]
        | none => []))),
      ("result", f.result.json),
      ("locals", arr (f.locals.map fun (n, t) => arr [toJson n, t.json])),
      ("body", match f.body with | some b => b.json | none => Json.null)]))]

end Proverb.CoreSpec.Erase

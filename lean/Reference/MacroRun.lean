import Proverb.CoreSpec.TreeRun

/-!
Run a checked, specialized macro closure in the same machine as ordinary
erased Proverb. The source checker supplies the correspondence between
constructor declarations and typed templates. The reference retains the
logical tree of the result. The compiler can share nodes of this tree.
-/
namespace Reference.MacroRun
open Proverb.CoreSpec Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun

structure Quote where
  function : Nat
  template : Nat
  holes : Nat

/-- An expression is opaque. Constants are inspected by ordinary code. -/
inductive Input where
  | code
  | options (fields : List (Option Val))
  | flag (value : Bool)
  | text (value : String)
  | u32 (value : Nat)
  /-- The fields of a declaration start after the fixed arguments. -/
  | fields (len : Nat)
  /-- A final variadic argument starts at its own parameter index. -/
  | rest (len : Nat)

/-- After checking each supplied value at its field type, pass the record
in declaration order. A missing optional field remains distinct from false. -/
def bindOptions {α : Type} (schema : List (String × Bool))
    (supplied : List (String × α)) : Except String (List (Option α)) := do
  let mut seen : List String := []
  for (name, _) in supplied do
    if !(schema.any (·.1 == name)) then throw s!"unknown option {name}"
    if seen.contains name then throw s!"duplicate option {name}"
    seen := name :: seen
  schema.mapM fun (name, isOptional) => do
    let value := supplied.lookup name
    if !isOptional && value.isNone then throw s!"missing option {name}"
    return value

/-- A macro argument or field attribute must use only written declarations
and cannot observe target layout. Roots include both operands of a short
circuit. The IDs are resolved declarations, independent of their spelling.
Each declaration is inspected at most once, including cycles. -/
def observesAny (deps : Array (List Nat)) (roots queries : List Nat) : Bool := Id.run do
  let mut seen : List Nat := []
  let mut pending := roots
  for _ in [:deps.size + 1] do
    if pending.any (queries.contains ·) then return true
    let wave := (pending.filter fun id => !seen.contains id).eraseDups
    if wave.isEmpty then break
    seen := wave ++ seen
    pending := wave.flatMap (fun id => (deps[id]?).getD [])
  return false

def admitsInput (deps : Array (List Nat)) (roots layout generated : List Nat) : Bool :=
  !observesAny deps roots (layout ++ generated)

inductive NameOp where
  | literal (text : String)
  | variableOf
  | byteLen

inductive ArrayOp where
  | len | isEmpty | rev | tail | blank | append | index
  | get (someTag noneTag : Nat)

private def opaqueCode : IType → Bool
  | .unit | .struct _ => true
  | _ => false

/-- Options occupy their declared position before hidden type arguments.
No code handles enter here. Resolve a checked unit constructor by name in the destination layout.
An enum value is distinct from the absence of an optional field. -/
private def optionAtom (p : IProgram) (ty : IType) (v : Val) : Option Val := do
  match ty, v with
  -- Static text crosses the guest boundary by value. It cannot carry a pointer.
  | .struct "Name", .label _ => return v
  | .enum name, .label ctor =>
    guard (!p.untagged.contains name)
    let some variants := p.enums.lookup name | none
    guard (variants.all fun entry => entry.2.isEmpty)
    let some i := variants.findIdx? (fun entry => entry.1 == ctor) | none
    return .enum i #[]
  | .bool, .bool _ => some v
  | .u32, .int n => if 0 ≤ n && n < 2^32 then some v else none
  | _, _ => none

/-- Nested records are arranged in declaration order before entry. Each
record on a path is a different declaration in a finite layout. -/
private def optionValue (p : IProgram) : Nat → IType → Val → Option Val
  | 0, _, _ => none
  | fuel+1, ty, v => do
    match ty, v with
    | .struct name, .struct values =>
      let some fields := p.structs.lookup name | none
      guard (values.size == fields.length)
      let parts ← (fields.zip values.toList).mapM fun ((_,t),x) => optionValue p fuel t x
      return .struct parts.toArray
    | .enum name, .enum tag parts =>
      guard (!p.untagged.contains name)
      let some variants := p.enums.lookup name | none
      let (_, types) ← variants[tag]?
      guard (parts.size == types.length)
      let xs ← (types.zip parts.toList).mapM fun (t,x) => optionValue p fuel t x
      return .enum tag xs.toArray
    | .array elem n, .array values =>
      guard (values.size == n)
      return .array (← values.mapM (optionValue p fuel elem))
    | _, _ => optionAtom p ty v

private def recordFuel (p : IProgram) := (p.structs.length + 1) * 3

private def inputCost : Nat → Val → Nat
  | 0, _ => 0
  | fuel+1, v => match v with
    | .array xs | .struct xs | .enum _ xs =>
      xs.foldl (fun n x => n + 1 + inputCost fuel x) 0
    | .label text => text.utf8ByteSize
    | _ => 0

/-- A repeated initializer must fit before it can be materialized. -/
def repeatInput (n fuel : Nat) (v : Val) : Option Val :=
  if n ≤ fuel then some (.array (Array.replicate n v)) else none

private def textLayout : IProgram := {statics := [], structs := [("Name", [])], enums := [], functions := []}
#guard match optionValue textLayout 3 (.array (.struct "Name") 1) (.array #[.label "π"]) with
  | some (.array #[.label "π"]) => true
  | _ => false
#guard (optionValue textLayout 3 .u32 (.label "π")).isNone
#guard inputCost 3 (.array #[.label "π"]) == 3

private def optionField (p : IProgram) (ty : IType) (v : Option Val) : Option Val := do
  let .enum name := ty | optionValue p (recordFuel p) ty (← v)
  guard (!p.untagged.contains name)
  let some variants := p.enums.lookup name | none
  if variants.all (fun entry => entry.2.isEmpty) then
    return ← optionAtom p ty (← v)
  let (yes, no, payload) ← match variants with
    | [(_, [t]), (_, [])] => some (0, 1, t)
    | [(_, []), (_, [t])] => some (1, 0, t)
    | _ => none
  match v with
  | none => return .enum no #[]
  | some x => return .enum yes #[← optionValue p (recordFuel p) payload x]

private def inputValue (p : IProgram) (arity i : Nat) (ty : IType) : Input → Option Val
  | .options values => do
    let .struct name := ty | none
    let some fields := p.structs.lookup name | none
    guard (fields.length == values.length)
    let xs ← (fields.zip values).mapM fun ((_,t),v) => optionField p t v
    return .struct xs.toArray
  | .fields n => if opaqueCode ty then some (.pack arity n false) else none
  | .rest n => if opaqueCode ty && i + 1 == arity then some (.pack i n false) else none
  | .code => if opaqueCode ty then some (.made i #[]) else none
  | .flag b => if ty == .bool then some (.bool b) else none
  | .text s => if opaqueCode ty then some (.label s) else none
  | .u32 n => if ty == .u32 && n < 2^32 then some (.int n) else none

#guard match inputValue {statics := [], structs := [], enums := [], functions := []} 1 0 .unit (.text "wide") with | some (.label "wide") => true | _ => false
#guard (inputValue {statics := [], structs := [], enums := [], functions := []} 1 0 .bool (.text "wide")).isNone

private def fits (ty : IType) : Val → Bool
  | .made .. | .binder .. => opaqueCode ty && ty != .struct "Name"
  | .label _ => ty == .struct "Name"
  | .bool _ => ty == .bool
  | .int n => ty == .u32 && 0 ≤ n && n < 2^32
  | _ => false

-- The guest passes immutable text between helpers by value. It cannot
-- substitute a code handle for a text argument.
#guard fits (.struct "Name") (.label "id")
#guard !(fits (.struct "Name") (.made 0 #[]))

private def params (f : IFunction) : Except String (List IType) :=
  f.params.mapM fun (i, mode) => do
    unless mode == .value do throw "expected value parameters"
    let some (_, t) := f.locals[i]? | throw "missing parameter"
    return t

private def natural : IType → Bool
  | .u32 | .int 32 false | .int 64 false => true
  | _ => false

private def validArray (p : IProgram) (ts : List IType) (result : IType) (op : ArrayOp) : Bool :=
  match op, ts, result with
  | .len, [a], r => opaqueCode a && natural r
  | .isEmpty, [a], .bool => opaqueCode a
  | .append, [a,x], r => opaqueCode a && opaqueCode x && r == a
  | .blank, [a], r | .rev, [a], r | .tail, [a], r => opaqueCode a && r == a
  | .index, [a, i], r => opaqueCode a && natural i && opaqueCode r
  | .get yes no, [a, i], .enum name => Id.run do
    let some variants := p.enums.lookup name | return false
    let some (_, [element]) := variants[yes]? | return false
    let some (_, []) := variants[no]? | return false
    return opaqueCode a && natural i && opaqueCode element && yes != no &&
      !p.untagged.contains name && variants.length == 2
  | _, _, _ => false

private def arrayOperation (op : ArrayOp) (vs : List Val) : Except String Val := do
  -- The library starts a fresh output with blank. Only that output
  -- receives appends. A cursor is never a claim of allocated storage.
  match op, vs with
  | .blank, [.pack ..] | .blank, [.array _] => return .array #[]
  | .append, [.array xs, x@(.made ..)] => return .array (xs.push x)
  | .len, [.array xs] => return .int xs.size
  | .isEmpty, [.array xs] => return .bool xs.isEmpty
  | .rev, [.array xs] => return .array xs.reverse
  | .tail, [.array xs] => return .array (xs.extract 1 xs.size)
  | .get yes no, [.array xs, .int i] =>
    if i < 0 then return .enum no #[]
    let some x := xs[i.toNat]? | return .enum no #[]
    return .enum yes #[x]
  | _, _ => pure ()
  let .pack first n rev :: rest := vs | throw "expected a pack of expression inputs"
  match op, rest with
  | .len, [] => return .int n
  | .isEmpty, [] => return .bool (n == 0)
  | .rev, [] => return .pack first n (!rev)
  | .tail, [] => return .pack (if n == 0 || rev then first else first + 1) (n - 1) rev
  | .get yes no, [.int i] =>
    if i < 0 || i.toNat ≥ n then return .enum no #[]
    let offset := if rev then n - 1 - i.toNat else i.toNat
    return .enum yes #[.made (first + offset) #[]]
  | _, _ => throw "invalid compile-time array operation"

/-- Indexing preserves the handle selected by get. Missing input stops
only this use, before a handle can be passed to placement. -/
private def applyArray (op : ArrayOp) (vs : List Val) : Except String Val := do
  match op with
  | .index =>
    let .enum 0 #[x] ← arrayOperation (.get 0 1) vs
      | throw "compile-time array index out of bounds"
    return x
  | _ => arrayOperation op vs

example : applyArray .index [.pack 5 3 true, .int 1] = .ok (.made 6 #[]) := by rfl
example : applyArray .index [.pack 5 3 false, .int 3] =
    .error "compile-time array index out of bounds" := by rfl

private abbrev Handler := Nat → List Val → Except String Val
private abbrev Table := List (String × Handler)

private def applyName : NameOp → Handler
  | .literal s => fun
    | _, [] => pure (.label s)
    | _, _ => throw "invalid name literal"
  | .byteLen => fun
    | _, [.label s] => pure (.int s.utf8ByteSize)
    | _, _ => throw "expected text"
  | .variableOf => fun
    | id, [.label s] => pure (.binder id s)
    | _, _ => throw "expected a name"

#guard match applyName .byteLen 0 [.label "π_"] with
  | .ok (.int 3) => true
  | _ => false

/-- IR calls use names. Resolve each authorized position back to the
same declaration as TreeRun.lookupFn, even in a malformed name table. -/
private def declaration (p : IProgram) (table : Table) (i : Nat) : Except String IFunction := do
  let some f := p.functions[i]? | throw "missing supplied declaration"
  if f.body.isSome || f.cAbi || p.functions.findIdx (·.name == f.name) != i ||
      (table.lookup f.name).isSome then throw "invalid supplied declaration"
  return f

private def register (p : IProgram) (inputs : Nat) (qs : List Quote)
    (arrays : List (Nat × ArrayOp)) (names : List (Nat × NameOp)) : Except String Table := do
  let mut table : Table := []
  for q in qs do
    let f ← declaration p table q.function
    let ts ← params f
    unless ts.length == q.holes do throw "invalid quote constructor"
    let build := fun (vs : List Val) =>
      if ts.length != vs.length || !(ts.zip vs).all (fun (t,v) => fits t v) then
        Except.error "invalid splice"
      else
        -- Reserve the first indices for the caller's expression arguments.
        Except.ok (Val.made (inputs + q.template) vs.toArray)
    table := (f.name, fun _ => build) :: table
  for (i, op) in arrays do
    let f ← declaration p table i
    unless validArray p (← params f) f.result op do throw "invalid compile-time array operation"
    table := (f.name, fun _ => applyArray op) :: table
  for (i, op) in names do
    let f ← declaration p table i
    let ts ← params f
    let valid : Bool := match op with
      | .literal _ => ts.isEmpty && opaqueCode f.result
      | .variableOf => ts.length == 1 && ts.all opaqueCode && opaqueCode f.result
      | .byteLen => ts == [.struct "Name"] && natural f.result
    unless valid do
      throw "invalid name operation"
    table := (f.name, applyName op) :: table
  return table

/- Admission follows calls and function values in every branch. The
input is checked IR. Decline operations outside this interpreter's
domain before executing even one instruction. -/
private abbrev Refs := Except String (List String)

private partial def initialRefs (p : IProgram) (seen : List String) : IInit → Refs
  | .value (.function g) => pure [g]
  | .value (.foreignFn _) => throw "foreign function"
  | .value (.address name) => do
    if seen.contains name then return []
    let some (_, init) := p.statics.lookup name | throw "no such static"
    initialRefs p (name :: seen) init
  | .value _ => pure []
  | .parts xs | .variant _ xs => do return (← xs.mapM (initialRefs p seen)).flatten

private def placeRefs (p : IProgram) (q : IPlace) : Refs := do
  let .static name := q.root | return []
  initialRefs p [] (.value (.address name))

private def refs (p : IProgram) : IOperand → Refs
  | .function g => pure [g]
  | .foreignFn _ => throw "foreign function"
  | .address name => initialRefs p [] (.value (.address name))
  | .read q => placeRefs p q
  | .u32 _ | .integer .. | .bool _ | .char _ | .unit | .sizeOf _ | .alignOf _ | .offsetOf .. | .spareOf .. | .enumOf .. => pure []

private def args (p : IProgram) (xs : List IArg) : Refs := do
  let rows ← xs.mapM fun
    | .value o => refs p o
    | .moved q | .shared q | .mutable q => placeRefs p q
  return rows.flatten

private def valueRefs (p : IProgram) (f : IFunction) : IValue → Refs
  | .use o | .not o | .count _ o | .neg _ o | .floatBits o | .charConversion o
  | .convert _ o _ | .arrayRepeat o => refs p o
  | .prim _ _ a b => do return (← refs p a) ++ (← refs p b)
  | .call g xs => do return g :: (← args p xs)
  | .callPtr o xs => do return (← refs p o) ++ (← args p xs)
  | .struct _ os | .enum _ _ os | .array os => do return (← os.mapM (refs p)).flatten
  | .address q | .range q .. | .len q _ => placeRefs p q
  | .pointerCast (.read ⟨.local i, []⟩) t@(.ptr _) => do
    if (f.locals[i]?.map (·.2)) != some t then throw "pointerCast"
    return []
  | .pointerCast .. | .offset .. | .slot .. | .slotMark | .emptyPtr | .tryAlloc ..
  | .sliceData .. | .pointerAddress .. | .pointerTag .. | .pointerClear ..
  | .isNull _ | .nullPtr => throw "unsupported compile-time operation"

private partial def bodyRefs (p : IProgram) (f : IFunction) : IStmt → Refs
  | .block ss => do return (← ss.mapM (bodyRefs p f)).flatten
  | .assign q v => do return (← placeRefs p q) ++ (← valueRefs p f v)
  | .ite o a b => do return (← refs p o) ++ (← bodyRefs p f a) ++ (← bodyRefs p f b)
  | .case o arms => do
    return (← refs p o) ++ (← arms.mapM fun a => bodyRefs p f a.2.2).flatten
  | .casePlace q arms => do
    return (← placeRefs p q) ++ (← arms.mapM fun a => bodyRefs p f a.2).flatten
  | .loop _ body => bodyRefs p f body
  | .ret o => refs p o
  | .brk _ | .cont _ | .unreachable | .abort | .startE _ | .endE _ => pure []
  | .atomic .. | .compareExchange .. | .fence .. => throw "unsupported compile-time operation atomic"
  | .copyBytes .. | .moveBytes .. | .setBytes .. | .slotRelease _ | .free _ =>
    throw "unsupported compile-time operation"

private partial def admit (p : IProgram) (table : Table) (seen : List String) :
    List String → Except String Unit
  | [] => pure ()
  | g :: rest => do
    if seen.contains g then return ← admit p table seen rest
    let some f := p.functions.find? (·.name == g) | throw s!"no function {g}"
    if f.cAbi then throw s!"foreign function {g}"
    let next ← match f.body with
      | some body => bodyRefs p f body
      | none => do
        if (table.lookup g).isNone then throw s!"no supplied implementation of {g}"
        pure []
    admit p table (g :: seen) (next ++ rest)

/-- The source linker identifies effectful constructors by declaration
position. Only successful runs publish their results, in execution order. -/
def expandObserved (watch : List Nat) (p : IProgram) (entry : String) (qs : List Quote) (inputs : List Input)
    (budget : Budget := {}) (arrays : List (Nat × ArrayOp) := [])
    (names : List (Nat × NameOp) := []) :
    Except String ((Outcome × Used) × Array Val) := do
  let some f := p.functions.find? (·.name == entry) | throw "missing expression macro"
  if f.body.isNone || f.params.length != inputs.length then throw "invalid macro entry"
  let materializationCost := inputs.foldl (fun total input => match input with
    | .options fields => fields.foldl (fun n field => match field with
      | some v => n + inputCost (recordFuel p) v
      | _ => n) total
    | _ => total) 0
  if materializationCost > budget.steps then return ((.over .steps, {}), #[])
  let types ← params f
  let vs ← (types.zip inputs).zipIdx.mapM fun ((ty,input),i) => do
    let some v := inputValue p inputs.length i ty input | throw "invalid macro argument"
    pure v
  let ranges := vs.filterMap fun
    | .pack start n _ => some (start + n)
    | _ => none
  let count := ranges.headD inputs.length
  if ranges.length > 1 || count ≥ 2^32 then throw "invalid input range"
  let table ← register p count qs arrays names
  admit p table [] [entry]
  let watched ← watch.mapM fun i => do
    unless qs.any (·.function == i) do throw "observation requires a registered constructor"
    let some ctor := p.functions[i]? | throw "missing observed constructor"
    pure ctor.name
  let (result, seen) := runObserved watched.contains p entry vs { budget with steps := budget.steps - materializationCost }
    (fun id g args => (table.lookup g).map (· id args))
  let result := (result.1, { result.2 with steps := result.2.steps + materializationCost })
  match result with
  | (.returned (.made ..), _) | (.returned (.binder ..), _) => return (result, seen)
  | (.returned _, _) => throw "expected a code result"
  | _ => return (result, #[])

def expand (p : IProgram) (entry : String) (qs : List Quote) (inputs : List Input)
    (budget : Budget := {}) (arrays : List (Nat × ArrayOp) := [])
    (names : List (Nat × NameOp) := []) :
    Except String (Outcome × Used) := do
  return (← expandObserved [] p entry qs inputs budget arrays names).1

/-- A declaration view represents one input, even for an empty struct.
Only its original range identifies the subject at the use. -/
def subjectOrigin (parameter first count : Nat) : Val → Option Nat
  | .pack base len false => if first == base && count == len then some parameter else none
  | _ => none

/-- Field handles are immutable declaration ordinals, including after a
permutation of the collection. Attribute keys are resolved declarations. -/
def fieldOrigin (first count handle : Nat) : Option Nat :=
  if first ≤ handle && handle < first + count then some (handle - first) else none

/-- Resolve a field's attributes to types before exposing them to a
reader. The spelling of a constant and its payload are not part of
the key. No reader is needed to reject a repeated type. -/
def attributeRow {α : Type} (entries : List (Nat × α)) : Option (List (Nat × α)) :=
  if (entries.map Prod.fst).Nodup then some entries else none

theorem unique_attribute_types {α : Type} {entries row : List (Nat × α)}
    (ok : attributeRow entries = some row) : (row.map Prod.fst).Nodup := by
  unfold attributeRow at ok
  split at ok
  · cases ok
    assumption
  · contradiction

def hasAttribute (first : Nat) (fields : Array (List Nat)) (handle key : Nat) : Option Bool := do
  let i ← fieldOrigin first fields.size handle
  return (← fields[i]?).contains key

/-- Invalid input handles are distinct from a valid field with no value
for this key. Values keep the field order of the attribute's type. -/
def getAttribute {α : Type} (first : Nat) (fields : Array (List (Nat × α)))
    (handle key : Nat) : Option (Option α) := do
  let i ← fieldOrigin first fields.size handle
  let row ← fields[i]?
  return (row.find? (·.1 == key)).map Prod.snd

/-- A present attribute is constructed with the same checked layout
as an options record. An absent field inside it still yields a record. -/
def attributeRecord (p : IProgram) (ty : IType)
    (values : Option (List (Option Val))) : Option (Option Val) := do
  let some fields := values | return none
  return some (← inputValue p 0 0 ty (.options fields))

-- Text fields of a written attribute use the same guest handles as options.
#guard Id.run do
  let p := {textLayout with structs := ("Rename", [("to", .struct "Name")]) :: textLayout.structs}
  return match attributeRecord p (.struct "Rename") (some [some (.label "id")]) with
  | some (some (.struct #[.label "id"])) => true
  | _ => false

/-- Charge the row before lookup, plus result construction when
reading data. Presence alone never copies a record. -/
def attributeSteps (row : List (Nat × Nat)) (key : Nat) (readValue : Bool) : Nat :=
  row.length + if readValue then
    match row.find? (·.1 == key) with
    | some (_, size) => 2 + size
    | none => 1
  else 0

/-- Only an entry unwraps a fallible result. A helper's result stays
ordinary data until its caller matches it. The payload of an error is
a compiler-owned handle to an origin and message. -/
def entryResult (ok err : Nat) (value : Val) : Except String (Except Val Val) := do
  unless (ok == 0 && err == 1) || (ok == 1 && err == 0) do throw "invalid Result tags"
  let .enum tag #[payload] := value | throw "expected a unary result variant"
  if tag == ok then
    let .made .. := payload | throw "expected code"
    return .ok payload
  if tag == err then return .error payload
  throw "unexpected result tag"

end Reference.MacroRun

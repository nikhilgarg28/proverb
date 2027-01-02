import Reference.MacroQuotes

/-! Lower the checked, value-only part of a producer into ordinary erased
functions. Source positions can be local or mapped to a compiler image.
No guest function body or local numbering comes from the compiler. -/
namespace Reference.MacroLower
open Reference.Types Reference.MacroQuotes Proverb.CoreSpec.Erase

/-- Operations reached by lowering checked expressions, including both
arms of a conditional. Quoted runtime calls do not enter this closure. -/
structure Dependencies where
  helpers : Array (FnSig × Array Ty) := #[]
  literals : Array (String × String) := #[]
  indices : Array (String × Nat × Nat) := #[]
  iterator : Bool := false
  sequences : Bool := false
  receiver : Bool := false

private structure Lower where
  deps : Dependencies := {}
  locals : Array (String × IType) := #[]
  slots : Std.HashMap Nat Nat := {}
  code : Array IStmt := #[]
  labels : Nat := 0

private abbrev Build := StateT Lower (Except String)

private def fresh (ty : IType) (binding : Option Nat := none) : Build Nat := do
  let s ← get
  let i := s.locals.size
  let slots := if let some d := binding then s.slots.insert d i else s.slots
  set { s with locals := s.locals.push ("",ty), slots }
  return i

private def requireOp (update : Dependencies → Dependencies) : Build Unit :=
  modify fun s => { s with deps := update s.deps }

private def emit (stmt : IStmt) : Build Unit :=
  modify fun s => { s with code := s.code.push stmt }

private def localRead (decl : Nat) : Build IOperand := do
  let some i := (← get).slots[decl]? | throw "unbound guest local"
  return .read ⟨.local i, []⟩

/-- Erased types supplied by the linked image. Their nominal keys are
allocated independently of source declarations. -/
structure ViewABI where
  fields : IType
  optionField : IType
  name : IType

private def fieldArray (w : World) : Ty → Bool
  | .adt array [.adt item []] =>
    w.lang["macros.const_array"]? == some array && w.lang["macros.field"]? == some item
  | _ => false

private def valueType (w : World) (handle : IType) (view : Option ViewABI) (ty : Ty) : Except String IType := do
  if ty == .bool then return .bool
  if statementType w == some ty then return handle
  if let .adt key _ := ty then
    if w.lang["macros.struct"]? == some key || fieldArray w ty then
      let some abi := view | throw "missing field array type"
      return abi.fields
    if containsCode w ty && ["macros.expr","macros.var","macros.stmts","macros.field",
        "macros.some","macros.type","macros.impl"].any (fun item => w.lang[item]? == some key) then
      return handle
  throw "unsupported guest value type"

private structure Context where
  w : World
  source : Checked
  handle : IType
  addresses : Option (Array Address)
  view : Option ViewABI
  generics : Array Generic

private def call (c : Context) (name : String) (args : Array IArg) (dest : Option Nat) : Build IOperand := do
  let i ← match dest with
    | some slot => pure slot
    | none => fresh c.handle
  emit (.assign ⟨.local i, []⟩ (.call name args.toList))
  return .read ⟨.local i, []⟩

private def operation (c : Context) (n : Nat) (op : String) : Build String := do
  if let some addresses := c.addresses then
    return ← ofExcept (c.source.operation addresses n op)
  return c.source.path ++ "::$" ++ op ++ toString n

private def invoke (c : Context) (n : Nat) (op : String) (args : Array IArg) (dest : Option Nat) : Build IOperand := do
  call c (← operation c n op) args dest

private def binding (tf : TFile) (n : Nat) : Except String Nat := do
  unless tf.src.kind n == "PathExpr" do throw "expected guest path"
  let some tok := (pathToks tf.src n).back? | throw "missing guest path"
  let some (.loc d _) := tf.names[tok]? | throw "expected guest local"
  return d

private def storeOperand (i : Nat) (value : IOperand) : Build Unit := do
  let direct := match value with
    | .read ⟨.local j, []⟩ => i == j
    | _ => false
  unless direct do emit (.assign ⟨.local i, []⟩ (.use value))

private partial def operand (c : Context) (n : Nat) (dest : Option Nat := none) : Build IOperand := do
  let tf := c.source.file
  let f := tf.src
  match f.kind n with
  | "PathExpr" => localRead (← ofExcept (binding tf n))
  | "Lit" =>
    if f.has n "True" then return .bool true
    if f.has n "False" then return .bool false
    if let some tok := f.child n "Str" then
      let some abi := c.view | throw "missing guest name type"
      let some (.adt key []) := c.source.types[n]? | throw "expected a checked name"
      unless c.w.lang["macros.name"]? == some key do throw "expected a name"
      let name ← operation c n "name"
      requireOp fun d => { d with literals := d.literals.push (name,f.text tok) }
      let i ← match dest with
        | some i => pure i
        | none => fresh abi.name
      return ← call c name #[] (some i)
    throw "unsupported guest literal"
  | "FieldExpr" =>
    let #[base] := f.nodes n | throw "missing view"
    let some field := f.child n "Ident" | throw "missing view member"
    if f.text field == "ty" then
      let some (.adt marker []) := c.source.types[n]? | throw "missing type view"
      unless c.w.lang["macros.type"]? == some marker do throw "expected a type view"
      match c.source.types[base]? with
      | some (.adt key []) =>
        unless c.w.lang["macros.field"]? == some key do throw "expected a field"
        return ← operand c base dest
      | some (.adt key [.param i]) =>
        unless c.w.lang["macros.struct"]? == some key do throw "expected a struct"
        let some g := c.generics[i]? | throw "unbound subject"
        discard <| operand c base
        return ← localRead g.decl
      | _ => throw "expected a declaration"
    let some (.adt subject [_]) := c.source.types[base]? | throw "missing struct type"
    unless f.text field == "fields" && c.w.lang["macros.struct"]? == some subject &&
        (c.source.types[n]?.any (fieldArray c.w)) do throw "expected a checked field view"
    -- The struct view is represented by its field array in the guest.
    operand c base dest
  | "CallExpr" =>
    let [(_,sig)] := c.source.calls.filter (·.1 == n) | throw "missing or ambiguous guest callee"
    let some argList := f.child n "Args" | throw "missing guest arguments"
    let actual := f.nodes argList
    let file := c.w.files[sig.file]!
    if let some (.adt key _) := sig.owner then
      unless file.standard && c.w.lang["macros.var"]? == some key do throw "unsupported guest method"
      match file.src.langAttr sig.node, actual with
      | some "macros.var.receiver", #[] =>
        requireOp fun d => { d with receiver := true }
        return ← call c "$receiver" #[] dest
      | some "macros.var.new", #[lit] =>
        return ← call c "$variable_new" #[.value (← operand c lit)] dest
      | _, _ => throw "unsupported guest variable operation"
    unless computesCode c.w sig && !sig.logic && sig.receiver.isNone &&
        sig.retMode == .val && sig.params.size == actual.size &&
        sig.params.all (·.mode == .val) do throw "unsupported guest callee"
    let indices := c.source.indices[n]?.getD #[]
    unless indices.size == sig.generics.size do throw "missing guest type arguments"
    let mut values := #[]
    for expr in actual do
      let some t := c.source.types[expr]? | throw "unchecked guest argument"
      let dst ← fresh (← ofExcept (valueType c.w c.handle c.view t))
      let v ← operand c expr (some dst)
      storeOperand dst v
      values := values.push (IArg.value (.read ⟨.local dst, []⟩))
    for h : i in [:indices.size] do
      let .param index := indices[i] | throw "unsupported guest type argument"
      unless index < c.generics.size do throw "unbound guest type argument"
      let args ← c.generics.mapM fun g => return IArg.value (← localRead g.decl)
      let shape := (← operation c n "index") ++ "_" ++ toString i
      requireOp fun d => { d with indices := d.indices.push (shape,args.size,index) }
      let v ← call c shape args none
      values := values.push (.value v)
    requireOp fun d => { d with helpers := d.helpers.push (sig,indices) }
    let name := String.intercalate "::" ([file.pkg] ++ file.src.dirs ++ [sig.name])
    call c name values dest
  | "MethodCall" =>
    unless c.source.requests.any (·.1 == n) do throw "unregistered guest operation"
    let some base := (f.nodes n)[0]? | throw "missing field receiver"
    let some argList := f.child n "Args" | throw "missing requirement arguments"
    let mut values := #[IArg.value (← operand c base)]
    for arg in f.nodes argList do
      values := values.push (.value (← operand c arg))
    invoke c n "require" values dest
  | "TemplateExpr" =>
    let some code := (f.nodes n)[0]? | throw "empty template"
    if let some parts := sequenceOperands c.w f c.source.types code then
      if parts.size != 1 then requireOp fun d => { d with sequences := true }
      match parts with
      | #[] => return ← call c "$statements_empty" #[] dest
      | #[a] => return ← operand c a dest
      | #[a,b] => return ← call c "$statements_append" #[.value (← operand c a), .value (← operand c b)] dest
      | _ => throw "unsupported sequence arity"
    let some layout := c.source.layouts.find? (·.node == n) | throw "missing guest layout"
    let mut args := #[]
    for input in layout.inputs do
      let arg ← match input with
        | .generic d | .field d => localRead d
        | .splice hole => do
          let some op := (f.nodes hole)[0]? | throw "missing guest operand"
          operand c op
      args := args.push (IArg.value arg)
    invoke c n "quote" args dest
  | _ => throw s!"unsupported guest operand {f.kind n}"

private def releaseTemps (start : Nat) : Build Unit := do
  for i in [start:(← get).locals.size] |>.toList.reverse do emit (.endE i)

/-- Branches share local numbering but never see one another's bindings. -/
private def branch (body : Build Unit) (exitLabel : Option Nat) : Build IStmt := do
  let saved ← get
  set { saved with code := #[] }
  body
  if let some label := exitLabel then emit (.brk label)
  let completed ← get
  set { saved with locals := completed.locals, labels := completed.labels, deps := completed.deps }
  return .block completed.code.toList

private def initializeLocal (c : Context) (stmt : Nat) : Build Nat := do
  let f := c.source.file.src
  unless (f.child stmt "PermBinds").isNone do throw "unsupported guest bindings"
  let some pat := f.child stmt "IdentPat" | throw "expected guest binding"
  let some d := f.child pat "Ident" | throw "missing guest binding"
  let some expr := (f.nodes stmt).back? | throw "missing guest initializer"
  let some t := c.source.types[expr]? | throw "unchecked guest initializer"
  let i ← fresh (← ofExcept (valueType c.w c.handle c.view t)) (some d)
  let value ← operand c expr (some i)
  storeOperand i value
  releaseTemps (i+1)
  return i

private def readSlot (slot : Nat) : IOperand := .read ⟨.local slot, []⟩

/-- Iterate a checked field view using the ordinary iterator protocol.
Snapshot the current array before advancing. The case binder and the
source binding are distinct locals, as in erased source loops. -/
private def fieldLoop (c : Context) (pat collection : Nat) (body : Build Unit) : Build Unit := do
  let f := c.source.file.src
  let some abi := c.view | throw "missing field iterator types"
  unless f.kind pat == "IdentPat" && c.source.types[collection]?.any (fieldArray c.w) do
    throw "unsupported guest iteration"
  let some d := f.child pat "Ident" | throw "missing item binding"
  requireOp fun d => { d with iterator := true }
  let input ← operand c collection
  let label := (← get).labels
  modify fun s => { s with labels := s.labels + 1 }
  let iter ← fresh abi.fields
  storeOperand iter input
  let next ← fresh abi.optionField
  let current ← fresh abi.fields
  let saved ← fresh abi.fields
  let rest ← fresh abi.fields
  let payload ← fresh c.handle
  let step ← branch (do
    storeOperand saved (readSlot iter)
    emit (.assign ⟨.local rest, []⟩ (.call "$array_tail" [.value (readSlot iter)]))
    storeOperand iter (readSlot rest)
    emit (.endE rest)
    storeOperand current (readSlot saved)
    emit (.endE saved)
    emit (.assign ⟨.local next, []⟩ (.call "$array_get" [.value (readSlot current),
      .value (.integer 64 false 0)]))
    let more ← branch (do
      let localSlot ← fresh c.handle (some d)
      storeOperand localSlot (readSlot payload)
      body
      for j in [localSlot,payload,current,next] do emit (.endE j)
      emit (.cont label)) none
    let doneArm := IStmt.block [.endE current,.endE next,.brk label]
    emit (.case (readSlot next) [(0,[payload],more),(1,[],doneArm)])) none
  emit (.loop label step)
  emit (.endE iter)

private partial def lowerCode (c : Context) (n : Nat) (tail : Bool) : Build Unit := do
  let f := c.source.file.src
  let children := f.nodes n
  match f.kind n with
  | "Block" =>
    let mut bindings := #[]
    for stmt in (if tail then children.pop else children) do
      match f.kind stmt with
      | "LetStmt" => bindings := bindings.push (← initializeLocal c stmt)
      | "ExprStmt" =>
        let #[expr] := f.nodes stmt | throw "missing expression statement"
        lowerCode c expr false
      | _ => throw "unsupported guest statement"
    if tail then
      let some last := children.back? | throw "empty guest block"
      unless f.kind last == "ExprStmt" && !(f.has last "Semi") do throw "missing guest result"
      let #[expr] := f.nodes last | throw "missing guest tail"
      lowerCode c expr true
    else
      for i in bindings.reverse do emit (.endE i)
  | "AssignExpr" =>
    unless !tail && operator f n == "=" do throw "unsupported guest assignment"
    let #[lhs,rhs] := children | throw "missing assignment operands"
    let d ← ofExcept (binding c.source.file lhs)
    let some slot := (← get).slots[d]? | throw "unbound assignment target"
    let start := (← get).locals.size
    let value ← operand c rhs
    emit (.assign ⟨.local slot, []⟩ (.use value))
    releaseTemps start
  | "ForExpr" =>
    if tail then throw "expected value after guest loop"
    let #[pat,collection,body] := children | throw "unsupported guest loop"
    fieldLoop c pat collection (lowerCode c body false)
  | "IfExpr" =>
    let #[test,yes,no] := children | throw "expected both guest branches"
    let start := (← get).locals.size
    let cond ← operand c test
    let next := (← get).labels
    let label := if tail then none else some next
    if !tail then modify fun s => { s with labels := s.labels+1 }
    let stop := (← get).locals.size
    let left ← branch (lowerCode c yes tail) label
    let right ← branch (lowerCode c no tail) label
    let stmt := IStmt.ite cond left right
    if let some i := label then
      emit (.loop i (.block [stmt]))
      for j in [start:stop] |>.toList.reverse do emit (.endE j)
    else emit stmt
  | _ =>
    unless tail do throw "unsupported guest expression statement"
    emit (.ret (← operand c n))

structure Lowered where
  signature : FnSig
  fn : IFunction
  source : Checked
  deps : Dependencies

def lowerUnit (w : World) (tb : Founded.Tables) (s : FnSig) (handle : IType)
    (addresses : Option (Array Address)) (view : Option ViewABI) : Except String Lowered := do
  let source ← checkProducer w tb s
  if s.logic || s.receiver.isSome || s.retMode != .val then throw "unsupported guest signature"
  match handle with
  | .unit | .struct _ => pure ()
  | _ => throw "expected an opaque handle"
  let result ← valueType w handle view s.ret
  let some body := source.file.src.child s.node "Block" | throw "missing guest body"
  let build : Build Unit := do
    for p in s.params do
      unless p.mode == .val do throw "expected value parameter"
      let _ ← fresh (← ofExcept (valueType w handle view p.ty)) (some p.decl)
    for g in s.generics do
      unless g.kind == .type do throw "unsupported guest generic"
      let _ ← fresh handle (some g.decl)
    lowerCode { w, source, handle, addresses, view, generics := s.generics } body true
  let (_, st) ← build.run {}
  let fn : IFunction := {
    name := source.path, cAbi := false, result
    params := (List.range (s.params.size+s.generics.size)).map (·, .value)
    locals := st.locals.toList, body := some (.block st.code.toList) }
  return ⟨s,fn,source,st.deps⟩

def lower (w : World) (tb : Founded.Tables) (s : FnSig) (handle : IType)
    (addresses : Array Address) (view : Option ViewABI := none) : Except String IFunction :=
  (lowerUnit w tb s handle (some addresses) view).map (·.fn)

end Reference.MacroLower

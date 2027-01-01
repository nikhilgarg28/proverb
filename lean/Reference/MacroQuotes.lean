import Reference.Check
import Reference.MacroRun

/-! Correspondence between checked source and handle-only constructors.
The source file and the compiler's address map must describe the same
revision. Dense parser ordinals need not agree across the two trees. -/
namespace Reference.MacroQuotes
open Reference.Types Reference.MacroRun Proverb.CoreSpec.Erase

structure Address where
  start : Nat
  stop : Nat
  address : Nat
  deriving BEq, Repr

inductive Input where
  | generic (decl : Nat)
  | field (binding : Nat)
  | splice (hole : Nat)
  deriving BEq, Repr

structure Layout where
  node : Nat
  inputs : Array Input
  /-- The index for every field selection, including repeated reads. -/
  selectors : Array (Nat × Nat)
  /-- Proof obligations are retained in the source, outside the guest ABI. -/
  contracts : Array Nat
  deriving BEq, Repr

def sequenceOperands (w : World) (f : SFile) (types : Std.HashMap Nat Ty)
    (code : Nat) : Option (Array Nat) := do
  if f.kind code != "Block" || f.has code "LBrace" then failure
  let statements := f.nodes code
  if statements.size > 2 then failure
  statements.mapM fun stmt => do
    if f.kind stmt != "ExprStmt" then failure
    let some hole := f.child stmt "Splice" | failure
    let some operand := (f.nodes hole)[0]? | failure
    let some ty := types[operand]? | failure
    if statementType w != some ty then failure
    return operand

/-- The constructor receives indices, then field witnesses in first-use
order, then the remaining operands in lexical order. Splices inside
an operand belong to that computation's own quotes. -/
private def layout (w : World) (s : FnSig) (st : BSt) (types : Std.HashMap Nat Ty)
    (q : Nat) : Except String (Option Layout) := do
  let tf := w.files[s.file]!
  let f := tf.src
  let some code := (f.nodes q)[0]? | throw "empty template"
  if (sequenceOperands w f types code).isSome then return none
  let mut inputs := if s.outputTrait.isSome || f.kind s.node != "MacroItem" then
      s.generics.map fun g => Input.generic g.decl
    else #[]
  let mut selectors := #[]
  let mut contracts := #[]
  let mut holes := #[]
  let mut stack : Array (Nat × Option Nat) := #[(code,none)]
  while !stack.isEmpty do
    let (n, parent) := stack.back!
    stack := stack.pop
    -- A nested selection visits the receiver first, then its selector.
    if let some field := parent.filter (fun p => f.kind p == "FieldExpr" &&
        (f.nodes p)[1]? == some n && f.kind n == "Splice") then
      let hole := n
      let some op := f.child hole "PathExpr" | throw "missing witness"
      let some tok := (pathToks f op).back? | throw "missing witness name"
      let some (.loc binding _) := tf.names[tok]? | throw "expected local witness"
      let some opened := st.fieldTypes[(q,binding)]? | throw "unopened witness"
      unless types[field]? == some opened do throw "different field type"
      let arg := Input.field binding
      let index := inputs.findIdx (· == arg)
      if index == inputs.size then inputs := inputs.push arg
      selectors := selectors.push (hole,index)
    else if f.kind n == "Splice" then
      let some op := (f.nodes n)[0]? | throw "missing splice operand"
      let some ty := types[op]? | throw "unchecked splice operand"
      if unclearTy ty then throw "unresolved splice operand"
      unless containsCode w ty || statementType w == some ty do
        throw "non-handle splice requires a typed constructor"
      holes := holes.push (Input.splice n)
    else if ["Gives", "Needs"].contains (f.kind n) then
      for i in [n:f.elems[n]!.next] do
        if f.kind i == "Splice" then
          unless st.captures.contains i do throw "unchecked contract operand"
          contracts := contracts.push i
    else
      stack := stack ++ (f.nodes n).reverse.map (·, some n)
  return some { node := q, inputs := inputs ++ holes, selectors, contracts }

/-- A single declaration check feeds constructor linking and local
placement. Both see the same resolved file and expression types. -/
structure Checked where
  private mk ::
  file : TFile
  path : String
  varKey : Option String
  opaqueKey : Option String
  statements : Option Ty
  calls : List (Nat × FnSig)
  quotedMethods : Array QuotedMethod
  indices : Std.HashMap Nat (Array Ty)
  requests : Array (Nat × FieldEvidence)
  layouts : Array Layout
  types : Std.HashMap Nat Ty

def checkProducer (w : World) (tb : Founded.Tables) (s : FnSig) : Except String Checked := do
  unless computesCode w s do throw "expected a code producer"
  let some result := checkFn w tb s | throw "missing producer body"
  let st ← result
  unless st.errors.isEmpty do throw "invalid producer"
  let types := Std.HashMap.ofList st.exprs.toList
  let f := w.files[s.file]!.src
  let mut out := #[]
  for q in [s.node:f.elems[s.node]!.next] do
    if f.kind q != "TemplateExpr" then continue
    unless types.contains q do throw "unchecked template"
    if let some l ← layout w s st types q then out := out.push l
  let tf := w.files[s.file]!
  let path := String.intercalate "::" ([tf.pkg] ++ tf.src.dirs ++ [s.name])
  let mut requests := #[]
  for n in st.fieldRequests do
    let some target := types[n]?.bind (fieldEvidence w) | throw "unresolved field requirement"
    requests := requests.push (n,target)
  let sc : TyScope := { file := s.file, generics := s.generics, selfTy := s.owner, traitContext := s.traitContext }
  let ctx : BCx := { w, fi := s.file, sig := s, sc }
  let mut indices := {}
  for (n,_,tyArgs) in st.requirements do
    let resolved := ((tyArgs.mapM zonk) ctx st).1
    indices := Std.HashMap.insert indices n resolved
  return ⟨tf,path,w.lang["macros.var"]?,w.lang["macros.any"]?,statementType w,st.calls,st.quotedMethods,indices,requests,out,types⟩

def checked (w : World) (tb : Founded.Tables) (s : FnSig) : Except String (Array Layout) :=
  (checkProducer w tb s).map (·.layouts)

/-- Match by the checked source range, independently of parser ordinals. -/
def Checked.operation (c : Checked) (addresses : Array Address) (node : Nat) (op : String) :
    Except String String := do
  let some e := c.file.src.elems[node]? | throw "missing source node"
  let #[a] := addresses.filter fun (a : Address) => a.start == e.start && a.stop == e.stop
    | throw "missing or ambiguous source address"
  unless (addresses.filter (·.address == a.address)).size == 1 do
    throw "duplicate compiler address"
  return c.path ++ "::$" ++ op ++ toString a.address

/-- Bind the contiguous source-template portion of the table. Synthetic
operations, including statement concatenation, have separate registrations.
Only quotes with constructors need an address in the supplied map. -/
def Checked.link (c : Checked) (addresses : Array Address) (p : IProgram) (first : Nat) :
    Except String (List Quote) := do
  let path := c.path
  let mut result := #[]
  for l in c.layouts do
    let name ← c.operation addresses l.node "quote"
    let i := p.functions.findIdx (·.name == name)
    let some ctor := p.functions[i]? | throw "missing quote constructor"
    if (p.functions.drop (i+1)).any (·.name == name) ||
        result.any (fun (q : Quote) => q.function == i) then throw "ambiguous quote constructor"
    if ctor.body.isSome || ctor.cAbi || ctor.params.length != l.inputs.size then
      throw "invalid constructor signature"
    match ctor.result with
    | .unit => pure ()
    | .struct key =>
      unless (p.structs.filter (·.1 == key)).map Prod.snd == [[]] do
        throw "expected an opaque handle"
    | _ => throw "expected a handle result"
    let mut seen := #[]
    for (slot, mode) in ctor.params do
      if seen.contains slot then throw "duplicate operand slot"
      seen := seen.push slot
      let some (_, t) := ctor.locals[slot]? | throw "missing operand slot"
      unless mode == .value && t == ctor.result do throw "expected a handle operand"
    result := result.push (⟨i,first + result.size,l.inputs.size⟩ : Quote)
  for (fn, i) in p.functions.zipIdx do
    if fn.name.startsWith (path ++ "::$quote") && !result.any (·.function == i) then
      throw "unmatched quote constructor"
  return result.toList

def link (w : World) (tb : Founded.Tables) (s : FnSig)
    (addresses : Array Address) (p : IProgram) (first : Nat) : Except String (List Quote) := do
  (← checkProducer w tb s).link addresses p first

end Reference.MacroQuotes

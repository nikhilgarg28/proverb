import Reference.MacroLower
import Reference.MacroFields

/-! Build the checked guest closure from source alone. Local syntax ids
are private to this program. No functions, type names, positions or
operation tables are imported from the compiler's erased image. -/
namespace Reference.MacroProgram
open Reference.Types Reference.MacroLower Reference.MacroRun
open Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun

private def code : IType := .struct "Code"
private def view : ViewABI := ⟨.struct "Fields", .enum "Next", .struct "Name"⟩

private def closure (w : World) (tb : Founded.Tables) (root : FnSig) :
    Except String (Array MacroLower.Lowered) := do
  let mut todo := #[root]
  let mut seen := #[]
  let mut units := #[]
  while let some s := todo.back? do
    todo := todo.pop
    let key := (s.file,s.node)
    if seen.contains key then continue
    seen := seen.push key
    let unit ← lowerUnit w tb s code none (some view)
    units := units.push unit
    todo := todo ++ unit.deps.helpers.reverse.map Prod.fst
  return units

private def externalFn (name : String) (inputs : List IType) (result : IType) : IFunction :=
  { name, cAbi := false, result, body := none
    locals := inputs.map ("",·), params := (List.range inputs.length).map (·,.value) }

structure Program where
  private mk ::
  entry : String
  ir : IProgram
  quotes : List Quote
  arrays : List (Nat × ArrayOp)
  names : List (Nat × NameOp)
  sites : Array MacroFields.Site
  /-- Parameter projected by each forwarded generic index constructor. -/
  indices : Array (Nat × Nat)
  /-- Start of each function's contiguous quote layouts. -/
  sources : Array (Nat × MacroQuotes.Checked)
  arguments : MacroLocals.Arguments

private structure Table where
  functions : Array IFunction
  quotes : Array Quote := #[]

private def constructor (t : Table) (name : String) (arity : Nat) : Table :=
  { functions := t.functions.push (externalFn name (List.replicate arity code) code)
    quotes := t.quotes.push ⟨t.functions.size,t.quotes.size,arity⟩ }

private def literal (token : String) : Except String String := do
  unless token.startsWith "\"" && token.endsWith "\"" && !token.contains '\\' do
    throw "unsupported name literal encoding"
  return ((token.drop 1).dropEnd 1).toString

/-- A requirement records only a field, even when the helper discards
its result. Follow its subject back through all reaching calls. A site
with conflicting entry parameters cannot justify a field selection. -/
private def subjectOf (units : Array MacroLower.Lowered) (root owner : FnSig) (ty : Ty) : Ty := Id.run do
  let .param index := ty | return .error
  let mut todo := #[(owner,index)]
  let mut seen := #[]
  let mut found := none
  while let some (target,i) := todo.back? do
    todo := todo.pop
    let key := (target.file,target.node,i)
    if seen.contains key then continue
    seen := seen.push key
    if target.file == root.file && target.node == root.node then
      if found.any (· != i) then return .error
      found := some i
    for caller in units do
      for (callee,actual) in caller.deps.helpers do
        if callee.file != target.file || callee.node != target.node then continue
        let some (.param j) := actual[i]? | return .error
        todo := todo.push (caller.signature,j)
  return (found.map Ty.param).getD .error

def compile (w : World) (tb : Founded.Tables) (root : FnSig) : Except String Program := do
  let units ← closure w tb root
  let some entry := units[0]? | throw "missing entry"
  let mut t : Table := { functions := units.map (·.fn) }
  let mut indices := #[]
  let mut projections := {}
  let mut sources := #[]
  for u in units do
    for (symbol,arity,param) in u.deps.indices do
      projections := Std.HashMap.insert projections t.quotes.size (arity,param)
      indices := indices.push (t.quotes.size,param)
      t := constructor t symbol arity
    sources := sources.push (t.quotes.size,u.source)
    for layout in u.source.layouts do
      t := constructor t (u.source.path ++ "::$quote" ++ toString layout.node) layout.inputs.size
  if units.any (·.deps.sequences) then
    t := constructor t "$statements_empty" 0
    t := constructor t "$statements_append" 2
  -- Declaration operations occupy one ABI group, followed by the
  -- checked requirement sites. Quote numbers are independent of slots.
  if units.any (fun u => u.deps.receiver || !u.source.requests.isEmpty) then
    t := constructor t "$project" 2
    t := constructor t "$initialize" 2
    t := constructor t "$receiver" 0
  let mut sites := #[]
  for u in units do
    for (n,requirement) in u.source.requests do
      let subject := subjectOf units root u.signature requirement.subject
      -- The single field view is indexed by the entry's first parameter.
      -- Check the route before erasure, even if the loop will be empty.
      unless subject == .param 0 do throw "field witness belongs to another subject"
      let requirement := { requirement with subject }
      let message := MacroFields.hasMessage u.source n
      let args := if message then [code, view.name] else [code]
      let symbol := u.source.path ++ "::$require" ++ toString n
      sites := sites.push (⟨t.functions.size,t.quotes.size,requirement,message⟩ : MacroFields.Site)
      t := { functions := t.functions.push (externalFn symbol args code)
             quotes := t.quotes.push ⟨t.functions.size,t.quotes.size,args.length⟩ }
  let mut functions := t.functions
  let mut names := #[]
  for u in units do
    for (symbol,token) in u.deps.literals do
      names := names.push (functions.size,NameOp.literal (← literal token))
      functions := functions.push (externalFn symbol [] view.name)
  if !names.isEmpty then
    names := names.push (functions.size,NameOp.variableOf)
    functions := functions.push (externalFn "$variable_new" [view.name] code)
  let mut arrays := #[]
  if units.any (·.deps.iterator) then
    arrays := arrays.push (functions.size,ArrayOp.tail)
    functions := functions.push (externalFn "$array_tail" [view.fields] view.fields)
    arrays := arrays.push (functions.size,ArrayOp.get 0 1)
    functions := functions.push (externalFn "$array_get" [view.fields,.int 64 false] view.optionField)
  let symbols := functions.map (·.name)
  unless symbols.toList.eraseDups.length == symbols.size do throw "ambiguous guest symbol"
  let ir : IProgram := {
    statics := [], structs := [("Code",[]),("Fields",[]),("Name",[])]
    enums := [("Next",[("Some",[code]),("None",[])])], functions := functions.toList }
  return ⟨entry.fn.name,ir,t.quotes.toList,arrays.toList,names.toList,sites,indices,sources,
    ⟨root.params.size,root.generics.size,projections⟩⟩

def Program.plans (p : Program) : Except String MacroLocals.Plans :=
  MacroLocals.linkPlans p.sources (some p.arguments)

def Program.run (p : Program) (inputs : List MacroRun.Input) (budget : Budget := {}) :=
  expandObserved (p.sites.toList.map (·.function)) p.ir p.entry p.quotes inputs budget p.arrays p.names

end Reference.MacroProgram

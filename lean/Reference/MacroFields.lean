import Reference.MacroLocals

/-! A checked field requirement is an effect even if its witness is
discarded. Resolve the field and evidence in the consuming package, so
a cached guest result carries no field type or selected implementation. -/
namespace Reference.MacroFields
open Reference.Types Reference.MacroQuotes Reference.MacroRun
open Proverb.CoreSpec.Erase Proverb.CoreSpec.TreeRun

structure Site where
  function : Nat
  template : Nat
  requirement : FieldEvidence
  message : Bool

def hasMessage (helper : Checked) (n : Nat) : Bool :=
  let f := helper.file.src
  (f.child n "Args").any fun node => !(f.nodes node).isEmpty

/-- Only typed primitive calls in the checked helper can authorize
observations. Match the registered declaration and its source range. -/
def sites (helper : Checked) (addresses : Array Address) (p : IProgram)
    (qs : List Quote) : Except String (Array Site) := do
  let mut out := #[]
  for (n, requirement) in helper.requests do
    let name ← helper.operation addresses n "require"
    let [(_,i)] := p.functions.zipIdx.filter (fun (fn,_) => fn.name == name)
      | throw "missing or ambiguous requirement function"
    let [q] := qs.filter (·.function == i) | throw "missing requirement constructor"
    let message := hasMessage helper n
    if q.holes != (if message then 2 else 1) || (qs.filter (·.template == q.template)).length != 1 ||
        out.any (fun (s : Site) => s.function == i) then throw "invalid requirement constructor"
    out := out.push (⟨i,q.template,requirement,message⟩ : Site)
  for (fn, i) in p.functions.zipIdx do
    if fn.name.startsWith (helper.path ++ "::$require") && !out.any (·.function == i) then
      throw "unmatched requirement constructor"
  return out

structure Evidence where
  goal : TraitApplication
  implementation : String

structure Witness where
  template : Nat
  ordinal : Nat
  field : Field
  evidence : Array Evidence

structure Projection where
  receiver : Nat
  witness : Witness

/-- Select only a unique monomorphic source implementation. The
ordinary founded query checks prerequisites, including projections. -/
private def select (w : World) (tb : Founded.Tables) (s : FnSig)
    (sc : TyScope) (goal : TraitApplication) (note : String) : Except String Evidence := do
  let goal := Founded.normalApp w tb s goal
  let some ok := Founded.answer (Queries.instanceClasses w sc #[]) w tb s #[] goal
    | throw "field evidence limit"
  unless ok do throw s!"missing field evidence for {goal.key}{note}"
  let candidates := (tb.byTrait.getD goal.key #[]).filter fun ix =>
    (Founded.instanceArguments w tb s 129 ix (goal.receiver :: goal.arguments.toList)).isSome
  let #[ix] := candidates | throw "expected a unique field implementation"
  let inst := w.instances[ix]!
  unless inst.generics.isEmpty do throw "generic field implementation"
  return ⟨goal,keyOf w.files[inst.file]! inst.node⟩

private def decode (first count : Nat) : Val → Except String (Nat × Nat × Option String)
  | .made tag operands => do
    let (raw,msg) ← match operands with
      | #[.made raw #[]] => pure (raw,none)
      | #[.made raw #[], .label text] => pure (raw,some text)
      | _ => throw "malformed field operands"
    if tag < first+count || raw < first || raw >= first+count then throw "invalid field input"
    return (tag-first-count,raw-first,msg)
  | _ => throw "malformed field witness"

/-- Check the execution log before projecting any selectors. A direct
associated bound such as ModelOf<Self>: PartialEquiv must use the model
of this particular field. -/
private def discharge (w : World) (tb : Founded.Tables) (s : FnSig) (subject : String)
    (first : Nat) (ops : Array Site) (log : Array Val) : Except String (Array Witness) := do
  let some adt := w.adts[subject]? | throw "missing subject"
  unless w.files[adt.file]!.src.kind adt.node == "StructItem" && adt.generics.isEmpty do
    throw "expected a concrete struct"
  -- The single struct view is rooted at entry parameter zero. Check
  -- its implicit Discard bound even if the producer inspected no fields.
  if adtNotDiscard w adt then
    let some g := s.generics[0]? | throw "missing subject parameter"
    unless genericMaybeLinear w.files[s.file]! g do throw "subject requires Discard"
  let sc : TyScope := { file := adt.file, generics := #[], selfTy := some (.adt subject []) }
  let mut out := #[]
  for v in log do
    let (tag,ordinal,msg) ← decode first adt.fields.size v
    let note := (msg.map (": " ++ ·)).getD ""
    let #[site] := ops.filter (·.template == tag) | throw "unknown requirement"
    unless site.message == msg.isSome do throw "wrong requirement arity"
    -- This replay has one struct view. The linker resolves the helper's
    -- subject into the entry signature before an obligation can use it.
    unless site.requirement.subject == .param 0 do throw "unsupported requirement subject"
    let field := adt.fields[ordinal]!
    if field.logical || unclearTy field.ty then throw "expected a runtime field"
    if site.requirement.copy then
      let (copies,_) := (copyTy field.ty { w, fi := adt.file, sig := s, sc }).run {}
      unless copies do throw ("field requires Copy" ++ note)
    if site.requirement.discard then
      let (linear,_) := (linearTy field.ty { w, fi := adt.file, sig := s, sc }).run {}
      if linear then throw ("field requires Discard" ++ note)
    let mut proofs := #[]
    for key in site.requirement.traits do
      proofs := proofs.push (← select w tb s sc { key, receiver := field.ty } note)
      for implied in traitRequirements w key do
        let .assoc _ _ [.param 0] := implied.receiver | continue
        unless implied.arguments.isEmpty do throw "parameterized projected field requirement"
        proofs := proofs.push (← select w tb s sc (Founded.substApp #[field.ty] implied) note)
    out := out.push (⟨tag,ordinal,field,proofs⟩ : Witness)
  return out

def check (w : World) (tb : Founded.Tables) (s : FnSig)
    (subject : String) (first : Nat) (ops : Array Site) (observed : Array Val)
    (uses : Array MacroLocals.Selection) : Except String (Array Witness × Array Projection) := do
  let log ← discharge w tb s subject first ops observed
  let some adt := w.adts[subject]? | throw "missing subject"
  let byField := Std.HashMap.ofList (log.toList.map fun x => ((x.template,x.ordinal),x))
  let mut result := #[]
  for use in uses do
    let (tag,ordinal,msg) ← decode first adt.fields.size use.witness
    let some witness := byField[(tag,ordinal)]?
      | throw "unobserved field requirement"
    let some site := ops.find? (·.template == tag) | throw "unknown requirement"
    unless site.message == msg.isSome do throw "wrong witness arity"
    let producer := use.source
    let some exprNode := (producer.file.src.nodes use.hole)[0]? | throw "missing selector"
    let some expected := producer.types[exprNode]?.bind (fieldEvidence w)
      | throw "unchecked selector"
    unless expected.subject.subst use.arguments == .param 0 && expected.traits == site.requirement.traits &&
        expected.copy == site.requirement.copy && expected.discard == site.requirement.discard do throw "field witness target mismatch"
    result := result.push (⟨use.receiver,witness⟩ : Projection)
  return (log,result)

end Reference.MacroFields

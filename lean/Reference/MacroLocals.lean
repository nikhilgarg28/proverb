import Reference.MacroQuotes
import Reference.MacroBindings
import Reference.Resolve

/-! Local identity projection of checked quote placement. A template is
visited once to record the order of declarations and reads. Each placement
has its own ordinary locals. Statement fragments share only active handles.
The trace deliberately omits field evidence and proof terms. -/
namespace Reference.MacroLocals
open Reference.Types Reference.MacroQuotes Reference.Place.Bindings
open Proverb.CoreSpec.TreeRun

inductive Role where
  | param | result | gives | output | binding | read
  deriving BEq, Repr

structure Event where
  role : Role
  destination : Nat
  deriving BEq, Repr

inductive Source where
  | local (decl : Nat)
  | handle (slot : Nat) (ty : Ty) (receiver : Bool := false)
  deriving Inhabited

inductive Action where
  | use (role : Role) (source : Source)
  | fragment (slot : Nat)
  | select (hole slot : Nat)
  | enter | leave
  | left | right | binary (op : String)
  deriving Inhabited

structure Plan where
  source : Checked
  arity : Nat
  generics : Nat
  actions : Array Action

/-- The entry's type arguments occupy the last fixed input slots.
Forwarding constructors refer to those slots, possibly through other calls. -/
structure Arguments where
  first : Nat
  count : Nat
  projections : Std.HashMap Nat (Nat × Nat)

structure Plans where
  quotes : Std.HashMap Nat Plan
  arguments : Option Arguments

private structure Builder where
  actions : Array Action := #[]
  /-- The method contract reads its parameter handles by declaration
  identity. These references have no separate erased operands. -/
  parameters : Std.HashMap Nat Source := {}

private abbrev Build := StateT Builder (Except String)

private def emit (a : Action) : Build Unit :=
  modify fun b => { b with actions := b.actions.push a }

private def captured (tf : TFile) (hole : Nat) : Option Nat := do
  let op ← tf.src.child hole "PathExpr"
  let token ← (pathToks tf.src op).back?
  let .loc decl _ ← tf.names[token]? | none
  return decl

private def splice (c : Checked)
    (l : Layout) (n : Nat) (role : Role) (receiver := false) : Build Unit := do
  let tf := c.file
  if let some (_,slot) := l.selectors.find? (·.1 == n) then
    emit (.select n slot)
    return
  if l.contracts.contains n then
    let some d := captured tf n | throw "computed contract operand"
    let some src := (← get).parameters[d]? | throw "unknown contract parameter"
    emit (.use .read src)
    return
  let some i := l.inputs.findIdx? (· == .splice n) | throw "missing splice"
  let some op := (tf.src.nodes n)[0]? | throw "empty splice"
  let some t := c.types[op]? | throw "missing splice type"
  if role == .read && c.statements == some t then
    emit (.fragment i)
    return
  let .adt key [index] := t | throw "expected a variable"
  unless c.varKey == some key do throw "expected a variable handle"
  let hidden := match index with | .adt k [] => c.opaqueKey == some k | _ => false
  let ty := if hidden then Ty.proof else index
  if hidden && c.types[n]? != some .proof then throw "missing proof context"
  let src := Source.handle i ty receiver
  if role == .param then
    if let some d := captured tf n then
      if (← get).parameters.contains d then throw "duplicate parameter handle"
      modify fun b => { b with parameters := b.parameters.insert d src }
  emit (.use role src)

private partial def visit (c : Checked)
    (l : Layout) (n : Nat) : Build Unit := do
  let tf := c.file
  let f := tf.src
  let children := f.nodes n
  let walk := visit c l
  match f.kind n with
  | "Splice" => splice c l n .read
  | "BinExpr" =>
    let #[lhs,rhs] := children | throw "expected two binary operands"
    emit .left
    walk lhs
    emit .right
    walk rhs
    emit (.binary (String.join (((f.children n).toList.filter f.isToken).map f.text)))
  | "FieldExpr" =>
    let #[base, field] := children | do
      for child in children do walk child
      return
    let start := (← get).actions.size
    walk base
    if f.kind field == "Splice" then
      let actions := (← get).actions
      unless actions.size == start+1 do throw "compound field receiver"
      let some (.use .read _) := actions.back? | throw "expected a local field receiver"
    walk field
  | "PathExpr" =>
    if let some tok := (pathToks f n).back? then
      if let some (.loc d _) := tf.names[tok]? then emit (.use .read (.local d))
  | "Params" | "NamedRet" =>
    let r := if f.kind n == "Params" then Role.param else .result
    for p in children do
      if let some h := f.child p "Splice" then
        splice c l h r (f.kind p == "SelfParam")
      else
        let some tok := f.child p "Ident" <|> f.child p "SelfLower" | throw "unnamed parameter"
        emit (.use r (.local tok))
  | "Gives" =>
    for c in children do
      if f.kind c == "ContractItem" then
        emit (.use .gives (.local ((f.child c "Ident").getD c)))
        walk c
  | "LetStmt" =>
    let some pat := f.child n "IdentPat" | throw "unsupported binding pattern"
    for c in children do
      unless c == pat || f.kind c == "PermBinds" do walk c
    if let some outputs := f.child n "PermBinds" then
      for (_,d,_) in Resolve.permBindNames f outputs do emit (.use .output (.local d))
    if let some hole := f.child pat "Splice" then splice c l hole .binding
    else
      let some tok := f.child pat "Ident" | throw "missing local"
      emit (.use .binding (.local tok))
  | "Block" =>
    if f.has n "LBrace" then emit .enter
    for c in children do walk c
    if f.has n "LBrace" then emit .leave
  | "Needs" | "ClosureExpr" | "MatchExpr" | "ForExpr" | "LetExpr" | "TemplateExpr" =>
    throw "unsupported binder in local projection"
  | _ => for c in children do walk c

/-- Keep variable types relative to their source until placement. Gaps in the
constructor table belong to operations such as type argument forwarding,
which must never be interpreted as templates. -/
def linkPlans (sources : Array (Nat × Checked)) (args : Option Arguments := none) :
    Except String Plans := do
  let mut out : Std.HashMap Nat Plan := {}
  for (base,source) in sources do
    for (l,i) in source.layouts.zipIdx do
      if out.contains (base+i) then throw "duplicate template"
      let some code := (source.file.src.nodes l.node)[0]? | throw "empty template"
      let (_, b) ← (visit source l code).run {}
      let generics := l.inputs.findIdx (fun input => !(input matches .generic _))
      out := out.insert (base+i) ⟨source,l.inputs.size,generics,b.actions⟩
  return ⟨out,args⟩

def plans (source : Checked) : Except String Plans := linkPlans #[(0,source)]

structure Ops where
  base : Nat
  empty : Nat
  append : Nat
  receiver : Option Nat

structure Selection where
  source : Checked
  arguments : Array Ty
  hole : Nat
  receiver : Nat
  witness : Val

/-- Postorder operator trace. Each operand covers a half-open range in
the placed event stream, including reads supplied by nested fragments.
Local identities alone cannot distinguish e.g. a conjunction from a disjunction. -/
structure Binary where
  op : String
  start : Nat
  middle : Nat
  stop : Nat
  deriving BEq, Repr

structure Trace where
  scope : Scope := { next := 0 }
  types : Array Ty := #[]
  events : Array Event := #[]
  binaries : Array Binary := #[]
  selections : Array Selection := #[]
  deriving Inhabited

private def handle (ops : Ops) : Val → Except String Handle
  | .binder id label => pure ⟨id+1,label,none,false⟩
  | .made c xs => if some c == ops.receiver && xs.isEmpty then pure ⟨0,"self",none,true⟩
                  else throw "expected variable"
  | _ => throw "expected variable"

private partial def argument (a : Arguments) (base : Nat) (v : Val) : Except String Ty := do
  let .made tag parts := v | throw "expected a type argument"
  if tag < base then
    unless parts.isEmpty && a.first ≤ tag && tag < a.first+a.count do
      throw "expected an entry type argument"
    return .param (tag-a.first)
  let some (arity,index) := a.projections[tag-base]? | throw "unknown type projection"
  unless parts.size == arity do throw "wrong type projection arity"
  let some selected := parts[index]? | throw "invalid type projection"
  argument a base selected

partial def place (ops : Ops) (ps : Plans) (v : Val) (st : Trace := {}) :
    Except String Trace := do
  let .made ctor parts := v | throw "expected fragment"
  if ctor == ops.empty && parts.isEmpty then return st
  if ctor == ops.append then
    let #[a,b] := parts | throw "invalid append"
    return ← place ops ps b (← place ops ps a st)
  if ctor < ops.base then throw "unexpected input"
  let some plan := ps.quotes[ctor-ops.base]? | throw "unknown template"
  unless parts.size == plan.arity do throw "wrong arity"
  let args ← match ps.arguments with
    | some a => (parts.extract 0 plan.generics).mapM (argument a ops.base)
    | none => pure ((Array.range plan.generics).map Ty.param)
  let mut st := st
  let mut locals : Std.HashMap Nat Nat := {}
  let mut saved := []
  let mut operands : List (Nat × Option Nat) := []
  for a in plan.actions do
    match a with
    | .left => operands := (st.events.size,none) :: operands
    | .right =>
      let (start,none) :: rest := operands | throw "missing left operand"
      operands := (start,some st.events.size) :: rest
    | .binary op =>
      let (start,some middle) :: rest := operands | throw "missing right operand"
      operands := rest
      st := { st with binaries := st.binaries.push ⟨op,start,middle,st.events.size⟩ }
    | .enter => saved := (st.scope,locals) :: saved
    | .leave =>
      let (outer,env) :: rest := saved | throw "unmatched scope"
      saved := rest
      locals := env
      st := { st with scope := leave outer st.scope }
    | .select hole slot =>
      let some part := parts[slot]? | throw "missing field witness"
      let some ⟨.read,receiver⟩ := st.events.back? | throw "expected field receiver"
      st := { st with selections := st.selections.push ⟨plan.source,args,hole,receiver,part⟩ }
    | .fragment slot =>
      let some part := parts[slot]? | throw "missing fragment"
      st ← place ops ps part st
    | .use role src =>
      let mut dst := st.scope.next
      match src with
      | .local d =>
        if role == .read then
          let some i := locals[d]? | throw "local outside scope"
          dst := i
        else
          locals := locals.insert d dst
          st := { st with scope.next := dst+1 }
      | .handle slot sourceTy receiver =>
        let actual := sourceTy.subst args
        if unclearTy actual then throw "unresolved variable type"
        let ty := st.types.findIdx (· == actual)
        if ty == st.types.size then st := { st with types := st.types.push actual }
        let some part := parts[slot]? | throw "missing variable"
        let h ← handle ops part
        if role == .read then
          dst ← (Place.Bindings.resolve st.scope h ty).mapError reprStr
        else
          let scope ← (bind st.scope h ty receiver).mapError reprStr
          st := { st with scope }
      st := { st with events := st.events.push ⟨role,dst⟩ }
  unless operands.isEmpty do throw "unfinished binary expression"
  unless saved.isEmpty do throw "unclosed scope"
  return st

end Reference.MacroLocals

import Reference.Finish

/-! Pure free definitions in one module. A body contains parameter slots,
never source names. Substitution inserts an argument unchanged, even when
the caller and callee use the same slot numbers. -/
namespace Reference.Shared.LogicFunctions

inductive Scalar where
  | bool | nat
  deriving DecidableEq, Repr

inductive Value where
  | slot (index : Nat)
  | boolean (b : Bool)
  | numeral (n : Nat)
  | call (name : String) (args : List Value)
  deriving BEq, Repr

def Value.instantiate (args : List Value) : Value → Option Value
  | .slot i => args[i]?
  | .boolean b => some (.boolean b)
  | .numeral n => some (.numeral n)
  | .call name xs => do
    return .call name (← xs.mapM fun x => x.instantiate args)

structure Definition where
  name : String
  params : List Scalar
  result : Scalar
  body : Value
  deriving BEq, Repr

structure Equation where
  definition : Definition
  args : List Value
  rhs : Value
  deriving BEq, Repr

structure Term where
  sort : Scalar
  value : Value
  readings : List Value
  dependencies : List Equation := []
  deriving Repr

structure Context where
  owner : String
  params : List (String × Scalar)
  earlier : List Definition

-- spec: logic.fn.total
-- The fragment has no match, measure or inductive proof parameters.
def checkTotal (ctx : Context) (name : String) : Build Unit :=
  .test (.at .typing ctx.owner "logic.fn.total") (name != ctx.owner)

-- spec: logic.unfold.checked
def resolve (ctx : Context) (name : String) (opening : Bool) : Build Definition := do
  let site := Node.at .typing ctx.owner "logic.unfold.checked"
  if opening && name == ctx.owner then return ← .reject site
  checkTotal ctx name
  let some d := ctx.earlier.find? (·.name == name)
    | -- A checked proof declaration has no scalar definition.
      return ← .reject (.at .typing ctx.owner "logic.fn")
  if opening then .act site d else pure d

-- spec: logic.unfold.scope
-- Each written opening can independently stand for its call or one
-- instantiated body. Bound the product before constructing it.
def readingLimit : Nat := 64

def choices (ctx : Context) (args : List Term) : Build (List (List Value)) := do
  let mut rows := [[]]
  for arg in args.reverse do
    if rows.length * arg.readings.length > readingLimit then
      return ← .blocked (.at .typing ctx.owner "logic.unfold.scope") "written unfolding reading limit"
    rows := arg.readings.flatMap fun v => rows.map (v :: ·)
  return rows

def agrees (a b : Term) : Bool :=
  a.sort == b.sort && a.readings.any (fun x => b.readings.contains x)

-- spec: logic.unfold.application
def application (ctx : Context) (name : String) (args : List Term) (opening : Bool) :
    Build Term := do
  let d ← resolve ctx name opening
  let site := Node.at .typing ctx.owner (if opening then "logic.unfold.application" else "logic.fn")
  Build.test site (args.map Term.sort == d.params)
  let values := args.map Term.value
  let combinations ← choices ctx args
  let calls := combinations.map (Value.call name)
  let deps := args.flatMap Term.dependencies
  unless opening do return ⟨d.result, .call name values, calls, deps⟩
  let instantiate := fun xs => match d.body.instantiate xs with
    | some v => (pure v : Build Value)
    | none => .invalidCandidate site "callee body has an unbound slot"
  let rhs ← instantiate values
  let readings := (calls ++ (← combinations.mapM instantiate)).eraseDups
  if readings.length > readingLimit then
    return ← .blocked (.at .typing ctx.owner "logic.unfold.scope") "written unfolding reading limit"
  return ⟨d.result, rhs, readings, deps ++ [⟨d, values, rhs⟩]⟩

inductive Expr where
  | var (name : String)
  | boolean (b : Bool)
  | numeral (n : Nat)
  | call (name : String) (args : List Expr) (opening : Bool)
  | unfoldVariable (name : String)
  deriving Repr

def infer (ctx : Context) : Expr → Build Term
  | .var name => do
    let i := ctx.params.findIdx (·.1 == name)
    let some (_, ty) := ctx.params[i]?
      | return ← .reject (atType ctx.owner "mod.names.lookup")
    return ⟨ty, .slot i, [.slot i], []⟩
  | .boolean b => pure ⟨.bool, .boolean b, [.boolean b], []⟩
  | .numeral n => pure ⟨.nat, .numeral n, [.numeral n], []⟩
  | .unfoldVariable name => do
    unless ctx.params.any (·.1 == name) do
      return ← .reject (atType ctx.owner "mod.names.lookup")
    .reject (.at .typing ctx.owner "logic.unfold.application")
  | .call name xs opening => do
    application ctx name (← xs.attach.mapM fun ⟨x, _⟩ => infer ctx x) opening

inductive Body where
  | compute (result : Scalar) (body : Expr)
  | equalityHole (lhs rhs : Expr)
  | prove (lhs rhs proofLhs proofRhs : Expr)
  deriving Repr

structure Decl where
  name : String
  params : List (String × Scalar)
  body : Body
  deriving Repr

structure Checked where
  definitions : List Definition := []
  dependencies : List (String × List Equation) := []
  deriving Repr

def equalityHole (ctx : Context) (lhs rhs : Term) : Build Unit :=
  .test (.at .typing ctx.owner "logic.unfold.scope") (agrees lhs rhs)

-- spec: logic.fn
def checkDecl (prev : Checked) (d : Decl) : Build Checked := do
  let ctx : Context := ⟨d.name, d.params, prev.definitions⟩
  let site := Node.at .typing d.name "logic.fn"
  match d.body with
  | .compute result body =>
    let t ← infer ctx body
    Build.test site (t.sort == result)
    let defn := Definition.mk d.name (d.params.map Prod.snd) result t.value
    return ⟨defn :: prev.definitions, (d.name, t.dependencies) :: prev.dependencies⟩
  | .equalityHole lhs rhs =>
    let l ← infer ctx lhs
    let r ← infer ctx rhs
    equalityHole ctx l r
    return ⟨prev.definitions, (d.name, l.dependencies ++ r.dependencies) :: prev.dependencies⟩
  | .prove lhs rhs proofLhs proofRhs =>
    let l ← infer ctx lhs
    let r ← infer ctx rhs
    let a ← infer ctx proofLhs
    let b ← infer ctx proofRhs
    equalityHole ctx a b
    -- spec: logic.unfold.open
    Build.test (.at .typing ctx.owner "logic.unfold.open")
      (agrees l a && agrees r b)
    let deps := [l, r, a, b].flatMap Term.dependencies
    return ⟨prev.definitions, (d.name, deps) :: prev.dependencies⟩

-- spec: logic.unfold.dependencies
-- Replay against the current definitions. An equation tied to an old body
-- is stale even when this particular instantiation still has the same RHS.
def Equation.valid (defs : List Definition) (eq : Equation) : Bool :=
  defs.find? (·.name == eq.definition.name) == some eq.definition &&
    eq.args.length == eq.definition.params.length &&
    eq.definition.body.instantiate eq.args == some eq.rhs

def Checked.validDependencies (c : Checked) : Bool :=
  c.dependencies.all fun (_, eqs) => eqs.all (Equation.valid c.definitions)

-- Only the names of headers enter the shared declaration check. Scalar
-- types and proof results remain in the original declarations.
def signatures (decls : List Decl) : World :=
  {functions := decls.map fun d =>
    (d.name, {params := d.params.map fun (x,_) => (x,.val,.unit)})}

def Expr.calls : Expr → List String
  | .call name xs _ => name :: xs.flatMap Expr.calls
  | _ => []

def Decl.calls (d : Decl) : List String :=
  match d.body with
  | .compute _ e => e.calls
  | .equalityHole l r => l.calls ++ r.calls
  | .prove l r a b => l.calls ++ r.calls ++ a.calls ++ b.calls

def ordered (decls : List Decl) : Build Checked := do
  let world := signatures decls
  typeCheck "declarations" {node := .declarations, world} ["distinct declarations"] [modNamesCollision]
  for d in decls do
    for name in d.calls do
      Build.test (atType d.name "mod.names.lookup") ((world.functions.lookup name).isSome)
      Build.test (atType d.name "logic.fn") ((d.params.lookup name).isNone)
  let mut pending := decls
  let mut checked : Checked := {}
  for _ in [:decls.length] do
    -- Let direct self-references reach checkTotal or logic.unfold.checked.
    let some next := pending.find? (fun d => d.calls.all fun name =>
        name == d.name || (checked.dependencies.lookup name).isSome)
      | return ← .reject (atType "declarations" "logic.fn.total")
    checked ← checkDecl checked next
    pending := pending.filter (·.name != next.name)
  return checked

def check (decls : List Decl) : Build Checked := do
  let c ← ordered decls
  let site := Node.at .lower "logic functions" "logic.unfold.dependencies"
  unless c.validDependencies do
    return ← .invalidCandidate site "stale opening equation"
  .act site c

end Reference.Shared.LogicFunctions

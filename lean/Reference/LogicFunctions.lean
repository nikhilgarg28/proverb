import Reference.Walk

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
  written : Value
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
    | return ← .blocked (.at .typing ctx.owner "logic.fn") "forward or unresolved logical call"
  if opening then .act site d else pure d

-- spec: logic.unfold.application
def application (ctx : Context) (name : String) (args : List Term) (opening : Bool) :
    Build Term := do
  let d ← resolve ctx name opening
  let site := Node.at .typing ctx.owner (if opening then "logic.unfold.application" else "logic.fn")
  Build.test site (args.map Term.sort == d.params)
  let values := args.map Term.value
  let written := Value.call name (args.map Term.written)
  let deps := args.flatMap Term.dependencies
  unless opening do return ⟨d.result, .call name values, written, deps⟩
  let some rhs := d.body.instantiate values
    | return ← .invalidCandidate site "callee body has an unbound slot"
  return ⟨d.result, rhs, written, deps ++ [⟨d, values, rhs⟩]⟩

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
      | return ← .blocked (.at .typing ctx.owner "logic.fn") "non-parameter name"
    return ⟨ty, .slot i, .slot i, []⟩
  | .boolean b => pure ⟨.bool, .boolean b, .boolean b, []⟩
  | .numeral n => pure ⟨.nat, .numeral n, .numeral n, []⟩
  | .unfoldVariable name => do
    unless ctx.params.any (·.1 == name) do
      return ← .blocked (.at .typing ctx.owner "logic.unfold.application") "unresolved name"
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

-- spec: logic.unfold.scope
-- A written opening identifies a call with its instantiated body.
-- Neither comparison consults any closed definition on its own.
def equalityHole (ctx : Context) (lhs rhs : Term) : Build Unit :=
  .test (.at .typing ctx.owner "logic.unfold.scope")
    (lhs.sort == rhs.sort && (lhs.written == rhs.written || lhs.value == rhs.value))

-- spec: logic.fn
def checkDecl (prev : Checked) (d : Decl) : Build Checked := do
  let ctx : Context := ⟨d.name, d.params, prev.definitions⟩
  let site := Node.at .typing d.name "logic.fn"
  let names := d.params.map Prod.fst
  unless names.Nodup && !names.contains d.name &&
      !(prev.dependencies.any (·.1 == d.name)) &&
      !(prev.dependencies.any fun p => names.contains p.1) do
    return ← .blocked site "duplicate or shadowed logical declaration"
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
      (l.sort == a.sort && r.sort == b.sort &&
       (l.value == a.value || l.written == a.written) &&
       (r.value == b.value || r.written == b.written))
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

def check (decls : List Decl) : Build Checked := do
  let c ← decls.foldlM checkDecl {}
  let site := Node.at .lower "logic functions" "logic.unfold.dependencies"
  unless c.validDependencies do
    return ← .invalidCandidate site "stale opening equation"
  .act site c

end Reference.Shared.LogicFunctions

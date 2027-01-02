import Reference.Finish

/-! Pure free definitions in one module. A body contains parameter slots,
never source names. Substitution inserts an argument unchanged, even when
the caller and callee use the same slot numbers. -/
namespace Reference.Shared.LogicFunctions

inductive Scalar where
  | bool | nat | named (name : String)
  deriving DecidableEq, Repr

inductive Value where
  | slot (index : Nat)
  | boolean (b : Bool)
  | numeral (n : Nat)
  | ctor (name : String) (args : List Value)
  | field (src : Value) (variant : String) (index : Nat)
  | cases (src : Value) (tags : List String) (arms : List Value)
  | call (name : String) (args : List Value)
  deriving BEq, Repr

def Value.tag : Value → Option String
  | .boolean b => some (toString b)
  | .ctor k _ => some k
  | _ => none

def Value.select (src : Value) (variant : String) (index : Nat) : Value :=
  match src with
  | .ctor k xs => if k == variant then xs[index]?.getD (.field src k index) else .field src variant index
  | _ => .field src variant index

-- spec: logic.hole.fact
-- A suspended match is data. Never search its alternatives for a proof.
def Value.choose (src : Value) (tags : List String) (arms : List Value) : Value :=
  let stuck := Value.cases src tags arms
  match src.tag with
  | none => stuck
  | some k => (arms[tags.idxOf k]?).getD stuck

def Value.instantiate (args : List Value) : Value → Option Value
  | .slot i => args[i]?
  | .boolean b => some (.boolean b)
  | .numeral n => some (.numeral n)
  | .ctor k xs => do return .ctor k (← xs.mapM fun x => x.instantiate args)
  | .field src k i => do return (← src.instantiate args).select k i
  | .cases src tags arms => do
    return (← src.instantiate args).choose tags (← arms.mapM fun x => x.instantiate args)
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

abbrev Variants := List (String × List Scalar)
abbrev Enums := List (String × Variants)

structure Context where
  owner : String
  params : List (String × Scalar)
  earlier : List Definition
  enums : Enums := []
  locals : List (String × Scalar × Value) := []
  recursiveResult : Option Scalar := none

-- spec: logic.unfold.checked
def resolve (ctx : Context) (name : String) (opening : Bool) : Build Definition := do
  let site := Node.at .typing ctx.owner "logic.unfold.checked"
  if opening && name == ctx.owner then return ← .reject site
  if (ctx.locals.lookup name).isSome then return ← .reject (atType ctx.owner "logic.fn")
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
  let site := Node.at .typing ctx.owner (if opening then "logic.unfold.application" else "logic.fn")
  let values := args.map Term.value
  let combinations ← choices ctx args
  let calls := combinations.map (Value.call name)
  let deps := args.flatMap Term.dependencies
  -- Inside the definition a recursive call has a signature but no equation.
  if name == ctx.owner && !opening then
    let some result := ctx.recursiveResult | return ← .reject (atType name "logic.fn.total")
    Build.test site ((ctx.locals.lookup name).isNone && args.map Term.sort == ctx.params.map Prod.snd)
    return ⟨result, .call name values, calls, deps⟩
  let d ← resolve ctx name opening
  Build.test site (args.map Term.sort == d.params)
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
  | add (lhs rhs : Expr)
  | call (name : String) (args : List Expr) (opening : Bool)
  | unfoldVariable (name : String)
  | ctor (typeName variant : String) (args : List Expr)
  | cases (isIf : Bool) (src : Expr) (patterns : List (String × List String)) (arms : List Expr)
  deriving Repr

-- spec: logic.fn.total
private inductive Change where
  | same | smaller | unknown
  deriving BEq

-- Keep the root of each pattern binding local to its arm. The ordinary
-- type check also requires the argument to have the parameter's type.
private def callRows (owner : String) (roots : List String)
    (parts : List (String × String)) : Expr → List (List Change)
  | .add lhs rhs => callRows owner roots parts lhs ++ callRows owner roots parts rhs
  | .call name xs opening =>
    let nested := xs.flatMap (callRows owner roots parts)
    if name != owner || opening then nested else
    let row := (roots.zip xs).map fun (root, arg) =>
      match arg with
      | .var x => if x == root then Change.same else
          if parts.lookup x == some root then .smaller else .unknown
      | _ => .unknown
    row :: nested
  | .ctor _ _ xs => xs.flatMap (callRows owner roots parts)
  | .cases _ src pats arms =>
    let root := match src with
      | .var x => if roots.contains x then some x else parts.lookup x
      | _ => none
    callRows owner roots parts src ++ (arms.attach.zip pats).flatMap fun (⟨arm, _⟩, _, names) =>
      let extra := root.toList.flatMap fun r => names.map fun x => (x, r)
      callRows owner roots (extra ++ parts) arm
  | _ => []

-- A safe column settles every row it shrinks. On all remaining rows
-- it is unchanged, so choosing it cannot rule out any later choice.
private def decreases (owner : String) (roots : List String) (body : Expr) : Bool := Id.run do
  let mut rows := callRows owner roots [] body
  for _ in roots do
    if rows.isEmpty then return true
    let some i := (List.range roots.length).find? (fun i =>
      rows.all (fun r => r[i]?.getD .unknown != .unknown) &&
      rows.any (fun r => r[i]? == some .smaller)) | return false
    rows := rows.filter fun r => r[i]? == some .same
  return rows.isEmpty

def variants (ctx : Context) : Scalar → Option Variants
  | .bool => some [("true", []), ("false", [])]
  | .named x => ctx.enums.lookup x
  | .nat => none

def infer (ctx : Context) : Expr → Build Term
  | .var name => do
    if let some (ty, v) := ctx.locals.lookup name then return ⟨ty, v, [v], []⟩
    let i := ctx.params.findIdx (·.1 == name)
    let some (_, ty) := ctx.params[i]?
      | return ← .reject (atType ctx.owner "mod.names.lookup")
    return ⟨ty, .slot i, [.slot i], []⟩
  | .boolean b => pure ⟨.bool, .boolean b, [.boolean b], []⟩
  | .numeral n => pure ⟨.nat, .numeral n, [.numeral n], []⟩
  | .add lhs rhs => do
    -- Keep addition opaque. The recursion check needs the calls in both
    -- operands, and opening the definition must retain the surrounding sum.
    let args := [← infer ctx lhs, ← infer ctx rhs]
    Build.test (atType ctx.owner "logic.fn") (args.all (·.sort == .nat))
    let add := Value.call "Nat.add"
    return ⟨.nat, add (args.map Term.value), (← choices ctx args).map add,
            args.flatMap Term.dependencies⟩
  | .unfoldVariable name => do
    unless ctx.params.any (·.1 == name) do
      return ← .reject (atType ctx.owner "mod.names.lookup")
    .reject (.at .typing ctx.owner "logic.unfold.application")
  | .call name xs opening => do
    application ctx name (← xs.attach.mapM fun ⟨x, _⟩ => infer ctx x) opening

  | .ctor typeName variant xs => do
    let some fields := (ctx.enums.lookup typeName).bind (·.lookup variant)
      | return ← .reject (atType ctx.owner "mod.names.lookup")
    let args ← xs.attach.mapM fun ⟨x, _⟩ => infer ctx x
    Build.test (atType ctx.owner "logic.fn") (args.map Term.sort == fields)
    let make := Value.ctor variant
    return ⟨.named typeName, make (args.map Term.value), (← choices ctx args).map make,
            args.flatMap Term.dependencies⟩
  | .cases isIf src patterns arms => do
    let subject ← infer ctx src
    -- spec: logic.if
    if isIf then Build.test (atType ctx.owner "logic.if") (subject.sort == .bool)
    -- spec: logic.match.refine
    let site := atType ctx.owner "logic.match.refine"
    let some vs := variants ctx subject.sort | return ← .reject site
    let tags := patterns.map Prod.fst
    Build.test site (tags.length == vs.length && tags.Nodup && patterns.length == arms.length)
    let mut results := #[]
    for (⟨arm, _⟩, (k, names)) in arms.attach.zip patterns do
      let some fields := vs.lookup k | return ← .reject site
      Build.test site (fields.length == names.length && names.Nodup)
      if names.any (fun x => (ctx.params.lookup x).isSome || (ctx.locals.lookup x).isSome) then
        return ← .blocked site "shadowed pattern name"
      let locals := (names.zip fields).zipIdx.map fun ((x,t),i) =>
        (x,t,subject.value.select k i)
      -- Arm facts do not escape into the finished term (logic.hole.equal).
      let branch ← infer {ctx with locals := locals ++ ctx.locals} arm
      results := results.push (k, branch)
    -- Compare suspended matches in declaration order, independent of source order.
    let tags := vs.map Prod.fst
    let ts ← tags.mapM fun k => do
      let some t := results.toList.lookup k | return ← .reject site
      return t
    let first :: _ := ts | return ← .blocked site "empty logical match"
    Build.test site (ts.all (·.sort == first.sort))
    let readings := (← choices ctx (subject :: ts)).filterMap fun
      | s :: bs => some (s.choose tags bs)
      | [] => none
    return ⟨first.sort, subject.value.choose tags (ts.map Term.value), readings,
      subject.dependencies ++ ts.flatMap Term.dependencies⟩

inductive Body where
  | variants (entries : Variants)
  | measure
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
def checkDecl (enums : Enums) (prev : Checked) (d : Decl) : Build Checked := do
  let ctx : Context := {owner := d.name, params := d.params, earlier := prev.definitions, enums}
  let site := Node.at .typing d.name "logic.fn"
  match d.body with
  | .compute result body =>
    -- spec: logic.fn.total.nested
    let smaller := decreases d.name (d.params.map Prod.fst) body
    let t ← infer {ctx with recursiveResult := if smaller then some result else none} body
    Build.test site (t.sort == result)
    let defn := Definition.mk d.name (d.params.map Prod.snd) result t.value
    return ⟨defn :: prev.definitions, (d.name, t.dependencies) :: prev.dependencies⟩
  | .variants _ => return prev
  | .measure => .blocked (atType d.name "logic.fn.total") "declared decreases measure"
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
  | .add lhs rhs => lhs.calls ++ rhs.calls
  | .call name xs _ => name :: xs.flatMap Expr.calls
  | .ctor _ _ xs => xs.flatMap Expr.calls
  | .cases _ src _ arms => src.calls ++ arms.flatMap Expr.calls
  | _ => []

def Decl.calls (d : Decl) : List String :=
  match d.body with
  | .variants _ | .measure => []
  | .compute _ e => e.calls
  | .equalityHole l r => l.calls ++ r.calls
  | .prove l r a b => l.calls ++ r.calls ++ a.calls ++ b.calls

def ordered (decls : List Decl) : Build Checked := do
  let (types, functions) := decls.partition fun d => match d.body with
    | .variants _ => true
    | _ => false
  let world := signatures functions
  Build.test (atType "declarations" "mod.names.collision") (types.map Decl.name).Nodup
  typeCheck "declarations" {node := .declarations, world} ["distinct declarations"] [modNamesCollision]
  for d in decls do
    for name in d.calls do
      Build.test (atType d.name "mod.names.lookup") ((world.functions.lookup name).isSome)
      Build.test (atType d.name "logic.fn") ((d.params.lookup name).isNone)
  let enums : Enums := decls.filterMap fun d => match d.body with
    | .variants vs => some (d.name, vs)
    | _ => none
  for (name, vs) in enums do
    Build.test (atType name "mod.names.collision") (vs.map Prod.fst).Nodup
    for (_, fields) in vs do
      unless fields.all (fun t => t == .bool || t == .nat || t == .named name) do
        return ← .blocked (atType name "logic.fn") "other enum payload"
  for d in decls do
    let types := match d.body with
      | .compute result _ => result :: d.params.map Prod.snd
      | _ => d.params.map Prod.snd
    for t in types do
      if let .named x := t then
        Build.test (atType d.name "mod.names.lookup") ((enums.lookup x).isSome)
  let mut pending := functions
  let mut checked : Checked := {}
  for _ in [:functions.length] do
    -- Self-calls are checked in the body. A cycle between declarations cannot progress.
    let some next := pending.find? (fun d => d.calls.all fun name =>
        name == d.name || (checked.dependencies.lookup name).isSome)
      | return ← .reject (atType "declarations" "logic.fn.total")
    checked ← checkDecl enums checked next
    pending := pending.filter (·.name != next.name)
  return checked

def check (decls : List Decl) : Build Checked := do
  let c ← ordered decls
  let site := Node.at .lower "logic functions" "logic.unfold.dependencies"
  unless c.validDependencies do
    return ← .invalidCandidate site "stale opening equation"
  .act site c

end Reference.Shared.LogicFunctions

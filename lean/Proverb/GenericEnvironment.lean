import Proverb.GenericTermination

namespace Proverb.Generics

structure QueryContext where
  parameters : List TypeParameter := []
  bounds : List TraitApplication := []
  equalities : List (Ty × Ty) := []
  rewrites : List (Term × Term) := []
  deriving BEq, Inhabited

structure Scope extends QueryContext where
  /-- Defensive exact-query cycle detection across normalization/evidence/class
  calls. Static graph validation remains the acceptance criterion. -/
  classQueries : List (Ty × QueryContext) := []
  evidenceQueries : List (TraitApplication × QueryContext) := []
  deriving Inhabited

structure Classes where
  copy : Bool := false
  discard : Bool := false
  plain : Bool := false
  deriving BEq, Inhabited

private def atomicClasses : Classes := {copy := true,discard := true,plain := true}

def applicationEqual (s : Scope) (a b : TraitApplication) : Bool :=
  a.name == b.name && a.receiver == b.receiver && a.types == b.types &&
    a.indices.map (rewriteIndex s.rewrites) == b.indices.map (rewriteIndex s.rewrites)

/-- Supertrait evidence follows declarations, not implementations guessed from
the desired result. Declaration validation precedes this finite expansion. -/
private partial def directBoundEvidence (p : Program) (s : Scope) (goal : TraitApplication)
    (pending : List TraitApplication) (seen : List TraitApplication := []) : Bool :=
  match pending with
  | [] => false
  | b :: rest =>
    if applicationEqual s b goal then true
    else if seen.contains b then directBoundEvidence p s goal rest seen
    else
      let more := match p.traits.find? (·.name == b.name) with
        | none => []
        | some d => d.bounds.map (substApplication
            (("Self",b.receiver)::((d.parameters.map (·.name)).zip b.types))
            (d.indices.zip b.indices))
      directBoundEvidence p s goal (rest ++ more) (b::seen)

/-- Finite declared/supertrait candidates. Associated outputs are not enumerated. -/
partial def declaredCandidates (p : Program) (pending : List TraitApplication)
    (seen : List TraitApplication := []) : List TraitApplication :=
  match pending with
  | [] => seen
  | b :: rest =>
    if seen.contains b then declaredCandidates p rest seen else
      let more := match p.traits.find? (·.name == b.name) with
        | none => []
        | some d => d.bounds.map (substApplication
            (("Self",b.receiver)::((d.parameters.map (·.name)).zip b.types))
            (d.indices.zip b.indices))
      declaredCandidates p (rest ++ more) (b :: seen)

/-- Only projections already present in the goal contribute associated
promises. Each parent is smaller syntax; no Out::Out closure is enumerated. -/
private partial def associatedCandidates (p : Program) (goal : TraitApplication) :
    List (TraitApplication × List TraitApplication) := Id.run do
  let rec projected : Ty → List Ty
    | t@(.assoc _ receiver args _ _ _) => t :: (projected receiver ++ args.flatMap projected)
    | .apply _ args _ => args.flatMap projected
    | .ptr t | .array t _ | .slice t => projected t
    | .fnPtr ps r => projected r ++ ps.flatMap (fun (_,t) => projected t)
    | .externFn ps r => projected r ++ ps.flatMap (fun (_,t) => projected t)
    | _ => []
  let mut out := []
  for t in (goal.receiver :: goal.types).flatMap projected do
    let .assoc name receiver args indices member own := t | continue
    let some tr := p.traits.find? (·.name == name) | continue
    let some assoc := tr.associated.find? (·.name == member) | continue
    if args.length != tr.parameters.length || indices.length != tr.indices.length ||
        own.length != assoc.indices.length then continue
    let ts := ("Self",receiver) :: ((tr.parameters.map (·.name)).zip args)
    let ls := assoc.indices.zip own ++ tr.indices.zip indices
    out := out ++ [({name,receiver,types := args,indices},assoc.bounds.map (substApplication ts ls))]
  return out

partial def boundEvidence (p : Program) (s : Scope) (goal : TraitApplication) : Bool := Id.run do
  if directBoundEvidence p s goal s.bounds then return true
  for (parent,promises) in associatedCandidates p goal do
    if directBoundEvidence p s goal promises && boundEvidence p s parent then return true
  return false

inductive Evidence where
  | bound
  | implementation (selection : Selection)
  deriving Inhabited

/-- What a claim to memory says of itself. -/
structure Claimed where
  /-- the types that its state names, or `none` where it doesn't say -/
  names : Option Ty := none
  shared : Bool := true
  opened : Bool := true
  /-- its Corp vouches for it (`corp.send`) -/
  vouched : Bool := false
  deriving Inhabited

private partial def isOpen : Ty → Bool
  | .param _ => true
  | .assoc _ r ts _ _ _ => isOpen r || ts.any isOpen
  | .apply _ ts _ => ts.any isOpen
  | .ptr t | .array t _ | .slice t => isOpen t
  | .fnPtr ps r => isOpen r || ps.any (isOpen ·.2)
  | .externFn ps r => isOpen r || ps.any (fun (_,t) => isOpen t)
  | _ => false

def _root_.Proverb.GenericStructDecl.isClaim (d : GenericStructDecl) : Bool :=
  d.right == .state || d.right == .stake

abbrev ReachTable := List (String × Reached)

/-- How many nodes an associated type in the table may have, and how many of
them a declaration may reach. A declaration that goes past this, because it
names itself with arguments that grow, counts as one that reaches `OneThread`. -/
def reachLimit : Nat := 64

partial def nodes : Ty → Nat
  | .assoc _ r ts _ _ _ => 1 + nodes r + (ts.map nodes).sum
  | .apply _ ts _ => 1 + (ts.map nodes).sum
  | .ptr t | .array t _ | .slice t => 1 + nodes t
  | .fnPtr ps r => 1 + nodes r + (ps.map (nodes ·.2)).sum
  | .externFn ps r => 1 + nodes r + (ps.map (nodes ·.2)).sum
  | _ => 1

mutual
/-- Normalization does not infer an implementation from an associated result.
The complete graph is checked for size-change termination before this runs. -/
partial def normalize (p : Program) (s : Scope) (t : Ty) : Except String Ty := do
  if let some (_,u) := s.equalities.find? (fun (a,b) => a == t && a != b) then
    return ← normalize p {s with equalities := s.equalities.filter (fun (a,_) => a != t)} u
  match t with
  | .apply n ts is => return .apply n (← ts.mapM (normalize p s)) (is.map (rewriteIndex s.rewrites))
  | .assoc name receiver types indices member own =>
    let app : TraitApplication := {
      name
      receiver := ← normalize p s receiver
      types := ← types.mapM (normalize p s)
      indices := indices.map (rewriteIndex s.rewrites) }
    let own := own.map (rewriteIndex s.rewrites)
    let some traitDecl := p.traits.find? (·.name == name) | throw s!"unknown trait {name}"
    let some assoc := traitDecl.associated.find? (·.name == member) |
      throw s!"trait {name} has no associated type {member}"
    if own.length != assoc.indices.length then throw s!"{name}::{member}: wrong logical argument count"
    match ← evidence p s app with
    | .bound => return .assoc name app.receiver app.types app.indices member own
    | .implementation selected =>
      let some value := selected.implementation.associated.find? (·.name == member) |
        throw s!"{selected.implementation.name}: missing associated type {member}"
      let m := selected.substitution
      normalize p s (subst m.types (value.indices.zip own ++ m.indices) value.value)
  | .ptr u => return .ptr (← normalize p s u)
  | .array u n => return .array (← normalize p s u) n
  | .slice u => return .slice (← normalize p s u)
  | .fnPtr ps r =>
    let ps ← ps.mapM fun (m,u) => do return (m,← normalize p s u)
    return .fnPtr ps (← normalize p s r)
  | .externFn ps r =>
    let ps ← ps.mapM fun (m,u) => do return (m,← normalize p s u)
    return .externFn ps (← normalize p s r)
  | .indexed n is => return .indexed n (is.map (rewriteIndex s.rewrites))
  | .perm n i => return .perm n (rewriteIndex s.rewrites i)
  | _ => pure t

partial def evidence (p : Program) (s : Scope) (a : TraitApplication) : Except String Evidence := do
  if boundEvidence p s a then return .bound
  let query := (a,s.toQueryContext)
  if s.evidenceQueries.contains query then throw "a cyclic evidence query has no finite derivation"
  let s := {s with evidenceQueries := query :: s.evidenceQueries}
  let a := {a with receiver := ← normalize p s a.receiver, types := ← a.types.mapM (normalize p s)}
  if boundEvidence p s a then return .bound
  let mut candidates := s.bounds
  for (parent,promises) in associatedCandidates p a do
    if let .ok .bound := evidence p s parent then candidates := candidates ++ promises
  for b in declaredCandidates p candidates do
    if b.name != a.name || b.types.length != a.types.length then continue
    let normalized : Except String TraitApplication := do
      return {b with receiver := ← normalize p s b.receiver,types := ← b.types.mapM (normalize p s)}
    -- A circular candidate cannot prove itself; another independently available
    -- bound or implementation may still discharge the goal.
    if let .ok b := normalized then
      if applicationEqual s b a then return .bound
  if p.traits.any (fun d => d.name == a.name && d.typed) then return ← typedEvidence p s a
  let selected ← select p a
  let m := selected.substitution
  if !indexConstraints s.rewrites m then throw s!"{a.name}: logical indices do not agree"
  for parameter in selected.implementation.parameters do
    let some ty := m.types.lookup parameter.name |
      throw s!"{selected.implementation.name}: implementation parameter {parameter.name} is undetermined"
    if parameter.copy || parameter.discard then
      let c ← classes p s [] ty
      if parameter.copy && !c.copy then throw s!"{parameter.name}: Copy is required"
      if parameter.discard && !c.discard then throw s!"{parameter.name}: Discard is required"
    if let some table := p.reached then
      if parameter.send && !(← hasSend p table s ty) then throw s!"{parameter.name}: Send is required"
  for bound in selected.implementation.bounds do
    discard <| evidence p s (substApplication m.types m.indices bound)
  for (x,y) in selected.implementation.equalities do
    if (← normalize p s (subst m.types m.indices x)) !=
        (← normalize p s (subst m.types m.indices y)) then
      throw s!"{selected.implementation.name}: an associated equality is not established"
  pure (.implementation selected)

/-- `Typed` by the type's structure (`logic.typeid`): no logical indices, no
function type and no trait value, and every type it is made of `Typed` in
turn. A parameter has a key only by a bound, which was looked for already. -/
partial def typedEvidence (p : Program) (s : Scope) (a : TraitApplication) : Except String Evidence := do
  let indexed (n : String) := p.genericStructs.any (fun d => d.definition.name == n && !d.indices.isEmpty) ||
    p.genericEnums.any (fun d => d.definition.name == n && !d.indices.isEmpty)
  let parts ← match a.receiver with
    | .int _ | .sint _ | .targetInt .. | .char | .float _ | .bool | .str | .unit => pure []
    | .ptr t | .array t _ | .slice t => pure [t]
    | .named n | .apply n _ [] =>
      -- the logic's function type (the reference's name for it)
      if indexed n || n == "source arrow" then throw s!"{a.name}: {n} has no type key"
      pure (match a.receiver with | .apply _ ts _ => ts | _ => [])
    | .param n => throw s!"{a.name}: {n} is not known to have a type key"
    | _ => throw s!"{a.name}: the receiver has no type key"
  for t in parts do discard <| evidence p s {name := a.name, receiver := t}
  return .bound

partial def classes (p : Program) (s : Scope) (seen : List Ty) (t : Ty) : Except String Classes := do
  let query := (t,s.toQueryContext)
  if s.classQueries.contains query then throw "a cyclic class/associated-type query has no finite derivation"
  let s := {s with classQueries := query :: s.classQueries}
  let t ← normalize p s t
  if seen.contains t then throw "a recursive by-value type has no finite layout"
  let seen := t :: seen
  match t with
  | .param n =>
    let some d := s.parameters.find? (·.name == n) | throw s!"unbound type parameter {n}"
    return {copy := d.copy,discard := d.discard,plain := false}
  | .assoc name _ _ _ member _ =>
    let some tr := p.traits.find? (·.name == name) | throw s!"unknown trait {name}"
    let some a := tr.associated.find? (·.name == member) | throw s!"unknown associated type {member}"
    return {copy := a.copy,discard := a.discard,plain := false}
  | .int _ | .sint _ | .targetInt .. | .char | .float _ | .bool | .unit | .ptr _ | .fnPtr _ _ | .externFn _ _ => pure atomicClasses
  | .perm name _ => return {discard := !(p.perms.lookup name).getD true}
  | .array u _ => classes p s seen u
  | .slice _ | .str => return {}
  | .named n | .indexed n _ =>
    if let some d := p.struct? n then
      return {copy := d.copy,discard := d.plain,plain := d.plain}
    if let some d := p.enum? n then
      return {copy := d.copy,discard := d.plain,plain := d.plain}
    throw s!"unknown type {n}"
  | .apply n args indices =>
    if let some d := p.genericPermissions.find? (·.name == n) then
      if args.length != d.parameters.length || indices.length != d.indices.length then
        throw s!"{n}: wrong permission argument count"
      return {discard := d.discard}
    if let some d := p.genericStructs.find? (·.definition.name == n) then
      if args.length != d.parameters.length || indices.length != d.indices.length then
        throw s!"{n}: wrong generic argument count"
      let ts := (d.parameters.map (·.name)).zip args
      let ls := d.indices.zip indices
      let fields ← d.definition.fields.mapM fun (_,u) => classes p s seen (subst ts ls u)
      return {
        copy := d.definition.copy && fields.all (·.copy)
        discard := !d.definition.linear && (d.definition.drops || fields.all (·.discard))
        plain := d.definition.plain && !d.definition.linear && fields.all (·.plain) }
    if let some d := p.genericEnums.find? (·.definition.name == n) then
      if args.length != d.parameters.length || indices.length != d.indices.length then
        throw s!"{n}: wrong generic argument count"
      let ts := (d.parameters.map (·.name)).zip args
      let ls := d.indices.zip indices
      let fields ← (d.definition.variants.flatMap (·.2)).mapM fun u => classes p s seen (subst ts ls u)
      return {
        copy := d.definition.copy && fields.all (·.copy)
        discard := !d.linear && fields.all (·.discard)
        plain := d.definition.plain && !d.linear && fields.all (·.plain)}
    throw s!"unknown generic type {n}"
/-- Whether `a` holds. `none` where that is up to what a parameter of the
declaration stands for: one of the types is a parameter itself, or there is an
implementation for this type constructor. -/
private partial def decided (p : Program) (s : Scope) (a : TraitApplication) : Option Bool :=
  let free : Ty → Bool | .param _ | .assoc .. => true | _ => false
  let sameHead : Ty → Ty → Bool
    | .param _,_ => true
    | .apply n _ _,.apply m _ _ => n == m
    | _,_ => false
  if (evidence p s a).isOk then some true
  else if (a.receiver :: a.types).any free then none
  else if (a.receiver :: a.types).any isOpen && p.impls.any (fun d =>
    d.application.name == a.name && sameHead d.application.receiver a.receiver) then none
  else some false

/-- What the claim `right` with these type arguments says, or `none` where the
declaration that holds it does not settle it. -/
partial def claimed (p : Program) (s : Scope) (right : Right) (args : List Ty) : Option Claimed := do
  let names := p.ownerTraits
  let corp (k : Ty) (trait : String) := decided p s {name := trait,receiver := k}
  match right,args with
  | .state,[k,i,g] =>
    let says (trait : String) := decided p s {name := trait,receiver := g,types := [k,i]}
    let over ← says names.over
    let exact ← corp k names.exact
    let sole ← says names.sole
    let still ← if exact then pure true else says names.still
    let sendOnly ← if exact && over then pure false else corp k names.sendOnly
    return {
      names := if over then some (.assoc names.over g [k,i] [] names.named []) else none
      shared := !sole,opened := !still,vouched := exact && over || sendOnly}
  | .stake,_ :: k :: _ =>
    return {opened := !(← corp k names.exact),vouched := ← corp k names.sendOnly}
  | _,_ => return {}

/-- Whether a type has `Send`. A parameter and an associated type that nothing
fixes have it unless they are marked. `seen` has the associated types that are
being looked up, and one that leads to itself this way adds nothing. -/
partial def hasSend (p : Program) (table : ReachTable) (s : Scope) (t : Ty)
    (seen : List Ty := []) : Except String Bool := do
  match ← normalize p s t with
  | .param n =>
    let some d := s.parameters.find? (·.name == n) | throw s!"unbound type parameter {n}"
    return d.send
  | .assoc name _ _ _ member _ =>
    let some tr := p.traits.find? (·.name == name) | throw s!"unknown trait {name}"
    let some a := tr.associated.find? (·.name == member) | throw s!"unknown associated type {member}"
    return a.send
  | .ptr u | .array u _ | .slice u => hasSend p table s u seen
  | .apply n args is =>
    let some own := table.lookup n | throw s!"unknown generic type {n}"
    if own.oneThread then return false
    let some d := p.genericStructs.find? (·.definition.name == n) | throw s!"unknown generic type {n}"
    if args.length != d.parameters.length then throw s!"{n}: wrong generic argument count"
    if d.isClaim then
      let some c := claimed p s d.right args | return false
      if !c.vouched then return false
      let some t := c.names | return true
      return ← hasSend p table s t seen
    for i in own.parameters do
      if let some a := args[i]? then
        if !(← hasSend p table s a seen) then return false
    for t in own.projections do
      let t := subst ((d.parameters.map (·.name)).zip args) (d.indices.zip is) t
      if seen.contains t then continue
      if nodes t > reachLimit then return false
      if !(← hasSend p table s t (t :: seen)) then return false
    return true
  | _ => return true

end

/-! ## `Send` (`types.class.send`)

A type lacks `Send` where it reaches `OneThread`. A pointer reaches its target,
so a type may reach itself, and with other arguments each time. So what a
declaration reaches is worked out once for all its instances, over the
declarations, and an instance puts its arguments in. -/

/-- What a type written in a declaration reaches, by what `table` says of the
others. The declaration's own parameters are `names`. -/
private partial def reach (p : Program) (table : ReachTable) (s : Scope) (names : List String) : Ty → Reached
  | .param n => match names.findIdx? (· == n) with
    | some i => {parameters := [i]}
    | none => {}
  | t@(.assoc ..) => if nodes t > reachLimit then {oneThread := true} else {projections := [t]}
  | .ptr t | .array t _ | .slice t => reach p table s names t
  | t@(.apply n args is) => Id.run do
    let some own := table.lookup n | return {}
    let some d := p.genericStructs.find? (·.definition.name == n) | return {}
    if d.isClaim then
      let some c := claimed p s d.right args |
        return if nodes t > reachLimit then {oneThread := true} else {projections := [t]}
      if !c.vouched then return {oneThread := true}
      let some t := c.names | return {}
      -- the names are looked up here, so that an instance need not
      return reach p table s names ((normalize p s t).toOption.getD t)
    let ts := (d.parameters.map (·.name)).zip args
    let inside := own.parameters.filterMap (args[·]?) ++
      own.projections.map (subst ts (d.indices.zip is))
    inside.foldl (init := {oneThread := own.oneThread}) fun all t =>
      let r := reach p table s names t
      {oneThread := all.oneThread || r.oneThread
       parameters := (all.parameters ++ r.parameters).eraseDups
       projections := (all.projections ++ r.projections).eraseDups}
  -- a function owns nothing, and the other types have no parts
  | _ => {}

/-- One round: what each declaration reaches by what is known of the others. -/
private def reachRound (p : Program) (table : ReachTable) : ReachTable :=
  -- what a claim says may itself ask for `Send`
  let p := {p with reached := some table}
  p.genericStructs.map fun d =>
    let names := d.parameters.map (·.name)
    let s : Scope := {parameters := d.parameters,bounds := d.bounds}
    let old := (table.lookup d.definition.name).getD {}
    -- a claim is worked out where it is written
    if d.isClaim then (d.definition.name,{}) else
    let parts := d.definition.fields.map (·.2) ++
      (if d.right == .arguments then names.map Ty.param else [])
    let found := parts.foldl (init := old) fun all t =>
      let r := reach p table s names t
      {oneThread := all.oneThread || r.oneThread
       parameters := (all.parameters ++ r.parameters.filter (!all.parameters.contains ·)).eraseDups
       projections := (all.projections ++ r.projections.filter (!all.projections.contains ·)).eraseDups}
    let found := {found with
      oneThread := found.oneThread || d.oneThread ||
        found.projections.length > reachLimit}
    -- nothing more is asked of one that reaches `OneThread` in every instance
    (d.definition.name, if found.oneThread then {oneThread := true} else found)

/-- What each declaration reaches: the least answer. Each round but the last
adds something, and each declaration has finitely much to add. -/
partial def reachTable (p : Program)
    (table : ReachTable := p.genericStructs.map (·.definition.name,{})) : ReachTable :=
  let next := reachRound p table
  if next == table then table else reachTable p next

def withReached (p : Program) : Program := {p with reached := some (reachTable p)}

def requireSend (p : Program) (s : Scope) (of : String) (t : Ty) : Except String Unit := do
  let some table := p.reached | return
  if !(← hasSend p table s t) then throw s!"{of}: Send is required"

def checkArguments (p : Program) (s : Scope) (parameters : List TypeParameter) (args : List Ty) : Except String Types := do
  if parameters.length != args.length then throw "wrong type argument count"
  for (parameter,arg) in parameters.zip args do
    if parameter.copy || parameter.discard then
      let c ← classes p s [] arg
      if parameter.copy && !c.copy then throw s!"{parameter.name}: Copy is required"
      if parameter.discard && !c.discard then throw s!"{parameter.name}: Discard is required"
    if parameter.send then requireSend p s parameter.name arg
  pure ((parameters.map (·.name)).zip args)

/-- Erased record identities are available to evidence selection and
projection. They have no runtime layout. Check normalized types. -/
partial def checkRuntimeType (p : Program) : Ty → Except String Unit
  | .apply name types _ => do
    if p.genericPermissions.any (·.name == name) then
      throw s!"{name}: an erased permission has no runtime layout"
    types.forM (checkRuntimeType p)
  | .named name | .indexed name _ =>
    if p.genericPermissions.any (·.name == name) then
      throw s!"{name}: an erased permission has no runtime layout"
    else pure ()
  | .ptr ty | .array ty _ | .slice ty => checkRuntimeType p ty
  | .fnPtr params ret => do
    params.forM (fun (_,ty) => checkRuntimeType p ty)
    checkRuntimeType p ret
  | .externFn params ret => do
    params.forM (fun (_,ty) => checkRuntimeType p ty)
    checkRuntimeType p ret
  | _ => pure ()

def fields (p : Program) (t : Ty) : Except String (List (String × Ty)) := do
  match t with
  | .apply n args indices =>
    let some d := p.genericStructs.find? (·.definition.name == n) | throw s!"{n} is not a generic struct"
    if d.definition.sharedReference || d.definition.mutableReference then throw s!"{n} has a sealed runtime representation"
    if args.length != d.parameters.length || indices.length != d.indices.length then
      throw s!"{n}: wrong generic argument count"
    return d.definition.fields.map fun (f,u) =>
      (f,subst ((d.parameters.map (·.name)).zip args) (d.indices.zip indices) u)
  | .named n | .indexed n _ =>
    let some d := p.struct? n | throw s!"{n} is not a struct"
    if d.sharedReference || d.mutableReference then throw s!"{n} has a sealed runtime representation"
    pure d.fields
  | _ => throw "an abstract type exposes no fields"

def structInfo (p : Program) (t : Ty) (fields : List (String × Term) := [])
    (invariantFields : List (String × Term) := []) : Option StructDecl :=
  match t with
  | .named n | .indexed n _ => do
    let d ← p.struct? n
    some {d with fields := d.fields.map fun (n,t) => (n,t.substIdx fields)
                 invariants := d.invariants.map (·.substMany invariantFields)}
  | .apply n args indices => do
    let d ← p.genericStructs.find? (·.definition.name == n)
    if args.length != d.parameters.length || indices.length != d.indices.length then none else
      let ts := (d.parameters.map (·.name)).zip args
      let ls := d.indices.zip indices
      -- Apply a sibling-field substitution to the declaration, not to the
      -- caller's index terms. An outer name may also be a field name.
      some {d.definition with
        fields := d.definition.fields.map fun (n,t) =>
          (n,if t.isPerm then subst ts (ls ++ fields) t else subst ts ls t)
        invariants := d.definition.invariants.map (·.substMany (ls ++ invariantFields))}
  | _ => none

/-- This is a question about binders in the declaration. An actual index
spelled like a field does not introduce a dependency on that field. -/
def structDependsOn (p : Program) (t : Ty) (field : String) : Bool :=
  let mentions (d : StructDecl) :=
    d.fields.any (fun (_,ty) => (indexVariables ty).contains field) ||
      d.invariants.any (fun t => (termVariables t).contains field)
  match t with
  | .apply n _ _ => (p.genericStructs.find? (·.definition.name == n)).any fun d =>
      !(d.indices.contains field) && mentions d.definition
  | _ => (structInfo p t).any mentions

def enumInfo (p : Program) (t : Ty) : Option EnumDecl :=
  match t with
  | .named n | .indexed n _ => p.enum? n
  | .apply n args indices => do
    let d ← p.genericEnums.find? (·.definition.name == n)
    if args.length != d.parameters.length || indices.length != d.indices.length then none else
      let ts := (d.parameters.map (·.name)).zip args
      let ls := d.indices.zip indices
      some {d.definition with variants := d.definition.variants.map fun (n,us) =>
        (n,us.map (subst ts ls))}
  | _ => none

mutual
/-- Kind/position checks are performed by the enclosing signature/statement;
this checks the complete type application and its declared requirements. -/
partial def wellFormed (p : Program) (s : Scope) (t : Ty) : Except String Unit := do
  match t with
  | .param n =>
    if !(s.parameters.any (·.name == n)) then throw s!"unbound type parameter {n}"
  | .apply n args indices =>
    let (parameters,bounds,logical) ←
      if let some d := p.genericStructs.find? (·.definition.name == n) then
        pure (d.parameters,d.bounds,d.indices)
      else if let some d := p.genericEnums.find? (·.definition.name == n) then
        pure (d.parameters,d.bounds,d.indices)
      else if let some d := p.genericPermissions.find? (·.name == n) then
        pure (d.parameters,d.bounds,d.indices)
      else throw s!"unknown generic type {n}"
    for t in args do wellFormed p s t
    let ts ← checkArguments p s parameters args
    if indices.length != logical.length then throw s!"{n}: wrong logical argument count"
    for b in bounds do
      discard <| evidence p s (substApplication ts (logical.zip indices) b)
  | .assoc n receiver args indices member own =>
    let app : TraitApplication := {name := n,receiver,types := args,indices}
    applicationWellFormed p s app
    let some d := p.traits.find? (·.name == n) | throw s!"unknown trait {n}"
    let some a := d.associated.find? (·.name == member) | throw s!"unknown associated type {member}"
    if a.indices.length != own.length then throw s!"{member}: wrong logical argument count"
    discard <| evidence p s app
  | .ptr u | .array u _ | .slice u => wellFormed p s u
  | .fnPtr ps r =>
    for (_,t) in ps do wellFormed p s t
    wellFormed p s r
  | .externFn ps r =>
    for (_,t) in ps do wellFormed p s t
    wellFormed p s r
  | .named n | .indexed n _ =>
    if (p.struct? n).isNone && (p.enum? n).isNone then throw s!"unknown type {n}"
  | .int n | .sint n =>
    if ![8,16,32,64,128].contains n then throw "unsupported fixed integer width"
  | .targetInt n _ =>
    if ![32,64].contains n then throw "unsupported resolved pointer width"
  | .perm n _ =>
    if (p.perms.lookup n).isNone then throw s!"unknown permission type {n}"
  | .float w =>
    if ![32,64].contains w then throw "unsupported floating-point width"
  | .unit | .bool | .str | .char => pure ()

partial def applicationWellFormed (p : Program) (s : Scope) (a : TraitApplication) : Except String Unit := do
  let some d := p.traits.find? (·.name == a.name) | throw s!"unknown trait {a.name}"
  wellFormed p s a.receiver
  if d.send then requireSend p s a.name a.receiver
  for t in a.types do wellFormed p s t
  discard <| checkArguments p s d.parameters a.types
  if a.indices.length != d.indices.length then throw s!"{a.name}: wrong logical argument count"
end

-- Abstract default Discard is not permission to erase a value as plain.
#guard (classes {} {parameters := [{name := "T"}]} [] (.param "T")).toOption ==
  some {copy := false,discard := true,plain := false}
#guard !(checkArguments {} {} [{name := "T",copy := true}] [.perm "Linear" (.nat 0)]).isOk
#guard (checkArguments {perms := [("P",false)]} {} [{name := "T"}] [.perm "P" (.nat 0)]).isOk
#guard (checkArguments {} {} [{name := "T",discard := false}] [.perm "P" (.nat 0)]).isOk

private def associatedEvidenceProgram : Program := {
  traits := [{name := "Read"},{name := "Factory",associated := [{name := "Out",bounds := [
    {name := "Read",receiver := .assoc "Factory" (.param "Self") [] [] "Out" []}]}]}]
  impls := [{
    name := "factory-bool",application := {name := "Factory",receiver := .bool}
    associated := [{name := "Out",value := .int 32}]},
    {name := "read-u32",application := {name := "Read",receiver := .int 32}}] }
-- `Typed` follows the type's structure, and is never assumed of a parameter.
private def typedProgram : Program := {
  traits := [{name := "Typed",typed := true},
    {name := "Corp",bounds := [{name := "Typed",receiver := .param "Self"}]}]
  genericStructs := [{parameters := [{name := "T"}],definition := {name := "Box",fields := [("t",.param "T")]}},
    {parameters := [],indices := ["a"],definition := {name := "At",fields := []}}] }
private def typed (receiver : Ty) (bounds : List TraitApplication := []) : Bool :=
  (evidence typedProgram {parameters := [{name := "T"}],bounds} {name := "Typed",receiver}).isOk
#guard typed (.apply "Box" [.ptr .bool] [])
#guard !typed (.apply "At" [] [.const "x"])
#guard !typed (.apply "Box" [.apply "At" [] [.const "x"]] [])
#guard !typed (.fnPtr [] .unit)
#guard !typed (.apply "Box" [.param "T"] [])
#guard typed (.apply "Box" [.param "T"] []) [{name := "Corp",receiver := .param "T"}]
private def outputRead (receiver : Ty) : TraitApplication := {
  name := "Read",receiver := .assoc "Factory" receiver [] [] "Out" [] }
#guard boundEvidence associatedEvidenceProgram
  {bounds := [{name := "Factory",receiver := .param "T"}]} (outputRead (.param "T"))
#guard !boundEvidence associatedEvidenceProgram
  {bounds := [{name := "Factory",receiver := .param "Other"}]} (outputRead (.param "T"))
#guard !(evidence associatedEvidenceProgram {} (outputRead (.param "T"))).isOk
#guard (match evidence associatedEvidenceProgram {} (outputRead .bool) with
  | .ok (.implementation s) => s.implementation.name == "read-u32"
  | _ => false)
#guard (match evidence associatedEvidenceProgram
    {bounds := [{name := "Factory",receiver := .bool}]} (outputRead .bool) with
  | .ok .bound => true
  | _ => false)

private def normalizedBoundProgram : Program := {
  traits := [{name := "Read",parameters := [{name := "A"}]},
    {name := "Family",associated := [{name := "Out"}]}]
  impls := [{
    name := "family-bool"
    application := {name := "Family",receiver := .bool}
    associated := [{name := "Out",value := .int 32}]}] }
private def readAt (t : Ty) : TraitApplication := {name := "Read",receiver := .param "T",types := [t]}
private def familyOutput : Ty := .assoc "Family" .bool [] [] "Out" []
#guard (checkResolutionTermination normalizedBoundProgram).isOk
#guard (match evidence normalizedBoundProgram {parameters := [{name := "T"}],bounds := [readAt familyOutput]}
    (readAt (.int 32)) with | .ok .bound => true | _ => false)
#guard !(evidence normalizedBoundProgram {parameters := [{name := "T"}],bounds := [readAt familyOutput]}
    (readAt .bool)).isOk
-- A concrete-looking declared Family bound keeps its output abstract.
#guard !(evidence normalizedBoundProgram {parameters := [{name := "T"}],bounds := [
    {name := "Family",receiver := .bool},readAt familyOutput]} (readAt (.int 32))).isOk
-- Normalizing a candidate may need the very evidence being searched for.
-- Such a cycle neither loops nor manufactures evidence.
private def recursiveBoundProgram : Program := {
  traits := [{name := "Family",parameters := [{name := "A"}],associated := [{name := "Out"}]}] }
private def recursiveGoal : TraitApplication := {name := "Family",receiver := .bool,types := [.int 32]}
private def recursiveBound : TraitApplication := {recursiveGoal with types := [
  .assoc "Family" .bool [.int 32] [] "Out" []]}
#guard !(evidence recursiveBoundProgram {bounds := [recursiveBound]} recursiveGoal).isOk
#guard (match evidence recursiveBoundProgram {bounds := [recursiveBound,recursiveGoal]} recursiveGoal with
  | .ok .bound => true | _ => false)

private def normalizedAssociatedPromise : Program := {normalizedBoundProgram with
  traits := normalizedBoundProgram.traits ++ [{name := "Factory",associated := [{
    name := "Out"
    bounds := [{
      name := "Read"
      receiver := .assoc "Factory" (.param "Self") [] [] "Out" []
      types := [familyOutput]}]}]}]}
private def factoryScope : Scope := {parameters := [{name := "T"}],bounds := [{name := "Factory",receiver := .param "T"}]}
private def factoryGoal : TraitApplication := {name := "Read",receiver := .assoc "Factory" (.param "T") [] [] "Out" [],types := [.int 32]}
#guard (checkResolutionTermination normalizedAssociatedPromise).isOk
#guard (match evidence normalizedAssociatedPromise factoryScope factoryGoal with | .ok .bound => true | _ => false)
#guard !(evidence normalizedAssociatedPromise factoryScope {factoryGoal with types := [.bool]}).isOk
#guard !(evidence normalizedAssociatedPromise {} factoryGoal).isOk

end Proverb.Generics

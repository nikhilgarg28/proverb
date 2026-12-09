import Reference.Types
import Proverb.GenericDeclarations

/-! A private query model for source types. This is not elaboration and never
produces checked executable core. Primitive source identity is retained even
when the selected target gives two primitives the same runtime width. -/
namespace Reference.Types.Queries

private def traitName (key : String) := "source trait " ++ key
private def dataName (key : String) := "source data " ++ key
private def atomName (key : String) := "source primitive " ++ key
private def tupleName (n : Nat) := s!"source tuple {n}"
private def parameter (traitScope : Bool) (i : Nat) : String :=
  if traitScope && i == 0 then "Self" else s!"p{if traitScope then i-1 else i}"

inductive Dependency where
  | trait (key : String)
  | data (key : String)
  | tuple (arity : Nat)
  | atom (name : String)
  /-- a root permission: neither `Copy` nor `Discard` (`perm.root`) -/
  | root (name : String)
  deriving BEq, Inhabited

structure BuildState where
  program : Proverb.Program := {}
  pending : List Dependency := []
  seen : List Dependency := []
  deriving Inhabited

abbrev Build := StateT BuildState (Except String)
private def require (d : Dependency) : Build Unit :=
  modify fun s => {s with pending := d :: s.pending}

partial def encode (traitScope : Bool) (t : Ty) : Build Proverb.Ty := do
  match t with
  | .int name => require (.atom name); return .named (atomName name)
  | .float width => require (.atom s!"f{width}"); return .named (atomName s!"f{width}")
  | .char => require (.atom "char"); return .named (atomName "char")
  | .never => require (.atom "!"); return .named (atomName "!")
  | .bool => return .bool
  | .tuple [] => return .unit
  | .tuple ts =>
    require (.tuple ts.length)
    return .apply (tupleName ts.length) (← ts.mapM (encode traitScope)) []
  | .array t (some n) => return .array (← encode traitScope t) n
  | .slice t => return .slice (← encode traitScope t)
  | .ptr t => return .ptr (← encode traitScope t)
  | .param i => return .param (parameter traitScope i)
  | .adt key [] =>
    if ["Abort", "Heap", "Globals"].contains key then
      require (.root key); return .named s!"source root {key}"
    require (.data key)
    return .apply (dataName key) [] []
  | .adt key args =>
    require (.data key)
    return .apply (dataName key) (← args.mapM (encode traitScope)) []
  | .assoc key member (receiver::args) =>
    require (.trait key)
    return .assoc (traitName key) (← encode traitScope receiver) (← args.mapM (encode traitScope)) [] member []
  | _ => throw "source query contains an unresolved or unrepresented type"

private def application (traitScope : Bool) (a : TraitApplication) : Build Proverb.TraitApplication := do
  require (.trait a.key)
  return {
    name := traitName a.key,receiver := ← encode traitScope a.receiver
    types := ← a.arguments.toList.mapM (encode traitScope)}

private def parameters (w : World) (fi : Nat) (gs : Array Generic) : Except String (List Proverb.TypeParameter) := do
  let tf := w.files[fi]!
  let f := tf.src
  gs.toList.zipIdx |>.mapM fun (g,i) => do
    if g.kind != .type then throw "logical or constant parameters are not represented in this source query"
    let mut copy := false
    let mut discard := true
    for b in g.boundNodes do
      let some path := f.child b "PathType" | continue
      let some tok := (segments f path).1.back? | continue
      match tf.names[tok]? with
      | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
      | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
        if f.has b "Question" then discard := false
      | _ => pure ()
    return {name := parameter false i,copy,discard}

/-- Every written requirement is represented or stops the affected component.
An unsupported candidate is never dropped so that another candidate can win. -/
private def bounds (w : World) (sc : TyScope) (receiver : Ty) (nodes : Array Nat)
    (traitScope : Bool) : Build (List Proverb.TraitApplication) := do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut result := []
  for b in nodes do
    let some path := f.child b "PathType" | throw "unrepresented bound"
    let some tok := (segments f path).1.back? | throw "unnamed bound"
    let isClass := match tf.names[tok]? with
      | some (.builtin _ name) | some (.planned _ name) => ["Copy","Discard"].contains name
      | _ => false
    if isClass then
      if (f.nodes path).any (fun n => f.kind n == "ValueArgs" ||
          (f.kind n == "PathSeg" && (f.child n "GenericArgs").isSome)) then
        throw "a compiler-known class has arguments"
      continue
    let some (.item key) := tf.names[tok]? | throw "unrepresented trait requirement"
    if w.kinds[key]? != some "TraitItem" then throw "a requirement does not name a trait"
    if f.has b "Question" || f.has b "Bang" || (f.child path "ValueArgs").isSome then
      throw "unrepresented trait bound modifier or logical arguments"
    let args := (((segments f path).2.map f.nodes).getD #[]).map (readTy w sc)
    result := result ++ [← application traitScope {key,receiver,arguments := args}]
  return result

private def genericBounds (w : World) (sc : TyScope) (traitScope : Bool) : Build (List Proverb.TraitApplication) := do
  let mut result := []
  for i in [:sc.generics.size] do
    result := result ++ (← bounds w sc (.param i) sc.generics[i]!.boundNodes traitScope)
  return result

private def associatedClass (w : World) (fi n : Nat) : Bool × Bool := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut copy := false
  let mut discard := true
  for b in ((f.child n "Bounds").map f.nodes).getD #[] do
    let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
    | some (.builtin _ "Discard") | some (.planned _ "Discard") => if f.has b "Question" then discard := false
    | _ => pure ()
  return (copy,discard)

private def readTrait (w : World) (key : String) : Build Unit := do
  let some (fi,n) := w.locate key | throw "trait declaration is unavailable"
  let tf := w.files[fi]!
  let f := tf.src
  if f.kind n != "TraitItem" || (f.child n "WhereClause").isSome then throw "unrepresented trait declaration"
  let gs := genericsOf w fi n
  let ps ← parameters w fi gs
  let selfParam : Generic := {decl := f.elems.size,name := "Self",kind := .type}
  let selfApp : TraitApplication := {
    key,receiver := .param 0
    arguments := (Array.range gs.size).map (fun i => .param (i+1))}
  let sc : TyScope := {file := fi,generics := #[selfParam] ++ gs,selfTy := some (.param 0),traitContext := some selfApp}
  for b in (((f.child n "Bounds").map f.nodes).getD #[]) do
    let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin ..) | some (.planned ..) => throw "unrepresented trait Self class requirement"
    | _ => pure ()
  let inherited ← bounds w sc (.param 0) (((f.child n "Bounds").map f.nodes).getD #[]) true
  let ordinary ← genericBounds w sc true
  let mut associated := []
  for a in ((f.child n "ItemList").map f.nodes).getD #[] do
    if f.kind a != "TypeItem" then continue
    if (f.child a "Generics").isSome || (f.child a "Params").isSome ||
        (f.child a "WhereClause").isSome || (f.nodes a).any (fun c => isType (f.kind c)) then
      throw "unrepresented associated declaration"
    let some tok := f.child a "Ident" | throw "unnamed associated type"
    let name := f.text tok
    let (copy,discard) := associatedClass w fi a
    let receiver := Ty.assoc key name (.param 0 :: selfApp.arguments.toList)
    let promised ← bounds w sc receiver (((f.child a "Bounds").map f.nodes).getD #[]) true
    associated := associated ++ [{name,copy,discard,bounds := promised : Proverb.AssociatedDecl}]
  modify fun s => {s with program := {s.program with traits := s.program.traits ++ [
    {name := traitName key,parameters := ps,bounds := inherited ++ ordinary,associated}]}}
  -- Scan all implementations of this declaration, including unused ones.
  for source in [:w.files.size] do
    let tf := w.files[source]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || !(f.has n "For") then continue
      let ts := (f.nodes n).filter (fun c => isType (f.kind c))
      let some path := ts[0]? | continue
      let some tok := (segments f path).1.back? | continue
      if tf.names[tok]? != some (.item key) then continue
      if (f.child n "WhereClause").isSome || (f.child path "ValueArgs").isSome then throw "unrepresented implementation requirements"
      let gs := genericsOf w source n
      let ps ← parameters w source gs
      let sc : TyScope := {file := source,generics := gs,selfTy := none}
      let some selfNode := ts[1]? | throw "missing implementation receiver"
      let receiver := readTy w sc selfNode
      let arguments := (((segments f path).2.map f.nodes).getD #[]).map (readTy w sc)
      let app : TraitApplication := {key,receiver,arguments}
      let sc := {sc with selfTy := some receiver,traitContext := some app}
      let head ← application false app
      let requirements ← genericBounds w sc false
      let mut definitions :=  []
      for a in ((f.child n "ItemList").map f.nodes).getD #[] do
        if f.kind a != "TypeItem" then continue
        if (f.child a "Generics").isSome || (f.child a "Params").isSome ||
            (f.child a "Bounds").isSome || (f.child a "WhereClause").isSome then throw "unrepresented associated definition"
        let some tok := f.child a "Ident" | throw "unnamed associated definition"
        let some value := (f.nodes a).find? (fun c => isType (f.kind c)) | throw "missing associated definition"
        definitions := definitions ++ [{name := f.text tok,value := ← encode false (readTy w sc value) : Proverb.AssociatedDefinition}]
      modify fun s => {s with program := {s.program with impls := s.program.impls ++ [
        {name := s!"source implementation {source}:{n}",parameters := ps,application := head,bounds := requirements,associated := definitions}]}}

private def readData (w : World) (key : String) : Build Unit := do
  let some a := w.adts[key]? | throw "data declaration is unavailable"
  let tf := w.files[a.file]!
  let f := tf.src
  let linear := (((f.child a.node "Bounds").map f.nodes).getD #[]).any fun b =>
    f.has b "Bang" && ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any
      (fun tok => tf.names[tok]? == some (.builtin "marker" "Discard"))
  if a.kind == "StructItem" && linear && !a.copy &&
      hasClass w a.file a.node "Logical" && (f.child a.node "Extern").isNone &&
      (f.child a.node "WhereClause").isNone && (f.child a.node "Params").isNone &&
      a.generics.all (·.kind == .type) && a.fields.all (·.logical) &&
      a.fields.any (fun field => match field.ty with | .adt "Deed" [_] => true | _ => false) then
    let scope : TyScope := {file := a.file, generics := a.generics, selfTy := none}
    let ps ← parameters w a.file a.generics
    let requirements ← genericBounds w scope false
    modify fun s => {s with program := {s.program with genericPermissions :=
      s.program.genericPermissions ++ [{name := dataName key,parameters := ps,bounds := requirements}]}}
    return
  if a.kind == "UnionItem" || a.fields.any (·.logical) then throw "unrepresented data class dependencies"
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || !(f.has n "For") then continue
      let ts := (f.nodes n).filter (fun c => isType (f.kind c))
      let some path := ts[0]? | continue
      let some tok := (segments f path).1.back? | continue
      let isDrop := match tf.names[tok]? with
        | some (.builtin _ "Drop") | some (.planned _ "Drop") => true
        | some (.item key) => match w.locate key with
          | some (source,n) =>
            let declaration := w.files[source]!
            declaration.standard && declaration.path == "marker/drop.prvb" &&
              (declaration.src.child n "Ident").any (fun t => declaration.src.text t == "Drop")
          | none => false
        | _ => false
      if !isDrop then continue
      let some selfNode := ts[1]? | continue
      let sc : TyScope := {file := fi,generics := genericsOf w fi n,selfTy := none}
      if let .adt owner _ := readTy w sc selfNode then
        if owner == key then throw "unrepresented Drop implementation"
  let sc : TyScope := {file := a.file,generics := a.generics,selfTy := some (.adt key ((List.range a.generics.size).map Ty.param))}
  if (f.child a.node "WhereClause").isSome || (f.child a.node "Params").isSome then throw "unrepresented data requirements"
  let written := (((f.child a.node "Bounds").map f.nodes).getD #[])
  discard <| bounds w sc (sc.selfTy.getD .unknown) written false
  for b in written do
    let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin _ "Copy") | some (.planned _ "Copy") |
      some (.builtin _ "Discard") | some (.planned _ "Discard") => pure ()
    | _ => throw "unrepresented data class requirement"
  let ps ← parameters w a.file a.generics
  let requirements ← genericBounds w sc false
  let fields := a.fields.toList.map (fun f => (f.name,f.ty)) ++
    a.variants.toList.flatMap (fun (v,ts) => ts.zipIdx.map (fun (t,i) => (s!"{v}:{i}",t)))
  let fields ← fields.mapM fun (n,t) => do return (n,← encode false t)
  modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [{
    parameters := ps,bounds := requirements,definition := {name := dataName key,fields,copy := a.copy,linear}}]}}

private partial def finish (w : World) : Build Unit := do
  let s ← get
  let d::rest := s.pending | return
  set {s with pending := rest}
  if s.seen.contains d then finish w else do
    modify fun s => {s with seen := d :: s.seen}
    match d with
    | .trait key => readTrait w key
    | .data key => readData w key
    | .atom name => modify fun s => {s with program := {s.program with structs :=
        s.program.structs ++ [{name := atomName name,fields := [],copy := true,plain := true}]}}
    | .root name => modify fun s => {s with program := {s.program with structs :=
        s.program.structs ++ [{name := s!"source root {name}",fields := [],linear := true}]}}
    | .tuple n =>
      let ps := (List.range n).map fun i => ({name := parameter false i,discard := false} : Proverb.TypeParameter)
      let fs := (List.range n).map fun i => (toString i,Proverb.Ty.param (parameter false i))
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := ps,definition := {name := tupleName n,fields := fs,copy := true,plain := true}}]}}
    finish w

/-- Source provenance for a closed associated-definition cycle. The repeated
last asset closes the path; none of these assets is merely a predecessor
of the cycle. Unsupported components are reported separately from rejections. -/
structure DeclarationCycles where
  paths : Array (List (Nat × Nat)) := #[]
  unsupported : Array (Nat × Nat × String) := #[]
  invalidTraits : List String := []
  deriving Inhabited

private structure ClosedDefinition where
  application : Proverb.TraitApplication
  name : String
  value : Proverb.Ty
  file : Nat
  node : Nat
  deriving Inhabited

private partial def projections : Proverb.Ty → List (Proverb.TraitApplication × String)
  | .assoc name receiver types indices member _ =>
    ({name,receiver,types,indices},member) ::
      (projections receiver ++ types.flatMap projections)
  | .apply _ types _ => types.flatMap projections
  | .ptr t | .slice t | .array t _ => projections t
  | .fnPtr args result => args.flatMap (fun (_,t) => projections t) ++ projections result
  | .externFn args result => args.flatMap projections ++ projections result
  | _ => []

private def closedDefinitions (w : World) (p : Proverb.Program) : Array ClosedDefinition := Id.run do
  let mut out := #[]
  -- Source order, independent of the query model's traversal order.
  for fi in [:w.files.size] do
    let f := w.files[fi]!.src
    for n in f.nodes 0 do
      let some d := p.impls.find? (·.name == s!"source implementation {fi}:{n}") | continue
      if !d.parameters.isEmpty || !d.indices.isEmpty then continue
      for a in ((f.child n "ItemList").map f.nodes).getD #[] do
        if f.kind a != "TypeItem" then continue
        let some tok := f.child a "Ident" | continue
        let some value := d.associated.find? (·.name == f.text tok) | continue
        out := out.push {application := d.application,name := value.name,value := value.value,file := fi,node := a}
  return out

private structure ClosedTraversal where
  edges : Array (List Nat)
  normal : Array (Option Proverb.Ty)
  completed : List Nat := []
  deriving Inhabited

/-- Diagnostic-only normalization of closed definitions. The active set ranges
over finite declaration identities, so a repeated definition stops traversal;
there is no normalization-depth heuristic. Each closed definition has one fixed
body and no substitution: completed failures and successes can both be reused.
An unfinished active repetition records its edge without caching that query.
The core SCT checker, not this traversal, has already determined rejection. -/
private partial def closedNormal (definitions : Array ClosedDefinition)
    (owner : Nat) (active : List Nat) (t : Proverb.Ty) : StateM ClosedTraversal (Option Proverb.Ty) := do
  match t with
  | .assoc name receiver types indices member memberIndices =>
    let receiver ← closedNormal definitions owner active receiver
    let types ← types.mapM (closedNormal definitions owner active)
    let some receiver := receiver | return none
    let some types := types.mapM id | return none
    if !memberIndices.isEmpty then return none
    let application : Proverb.TraitApplication := {name,receiver,types,indices}
    let some target := definitions.findIdx? (fun d => d.application == application && d.name == member) | return none
    let previous := (← get).edges[owner]!
    if !previous.contains target then
      modify fun s => {s with edges := s.edges.set! owner (previous ++ [target])}
    if active.contains target then return none
    if (← get).completed.contains target then return (← get).normal[target]!
    let value ← closedNormal definitions target (target :: active) definitions[target]!.value
    modify fun s => {s with normal := s.normal.set! target value,completed := target :: s.completed}
    return value
  | .apply name types indices =>
    let types ← types.mapM (closedNormal definitions owner active)
    return (types.mapM id).map (fun ts => .apply name ts indices)
  | .ptr t => return (← closedNormal definitions owner active t).map Proverb.Ty.ptr
  | .slice t => return (← closedNormal definitions owner active t).map Proverb.Ty.slice
  | .array t n => return (← closedNormal definitions owner active t).map (fun t => .array t n)
  | .fnPtr ps result =>
    let ps ← ps.mapM fun (mode,t) => do
      return (← closedNormal definitions owner active t).map (fun t => (mode,t))
    let result ← closedNormal definitions owner active result
    return do return .fnPtr (← ps.mapM id) (← result)
  | .externFn ps result =>
    let ps ← ps.mapM (closedNormal definitions owner active)
    let result ← closedNormal definitions owner active result
    return do return .externFn (← ps.mapM id) (← result)
  | .param _ => return none
  | t => return some t

private def closedEdges (definitions : Array ClosedDefinition) : Array (List Nat) := Id.run do
  let edges := definitions.map fun d => (projections d.value).flatMap fun (application,name) =>
    (List.range definitions.size).filter fun i =>
      definitions[i]!.application == application && definitions[i]!.name == name
  let explore : StateM ClosedTraversal Unit := do
    for i in [:definitions.size] do
      if (← get).completed.contains i then continue
      let result ← closedNormal definitions i [i] definitions[i]!.value
      modify fun s => {s with normal := s.normal.set! i result,completed := i :: s.completed}
  return (explore.run {edges,normal := Array.replicate definitions.size none}).2.edges

-- Ordinary finite-graph reachability, not a normalization depth limit.
private partial def visitClosedCycle (edges : Array (List Nat)) (start current : Nat)
    (seen path : List Nat) : Option (List Nat) × List Nat := Id.run do
  if current == start && !path.isEmpty then return (some (path ++ [current]),seen)
  if seen.contains current then return (none,seen)
  let mut seen := current :: seen
  for next in edges[current]! do
    let (found,visited) := visitClosedCycle edges start next seen (path ++ [current])
    seen := visited
    if found.isSome then return (found,seen)
  return (none,seen)

private def closedCycles (definitions : Array ClosedDefinition) :
    Array (List (Nat × Nat)) × List (Proverb.TraitApplication × String) := Id.run do
  let edges := closedEdges definitions
  let mut covered : List Nat := []
  let mut out := #[]
  for start in [:definitions.size] do
    if covered.contains start then continue
    if let some path := (visitClosedCycle edges start start [] []).1 then
      out := out.push (path.map fun i => (definitions[i]!.file,definitions[i]!.node))
      -- One cause per strongly connected component, while separate cycles in
      -- the same trait still receive independent diagnostics.
      for other in [:definitions.size] do
        if start == other || ((visitClosedCycle edges other start [] []).1.isSome &&
            (visitClosedCycle edges start other [] []).1.isSome) then
          covered := other :: covered
  return (out,covered.map fun i => (definitions[i]!.application,definitions[i]!.name))

/-- Check every reachable associated-definition component, including unused
ones. Size-change analysis determines rejection; an exact closed graph only
recovers source provenance for the diagnostic. Generic failures without such a
path remain explicitly unsupported here, never attributed to an unrelated item. -/
def declarationCycles (w : World) : DeclarationCycles := Id.run do
  let mut seeds : Array (String × Nat × Nat) := #[]
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || !(f.has n "For") then continue
      let members := ((f.child n "ItemList").map f.nodes).getD #[]
      if !members.any (fun a => f.kind a == "TypeItem") then continue
      let some path := (f.nodes n).find? (fun t => isType (f.kind t)) | continue
      let some tok := (segments f path).1.back? | continue
      let some (.item key) := tf.names[tok]? | continue
      if w.kinds[key]? == some "TraitItem" then seeds := seeds.push (key,fi,n)
  let mut seen : List String := []
  let mut out : DeclarationCycles := {}
  for (key,_,_) in seeds do
    if seen.contains key then continue
    let component : Build Unit := do require (.trait key); finish w
    let result := component.run {}
    let keys := match result with
      | .ok (_,s) => s.seen.filterMap fun d => match d with | .trait k => some k | _ => none
      | .error _ => [key]
    seen := keys ++ seen
    let rejected : Except String (Array (List (Nat × Nat)) × Bool) := do
      let (_,s) ← result
      -- Coherence has its own source diagnostic and must not be mislabeled.
      if !(Proverb.Generics.coherent s.program.impls).isOk then return (#[],false)
      if (Proverb.Generics.checkResolutionTermination s.program).isOk then return (#[],false)
      let (paths,covered) := closedCycles (closedDefinitions w s.program)
      if paths.isEmpty then throw "generic termination failed without a represented closed associated-definition path"
      -- Recovering one closed cycle must not conceal another, unrepresented
      -- generic failure in the same query component.
      let remaining := {s.program with impls := s.program.impls.map fun d =>
        {d with associated := d.associated.filter fun a => !covered.contains (d.application,a.name)}}
      return (paths,!(Proverb.Generics.checkResolutionTermination remaining).isOk)
    match rejected with
    | .ok (paths,unknown) =>
      if !paths.isEmpty then
        -- Reachable components overlap when another trait depends on an
        -- already checked one. Every SCC has the same source-first root in
        -- every complete component, so report that cause only once.
        for path in paths do
          if !out.paths.any (fun known => known.head? == path.head?) then
            out := {out with paths := out.paths.push path}
        out := {out with invalidTraits := keys ++ out.invalidTraits}
      if unknown then
        for (root,fi,n) in seeds do
          if keys.contains root then
            let entry := (fi,n,"another generic termination failure has no represented closed associated-definition path")
            out := {out with unsupported := out.unsupported.push entry}
    | .error why =>
      for (root,fi,n) in seeds do
        if keys.contains root then
          out := {out with unsupported := out.unsupported.push (fi,n,why)}
  return out

/-- Validate the complete reachable query component before any recursive query. -/
def build (w : World) (types : List Ty) (scope : TyScope) (declared : Array TraitApplication)
    (required : Array TraitApplication := #[]) (omitDeclared := false) :
    Except String (Proverb.Program × Proverb.Generics.Scope × List Proverb.Ty × List Proverb.TraitApplication) := do
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  if omitDeclared then discard <| (genericBounds w scope traitScope).run {}
  let run : Build (Proverb.Generics.Scope × List Proverb.Ty × List Proverb.TraitApplication) := do
    let args ← types.mapM (encode traitScope)
    let requirements ← if omitDeclared then pure [] else declared.toList.mapM (application traitScope)
    let goals ← required.toList.mapM (application traitScope)
    unless omitDeclared do discard <| genericBounds w scope traitScope
    let ps ← parameters w scope.file scope.generics
    let ps := ps.zipIdx.map fun (p,i) => {p with name := parameter traitScope i,discard := if traitScope && i == 0 then false else p.discard}
    finish w
    return ({parameters := ps,bounds := requirements},args,goals)
  let ((s,args,goals),state) ← run.run {}
  Proverb.Generics.coherent state.program.impls
  Proverb.Generics.checkResolutionTermination state.program
  Proverb.Generics.checkDeclarations state.program
  return (state.program,s,args,goals)

partial def decode (traitScope : Bool) (t : Proverb.Ty) : Except String Ty := do
  match t with
  | .named n =>
    if !n.startsWith "source primitive " then throw "unknown source atom"
    let name := (n.drop "source primitive ".length).toString
    if intNames.contains name then return .int name
    match name with
    | "f32" => return .float 32
    | "f64" => return .float 64
    | "char" => return .char
    | "!" => return .never
    | _ => throw "unknown source atom"
  | .bool => return .bool
  | .unit => return .tuple []
  | .param n =>
    if n == "Self" && traitScope then return .param 0
    if !n.startsWith "p" then throw "unknown source parameter"
    let some i := (n.drop 1).toString.toNat? | throw "unknown source parameter"
    return .param (if traitScope then i+1 else i)
  | .ptr u => return .ptr (← decode traitScope u)
  | .slice u => return .slice (← decode traitScope u)
  | .array u n => return .array (← decode traitScope u) (some n)
  | .apply n args [] =>
    let args ← args.mapM (decode traitScope)
    if n.startsWith "source data " then return .adt (n.drop "source data ".length).toString args
    if n.startsWith "source tuple " then
      let some arity := (n.drop "source tuple ".length).toString.toNat? | throw "unknown source tuple"
      if arity != args.length then throw "wrong source tuple arity"
      return .tuple args
    throw "unknown source constructor"
  | .assoc n receiver args [] member [] =>
    if !n.startsWith "source trait " then throw "unknown source trait"
    return .assoc (n.drop "source trait ".length).toString member
      ((← decode traitScope receiver) :: (← args.mapM (decode traitScope)))
  | _ => throw "unrepresented query result"

def normalize (w : World) (scope : TyScope) (declared : Array TraitApplication) (t : Ty) : Except String Ty := do
  let (program,s,args,_) ← build w [t] scope declared
  let result ← Proverb.Generics.normalize program s args.head!
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  decode traitScope result

/-- A missing protocol permits looking for the owning conversion. If its
evidence exists but the associated value cannot be normalized, keep the
query error instead of selecting a different protocol. -/
def protocolMember (w : World) (scope : TyScope) (bounds : Array TraitApplication)
    (key member : String) (receiver : Ty) : Except String (Option Ty) := do
  let (p,s,ts,_) ← build w [.assoc key member [receiver]] scope bounds
  let projection := ts.head!
  let .assoc name actual args indices _ _ := projection | throw "expected a protocol member"
  if !(Proverb.Generics.evidence p s {name,receiver := actual,types := args,indices}).isOk then
    return none
  let result ← Proverb.Generics.normalize p s projection
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  return some (← decode traitScope result)

/-- For short method lookup, compare all ancestor applications in the validated
trait graph. Keep the type arguments that distinguish two instances. -/
private partial def methodHeaders (w : World) (pending seen : List String) : Build Unit := do
  let key :: rest := pending | return
  if seen.contains key then return ← methodHeaders w rest seen
  let some (fi,n) := w.locate key | throw "trait declaration unavailable"
  let f := w.files[fi]!.src
  let gs := genericsOf w fi n
  let selfParam : Generic := {
    decl := f.elems.size, name := "Self", kind := .type
    boundNodes := ((f.child n "Bounds").map f.nodes).getD #[]}
  let selfApp : TraitApplication := {
    key, receiver := .param 0
    arguments := (Array.range gs.size).map fun i => .param (i+1)}
  let sc : TyScope := {
    file := fi, generics := #[selfParam] ++ gs
    selfTy := some (.param 0), traitContext := some selfApp}
  if (f.child n "WhereClause").isSome then throw "unrepresented trait prerequisites"
  for g in sc.generics do
    for b in g.boundNodes do
      let some path := f.child b "PathType" | continue
      let some tok := (segments f path).1.back? | continue
      let some (.item target) := w.files[fi]!.names[tok]? | continue
      if w.kinds[target]? == some "TraitItem" &&
          (f.has b "Question" || f.has b "Bang" || (f.child path "ValueArgs").isSome) then
        throw "unrepresented ancestor application"
  let parents := boundsOf w sc
  let ps ← parameters w fi gs
  let bs ← parents.toList.mapM (application true)
  modify fun s => {s with program := {s.program with traits :=
    {name := traitName key, parameters := ps, bounds := bs} :: s.program.traits}}
  methodHeaders w (parents.toList.map (·.key) ++ rest) (key :: seen)

def methodBounds (w : World) (scope : TyScope) (roots : Array TraitApplication) :
    Except String (Array TraitApplication) := do
  let hasParents := roots.any fun root => (w.locate root.key).any fun (fi,n) =>
    let tf := w.files[fi]!
    let f := tf.src
    let nodes := ((f.child n "Bounds").map f.nodes).getD #[] ++
      (genericsOf w fi n).flatMap (·.boundNodes)
    nodes.any fun b =>
      let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
      match name with
      | some (.item k) => w.kinds[k]? == some "TraitItem"
      | _ => false
  if !hasParents then return roots
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  let run : Build (List Proverb.TraitApplication) := do
    methodHeaders w (roots.toList.map (·.key)) []
    roots.toList.mapM (application traitScope)
  let (applications,state) ← run.run {}
  Proverb.Generics.checkResolutionTermination state.program
  let mut out := #[]
  for bound in Proverb.Generics.declaredCandidates state.program applications do
    let some key := bound.name.dropPrefix? "source trait " | throw "unknown source trait"
    let receiver ← decode traitScope bound.receiver
    let arguments ← bound.types.mapM (decode traitScope)
    out := out.push {key := key.toString, receiver, arguments := arguments.toArray}
  return out

/-- Look up the qualifier in the caller's validated abstract bounds. -/
def inheritedBound (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (goal : TraitApplication) : Bool := Id.run do
  let .ok (program,s,_,[goal]) := build w [] scope declared #[goal] | return false
  return Proverb.Generics.boundEvidence program s goal

inductive RequirementFailure where
  | typeArgument (index : Nat)
  | copy (index : Nat)
  | discard (index : Nat)
  | bound (index : Nat)
  deriving BEq, Inhabited, Repr

/-- A missing requirement is distinct from unsupported query metadata.
Only a completely validated component can return a negative requirement verdict. -/
def checkRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (arguments : List (Ty × Bool × Bool)) (required : Array TraitApplication) :
    Except String (Option RequirementFailure) := do
  if arguments.isEmpty && required.isEmpty then return none
  let inputs := arguments.map (·.1)
  -- Primitive class evidence and the classes of a bare parameter are
  -- independent of the caller's named trait assumptions.
  let intrinsicClassesOnly := required.isEmpty && !inputs.isEmpty && inputs.all fun
    | .param _ | .int _ | .float _ | .char | .bool => true
    | _ => false
  let check (omitDeclared : Bool) : Except String (Option RequirementFailure) := do
    let (program,s,types,goals) ← build w inputs scope declared required omitDeclared
    for ((t,(_,copy,discard)),i) in (types.zip arguments).zipIdx do
      if !(Proverb.Generics.wellFormed program s t).isOk then return some (.typeArgument i)
      if copy || discard then
        let c ← Proverb.Generics.classes program s [] t
        if copy && !c.copy then return some (.copy i)
        if discard && !c.discard then return some (.discard i)
    for (goal,i) in goals.zipIdx do
      if !(Proverb.Generics.evidence program s goal).isOk then return some (.bound i)
    return none
  let result := check intrinsicClassesOnly
  if result.isOk || intrinsicClassesOnly || declared.isEmpty then return ← result
  -- Weakening preserves a successful derivation. A missing proof in the
  -- smaller scope cannot establish failure in the original scope.
  if let .ok none := check true then return none
  result

/-- Instantiate this implementation's prerequisites in the caller's scope.
The receiver match alone is insufficient evidence for any bound. -/
def comparisonPrerequisites (w : World) (scope : TyScope) (candidate : TraitInstance) (receiver : Ty) :
    Except String (List (Ty × Bool × Bool) × Array TraitApplication) := do
  if (w.files[candidate.file]!.src.child candidate.node "WhereClause").isSome ||
      !candidate.application.arguments.isEmpty || hasLogicalIndices w receiver then
    throw "unrepresented comparison implementation prerequisites"
  let sc : TyScope := {
    file := candidate.file, generics := candidate.generics
    selfTy := some candidate.application.receiver, traitContext := some candidate.application}
  discard <| (genericBounds w sc false).run {}
  let ps ← parameters w candidate.file candidate.generics
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  let (head,_) ← (encode false candidate.application.receiver).run {}
  let (actual,_) ← (encode traitScope receiver).run {}
  let some m := Proverb.Generics.matchType (ps.map (·.name)) [] head actual {} |
    throw "receiver does not match"
  if !m.equalities.isEmpty then throw "unrepresented comparison index obligations"
  let args ← ps.mapM fun p => do
    let some t := m.types.lookup p.name | throw "undetermined comparison parameter"
    decode traitScope t
  let subst := args.toArray
  let required := (boundsOf w sc).map fun b => {b with
    receiver := b.receiver.subst subst, arguments := b.arguments.map (·.subst subst)}
  return ((args.zip ps).map (fun (t,p) => (t,p.copy,p.discard)), required)

def callRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (callee : FnSig) (actual : Array Ty) : Except String (Option RequirementFailure) := do
  if actual.size != callee.generics.size then throw "unresolved generic argument count"
  if (w.files[callee.file]!.src.child callee.node "WhereClause").isSome then
    throw "unrepresented function prerequisites"
  let calleeScope : TyScope := {
    file := callee.file,generics := callee.generics
    selfTy := callee.owner,traitContext := callee.traitContext}
  let traitScope := callee.traitOwner.isSome
  let validate : Build Unit := do discard <| genericBounds w calleeScope traitScope
  discard <| validate.run {}
  let ps ← parameters w callee.file callee.generics
  let ps := ps.zipIdx.map fun (p,i) => {p with discard := if traitScope && i == 0 then false else p.discard}
  let arguments := actual.toList.zip ps |>.map fun (t,p) => (t,p.copy,p.discard)
  let required := callee.bounds.map fun b => {b with
    receiver := b.receiver.subst actual,arguments := b.arguments.map (·.subst actual)}
  checkRequirements w scope declared arguments required

#guard (decode false (.named (atomName "usize"))).toOption == some (.int "usize")
#guard (decode false (.named (atomName "u64"))).toOption == some (.int "u64")
#guard (decode true (.param "p0")).toOption == some (.param 1)
#guard (decode true (.param "Self")).toOption == some (.param 0)

end Reference.Types.Queries

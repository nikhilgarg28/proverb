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
/-- binder `k` of function `key`'s `Some` result (`gen.some.opaque`) -/
private def opaqueName (key : String) (k : Nat) := s!"source opaque {key} {k}"
/-- Marks an entry in the parameters of a function pointer type. -/
private def entryName (gives : Bool) := s!"source entry {gives}"
private def arrayName := "source array"
private def staticName := "source static"
private def numberName (n : Nat) := s!"source number {n}"
private def parameter (traitScope : Bool) (i : Nat) : String :=
  if traitScope && i == 0 then "Self" else s!"p{if traitScope then i-1 else i}"

inductive Dependency where
  | trait (key : String)
  | data (key : String)
  | tuple (arity : Nat)
  | entry (gives : Bool)
  | atom (name : String)
  | packageTy (name : String)
  | witness (name : String) (flags : Nat)
  | array
  | static
  | number (n : Nat)
  | arrow
  /-- an opaque type: a struct with no fields, of its bound's classes -/
  | opaque (key : String) (k : Nat)
  deriving BEq, Inhabited

structure BuildState where
  program : Proverb.Program := {}
  binders : List (List Ty) := []
  pending : List Dependency := []
  seen : List Dependency := []
  /-- the opaque types met, each at its arguments, whose bounds the query
  assumes (`gen.some.opaque`) -/
  opaques : List Ty := []
  recording : Bool := true
  /-- which generic arguments of a declaration are logical values -/
  logicalAt : String → List Bool := fun _ => []
  deriving Inhabited

private def start (w : World) : BuildState := {logicalAt := fun key =>
  ((w.adts[key]?).map fun a => a.generics.toList.map (·.kind == .logical)).getD []}

/-- The classes that a type argument is asked for. -/
structure Asked where
  copy : Bool := false
  discard : Bool := false
  send : Bool := false
  deriving BEq, Inhabited, Repr

abbrev Build := StateT BuildState (Except String)
private def require (d : Dependency) : Build Unit :=
  modify fun s => {s with pending := d :: s.pending}

/-- A logical argument of a type. A parameter keeps its name. Any other term
is an atom: selection ignores logical arguments (`gen.impl.coherence`), so
only an implementation's own parameter matches it. -/
private def logicalIndex (traitScope : Bool) : Ty → Proverb.Term
  | .param i => .var (parameter traitScope i)
  | .indexConst key => .var s!"source index {key}"
  | _ => .var "source index"

partial def encode (traitScope : Bool) (t : Ty) : Build Proverb.Ty := do
  match t with
  | .int name => require (.atom name); return .named (atomName name)
  | .float width => require (.atom s!"f{width}"); return .named (atomName s!"f{width}")
  | .char => require (.atom "char"); return .named (atomName "char")
  -- Core's own `str`, which has no fields and is not `Copy`
  | .str => require (.atom "str"); return .named (atomName "str")
  | .never => require (.atom "!"); return .named (atomName "!")
  -- the logic's own types, as atoms (`types.logical`)
  | .nat => require (.atom "Nat"); return .named (atomName "Nat")
  | .logicInt => require (.atom "Int"); return .named (atomName "Int")
  | .prop => require (.atom "Prop"); return .named (atomName "Prop")
  -- a proof, whose proposition says nothing of its type's classes
  | .proof => require (.atom "proof"); return .named (atomName "proof")
  | .arrow a b =>
    require .arrow
    return .apply "source arrow" [← encode traitScope a, ← encode traitScope b] []
  | .bool => return .bool
  | .tuple [] => return .unit
  | .tuple ts =>
    require (.tuple ts.length)
    return .apply (tupleName ts.length) (← ts.mapM (encode traitScope)) []
  -- an array's length and a const argument stand where a type argument does
  | .array t n =>
    require .array
    return .apply arrayName [← encode traitScope t, ← encode traitScope n] []
  | .static t =>
    require .static
    return .apply staticName [← encode traitScope t] []
  | .number n => require (.number n); return .named (numberName n)
  | .slice t => return .slice (← encode traitScope t)
  | .ptr t => return .ptr (← encode traitScope t)
  -- The package has the classes of its payload. Its hidden evidence is
  -- local to that payload and never enters the caller's assumptions.
  | .any bs body =>
    let name := "source package " ++ reprStr bs
    require (.packageTy name)
    let outer := (← get).binders
    modify fun s => {s with binders := bs :: outer}
    let payload ← encode traitScope body
    modify fun s => {s with binders := outer}
    return .apply name [payload] []
  | .bound depth i =>
    let some bs := (← get).binders[depth]? | throw "unbound package parameter"
    let some (.hidden _ flags) := bs[i]? | throw "unrepresented package parameter"
    let name := s!"source witness {depth} {i} {reprStr bs}"
    require (.witness name flags)
    return .apply name [] []
  | .fnPtr ps r foreign =>
    let lent (t : Ty) : Proverb.Mode × Ty := match t with
      | .lent t true => (.mut, t)
      | .lent t false => (.shr, t)
      | t => (.val, t)
    let params ← ps.mapM fun p => do
      let .entry t gives := p | return ((lent p).1, ← encode traitScope (lent p).2)
      require (.entry gives)
      return ((lent t).1, .apply (entryName gives) [← encode traitScope (lent t).2] [])
    let ret ← encode traitScope r
    return if foreign then .externFn params ret else .fnPtr params ret
  | .param i => return .param (parameter traitScope i)
  | .adt key args =>
    require (.data key)
    let logical := (← get).logicalAt key
    if logical.length != args.length then throw "source query has the wrong number of data arguments"
    let slots := args.zip logical
    let types ← (slots.filter (!·.2)).mapM fun (t,_) => encode traitScope t
    let indices := (slots.filter (·.2)).map fun (t,_) => logicalIndex traitScope t
    return .apply (dataName key) types indices
  | .assoc key member (receiver::args) =>
    require (.trait key)
    return .assoc (traitName key) (← encode traitScope receiver) (← args.mapM (encode traitScope)) [] member []
  | t@(.opaqueTy key k args) =>
    require (.opaque key k)
    if (← get).recording && !(← get).opaques.contains t then
      modify fun s => {s with opaques := s.opaques ++ [t]}
    return .apply (opaqueName key k) (← args.mapM (encode traitScope)) []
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
    -- a logical parameter (`k: Lifetime`) and a const one stand where a type
    -- argument does in this reference's types; their values are copied and
    -- dropped freely
    if g.kind != .type then return {name := parameter false i,copy := true,discard := true}
    let mut copy := false
    let mut discard := !g.maybeLinear
    let mut send := !g.maybeLocal
    for b in g.boundNodes do
      let some path := f.child b "PathType" | continue
      let some tok := (segments f path).1.back? | continue
      match tf.names[tok]? with
      -- a `Copy` type is `Discard` (`types.class.copy`)
      | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true; discard := true
      -- the nodes of a `where` clause come last: a class asked there holds
      -- although the declaration's own bound said `?`
      | some (.builtin _ "Discard") | some (.planned _ "Discard") => discard := !f.has b "Question"
      | some (.builtin _ "Send") | some (.planned _ "Send") => send := !f.has b "Question"
      | _ => pure ()
    return {name := parameter false i,copy := copy || g.copyClass,discard,send}

/-- Every written requirement is represented or stops the affected component.
An unsupported candidate is never dropped so that another candidate can win.
`logical` says that the receiver is known to be a logical type, so that
`Logical` asks nothing more of it. -/
private def bounds (w : World) (sc : TyScope) (receiver : Ty) (nodes : Array Nat)
    (traitScope : Bool) (logical := false) : Build (List Proverb.TraitApplication) := do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut result := []
  for b in nodes do
    let some path := f.child b "PathType" | throw "unrepresented bound"
    let some tok := (segments f path).1.back? | throw "unnamed bound"
    let isClass := match tf.names[tok]? with
      | some (.builtin _ name) | some (.planned _ name) => ["Copy","Discard","Send","Literal","Phantom"].contains name ||
        (logical && name == "Logical" && !f.has b "Question" && !f.has b "Bang")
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
    let args := (argNodes f (segments f path).2).map (readTy w sc)
    result := result ++ [← application traitScope {key,receiver,arguments := args}]
  return result

private def genericBounds (w : World) (sc : TyScope) (traitScope : Bool) (logical := false) :
    Build (List Proverb.TraitApplication) := do
  let mut result := []
  for i in [:sc.generics.size] do
    -- a logical parameter's type (`k: Lifetime`) is no requirement
    if sc.generics[i]!.kind != .type then continue
    result := result ++ (← bounds w sc (.param i) sc.generics[i]!.boundNodes traitScope logical)
  return result

/-- The trait bounds of a declaration's `where` clause, whatever their
receivers. A class of a parameter is among that parameter's bounds
(`genericsOf`, `collectFn`). One of any other type has no trait application,
so it stops the component. -/
private def whereBounds (w : World) (sc : TyScope) (decl : Nat) : Build (List Proverb.TraitApplication) := do
  let tf := w.files[sc.file]!
  let f := tf.src
  let mut result := []
  for p in ((f.child decl "WhereClause").map f.nodes).getD #[] do
    if f.kind p != "WherePred" then continue
    let some r := (f.nodes p).find? (fun c => isType (f.kind c)) | throw "unrepresented where predicate"
    let nodes := (((f.child p "Bounds").map f.nodes).getD #[]).filter (f.kind · == "Bound")
    for b in nodes do
      let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
      match name with
      | some (.builtin _ c) | some (.planned _ c) =>
        let ofParameter := match readTy w sc r with | .param _ => true | _ => false
        unless ofParameter && ["Copy","Discard","Send","Phantom"].contains c && !f.has b "Question" do
          throw "unrepresented class requirement in a where clause"
      | _ => pure ()
    result := result ++ (← bounds w sc (readTy w sc r) nodes false)
  return result

/-- Whether a `where` clause asks a class of another type than a parameter.
No query answers for such a declaration, as nothing records the condition. -/
def whereUnrepresented (w : World) (sc : TyScope) (decl : Nat) : Bool :=
  (whereBounds w sc decl).run (start w) matches .error _

/-- Which classes an associated type asks for. -/
def associatedClass (w : World) (fi n : Nat) : Asked := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut copy := false
  let mut discard := true
  let mut send := true
  for b in ((f.child n "Bounds").map f.nodes).getD #[] do
    let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin _ "Copy") | some (.planned _ "Copy") => copy := true
    | some (.builtin _ "Discard") | some (.planned _ "Discard") => if f.has b "Question" then discard := false
    | some (.builtin _ "Send") | some (.planned _ "Send") => if f.has b "Question" then send := false
    | _ => pure ()
  return {copy,discard,send}

/-- Only concrete receivers that carry their own logical evidence. -/
private partial def logicalReceiver (w : World) : Ty → Bool
  | .nat | .logicInt | .prop => true
  | .tuple ts => ts.all (logicalReceiver w)
  | .adt k _ => (w.adts[k]?).any fun a => hasClass w a.file a.node "Logical"
  | _ => false

/-- A trait's `Self` has no implicit `Discard`, but an explicit class bound
holds, and a `Copy` type is `Discard`. -/
private def selfDiscard (w : World) (fi : Nat) (g : Generic) : Bool :=
  let tf := w.files[fi]!
  g.boundNodes.any fun b =>
    let tok := (tf.src.child b "PathType").bind fun path => (segments tf.src path).1.back?
    !tf.src.has b "Question" && (tok.bind (tf.names[·]?)).any fun d => match d with
      | .builtin _ "Discard" | .planned _ "Discard" | .builtin _ "Copy" | .planned _ "Copy" => true
      | _ => false

/-- Keep original binder positions when separating types and value indices. -/
private def binders (w : World) (fi : Nat) (gs : Array Generic) (traitScope := false) :
    Except String (List Proverb.TypeParameter × List String) := do
  let slots := gs.zipIdx.filter fun (g, _) => g.kind != .logical
  let ps ← parameters w fi (slots.map Prod.fst)
  let indices := gs.zipIdx.filterMap fun (g,i) =>
    if g.kind == .logical then some (parameter traitScope i) else none
  let ps := (ps.zip slots.toList).map fun (p,g,i) =>
    let discard := if traitScope && i == 0 then selfDiscard w fi g else p.discard
    {p with name := parameter traitScope i, discard}
  return (ps, indices.toList)

/-- A type argument may itself be an indexed nominal. Match each slot
against the declaration before constructing the query type. In particular
a lifetime variable belongs to the index list, never the type list. -/
private partial def encodeArgument (w : World) (gs : Array Generic) (traitScope : Bool)
    (t : Ty) : Build Proverb.Ty := do
  let .adt key args := t | return ← encode traitScope t
  let some a := w.adts[key]? | throw "missing indexed declaration"
  if args.length != a.generics.size then return ← encode traitScope t
  let mut types := #[]
  let mut indices := #[]
  for g in a.generics, arg in args do
    if g.kind == .logical then
      let .param i := arg | throw "unrepresented index expression"
      unless gs[i]?.any (·.kind == .logical) do throw "missing logical binder"
      indices := indices.push (Proverb.Term.var (parameter traitScope i))
    else
      types := types.push (← encodeArgument w gs traitScope arg)
  require (.data key)
  return .apply (dataName key) types.toList indices.toList

/-- A direct nominal implementation head may bind value indices. Only
named logical binders have an exact term representation here. -/
private def implementationHead (w : World) (gs : Array Generic) (app : TraitApplication) :
    Build Proverb.TraitApplication := do
  if !gs.any (·.kind == .logical) then return ← application false app
  let .adt key args := app.receiver | throw "unrepresented indexed implementation"
  let some a := w.adts[key]? | throw "missing indexed declaration"
  if args.length != a.generics.size then throw "indexed implementation arity"
  require (.trait app.key)
  return {name := traitName app.key, receiver := ← encodeArgument w gs false app.receiver
          types := ← app.arguments.toList.mapM (encode false)}

/-- What a query says where it needs an implementation with a `where`
clause, or with a parameter that only a binding fixes: such a query is
answered by the search with a count instead (`Founded.search`). -/
def implementationRequirements : String := "unrepresented implementation requirements"

private def readTrait (w : World) (key : String) : Build Unit := do
  let some (fi,n) := w.locate key | throw "trait declaration is unavailable"
  let tf := w.files[fi]!
  let f := tf.src
  if f.kind n != "TraitItem" then throw "unrepresented trait declaration"
  let gs := genericsOf w fi n
  if gs.any (·.kind matches .const | .other) then throw "unrepresented const parameter of a trait"
  let ps ← parameters w fi gs
  let selfParam : Generic := {decl := f.elems.size,name := "Self",kind := .type, maybeLocal := traitLocal w key}
  let selfApp : TraitApplication := {
    key,receiver := .param 0
    arguments := (Array.range gs.size).map (fun i => .param (i+1))}
  let sc : TyScope := {file := fi,generics := #[selfParam] ++ gs,selfTy := some (.param 0),traitContext := some selfApp}
  let mut logicalSelf := false
  let mut supers := #[]
  for b in (((f.child n "Bounds").map f.nodes).getD #[]) do
    let path := f.child b "PathType"
    let name := (path.bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin _ "Logical") =>
      if f.has b "Question" || f.has b "Bang" || path.any (fun p => (f.nodes p).any
          (fun c => f.kind c == "ValueArgs" || (f.child c "GenericArgs").isSome)) then
        throw "unrepresented Logical requirement"
      logicalSelf := true
    | some (.builtin _ "Send") =>
      if !f.has b "Question" then throw "unrepresented trait Self class requirement"
    | some (.builtin ..) | some (.planned ..) => throw "unrepresented trait Self class requirement"
    | _ => supers := supers.push b
  let inherited ← bounds w sc (.param 0) supers true
  -- a `where` bound on another receiver (`where ModelOf<Self>:
  -- PartialOrder`) is checked of each implementation by its own rule
  -- (`core.check.impl.founded`) and assumed where the trait is
  -- (`impliedWhereBounds`); the solver keeps those on `Self`
  let mut inherited := inherited
  for p in ((f.child n "WhereClause").map f.nodes).getD #[] do
    if f.kind p != "WherePred" then continue
    let some r := (f.nodes p).find? (fun c => isType (f.kind c)) | continue
    if readTy w sc r != .param 0 then continue
    let nodes := (((f.child p "Bounds").map f.nodes).getD #[]).filter (f.kind · == "Bound")
    inherited := inherited ++ (← bounds w sc (.param 0) nodes true)
  let ordinary ← genericBounds w sc true
  let mut associated := []
  for a in ((f.child n "ItemList").map f.nodes).getD #[] do
    if f.kind a != "TypeItem" then continue
    if (f.child a "Generics").isSome || (f.child a "Params").isSome ||
        (f.child a "WhereClause").isSome || (f.nodes a).any (fun c => isType (f.kind c)) then
      throw "unrepresented associated declaration"
    let some tok := f.child a "Ident" | throw "unnamed associated type"
    let name := f.text tok
    let {copy,discard,send} := associatedClass w fi a
    let receiver := Ty.assoc key name (.param 0 :: selfApp.arguments.toList)
    let promised ← bounds w sc receiver (((f.child a "Bounds").map f.nodes).getD #[]) true
    associated := associated ++ [{name,copy,discard,send,bounds := promised : Proverb.AssociatedDecl}]
  modify fun s => {s with program := {s.program with traits := s.program.traits ++ [
    {name := traitName key,send := !traitLocal w key,parameters := ps,bounds := inherited ++ ordinary,associated,typed := isTyped w key}]}}
  -- Scan all implementations of this declaration, including unused ones.
  for (source,n) in w.implSites.getD key #[] do
    let f := w.files[source]!.src
    let ts := (f.nodes n).filter (fun c => isType (f.kind c))
    let some path := ts[0]? | continue
    if (f.child n "WhereClause").isSome || (f.child path "ValueArgs").isSome then throw implementationRequirements
    let gs := genericsOf w source n
    let (ps,indices) ← binders w source gs
    let sc : TyScope := {file := source,generics := gs,selfTy := none}
    let some selfNode := ts[1]? | throw "missing implementation receiver"
    let receiver := readTy w sc selfNode
    -- Check every candidate, even one unrelated to the selected type.
    if logicalSelf && !logicalReceiver w receiver then
      throw "unrepresented logical receiver"
    -- omitted arguments take the trait's defaults, as `impl Sum for Nat`
    -- is `impl Sum<Nat> for Nat`
    let arguments := readTraitArguments w sc key (argNodes f (segments f path).2) receiver
    let app : TraitApplication := {key,receiver,arguments}
    let sc := {sc with selfTy := some receiver,traitContext := some app}
    let named := (receiver :: arguments.toList).flatMap parameterNames
    if (declarationEqualities w sc n).any fun e =>
        match e.value with | .param i => !named.contains i | _ => false then
      throw implementationRequirements
    let head ← implementationHead w gs app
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
      {name := s!"source implementation {source}:{n}",parameters := ps,indices,application := head,bounds := requirements,associated := definitions}]}}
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
      a.fields.any (fun field => match field.ty with | .adt "Share" [_] => true | _ => false) then
    let scope : TyScope := {file := a.file, generics := a.generics, selfTy := none}
    let ps ← parameters w a.file a.generics
    let requirements ← genericBounds w scope false
    modify fun s => {s with program := {s.program with genericPermissions :=
      s.program.genericPermissions ++ [{name := dataName key,parameters := ps,bounds := requirements}]}}
    return
  -- a proof or a logical value field (`captured: ModelOf<T>`) holds nothing
  -- at run time and is copied and dropped freely: it adds no class
  -- requirement; a permission field is not represented
  let holdsNothing (fl : Field) : Bool := fl.logical && match fl.ty with
    | .nat | .logicInt | .prop | .arrow .. | .snap _ | .proof => true
    | .assoc k _ _ => w.lang.get? "model" == some k
    | .adt k _ => (w.adts[k]?).any fun d => hasClass w d.file d.node "Logical"
    | _ => false
  if a.kind == "UnionItem" || a.fields.any (fun fl => fl.logical && !holdsNothing fl) then
    throw "unrepresented data class dependencies"
  -- a type whose own `drop` asks for nothing and gives nothing is `Discard`
  -- whatever its fields are, and with any other it is not
  -- (`values.drop.discard`); its `Drop` holds at every instance, since it is
  -- written at the type's own parameters and bounds
  let own := (w.lang.get? "drop").bind fun drop => (w.implSites.getD drop #[]).find? fun (fi,n) =>
    let f := w.files[fi]!.src
    let sc : TyScope := {file := fi,generics := genericsOf w fi n,selfTy := none}
    ((f.nodes n).filter (fun c => isType (f.kind c)))[1]?.any fun selfNode =>
      match readTy w sc selfNode with
      | .adt owner _ => owner == key
      | _ => false
  let drops := own.any fun (fi,n) =>
    let f := w.files[fi]!.src
    let sc : TyScope := {file := fi,generics := genericsOf w fi n,selfTy := none}
    let items := (((f.child n "ItemList").map f.nodes).getD #[]).filter (f.kind · == "TypeItem")
    items.all fun a => ((f.nodes a).find? (fun c => isType (f.kind c))).any fun t =>
      readTy w sc t matches .tuple []
  let linear := linear || (own.isSome && !drops)
  let sc : TyScope := {file := a.file,generics := a.generics,selfTy := some (.adt key ((List.range a.generics.size).map Ty.param))}
  if (f.child a.node "Params").isSome then throw "unrepresented data requirements"
  -- `Literal` (`types.class.literal`), `Phantom` (`types.class.phantom`)
  -- and `Ambient` are structural classes
  -- checked on the declaration itself: they ask nothing of the data's other
  -- classes
  let written := (((f.child a.node "Bounds").map f.nodes).getD #[]).filter fun b =>
    !representedDerive w a.file b && (f.has b "Bang" ||
      !(((f.child b "PathType").bind (fun p => (segments f p).1.back?)).any fun t =>
        match tf.names[t]? with
        | some (.builtin _ "Literal") | some (.planned _ "Literal") |
          some (.builtin _ "Phantom") | some (.planned _ "Phantom") |
          some (.builtin _ "Ambient") | some (.planned _ "Ambient") => true
        | some (.builtin _ "Logical") => hasClass w a.file a.node "Logical"
        | _ => false))
  discard <| bounds w sc (sc.selfTy.getD .unknown) written false
  for b in written do
    let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
    match name with
    | some (.builtin _ "Copy") | some (.planned _ "Copy") |
      some (.builtin _ "Discard") | some (.planned _ "Discard") => pure ()
    | _ => throw "unrepresented data class requirement"
  let (ps,indices) ← binders w a.file a.generics
  -- `T: Logical` is asked of each argument where the type is written, and
  -- adds nothing to the data's other classes
  let requirements ← genericBounds w sc false (logical := true)
  let requirements := requirements ++ (← whereBounds w sc a.node)
  let fields := (a.fields.toList.filter (!·.logical)).map (fun f => (f.name,f.ty)) ++
    a.variants.toList.flatMap (fun (v,ts) => ts.zipIdx.map (fun (t,i) => (s!"{v}:{i}",t)))
  let fields ← fields.mapM fun (n,t) => do return (n,← encode false t)
  -- a permission is over its type arguments (`types.owner`)
  let over : Proverb.Over := if hasClass w a.file a.node "Phantom" then .arguments else .nothing
  modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [{
    oneThread := w.lang.get? "one_thread" == some key || a.tied,over,parameters := ps,indices,bounds := requirements,definition := {name := dataName key,fields,copy := a.copy,linear,drops}}]}}

private partial def finish (w : World) : Build Unit := do
  let s ← get
  let d::rest := s.pending | return
  set {s with pending := rest}
  if s.seen.contains d then finish w else do
    modify fun s => {s with seen := d :: s.seen}
    match d with
    | .trait key => readTrait w key
    | .data key => readData w key
    | .packageTy name =>
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := [{name := "body", discard := false, send := false}]
         definition := {name, fields := [("payload", .param "body")], copy := true, plain := true}}]}}
    | .witness name flags =>
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := [], oneThread := flags &&& hiddenLocal != 0
         definition := {name, fields := [], copy := flags &&& hiddenCopy != 0, linear := flags &&& hiddenLinear != 0}}]}}
    | .atom name => modify fun s => {s with program := {s.program with structs :=
        s.program.structs ++ [{name := atomName name,fields := [],copy := name != "str",plain := true}]}}
    | .number n => modify fun s => {s with program := {s.program with structs :=
        s.program.structs ++ [{name := numberName n,fields := [],copy := true,plain := true}]}}
    | .array =>
      -- its classes are its elements'
      let ps := (List.range 2).map fun i => ({name := parameter false i,discard := false,send := false} : Proverb.TypeParameter)
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := ps,definition := {
          name := arrayName,fields := [("0",.param (parameter false 0))],copy := true,plain := true}}]}}
    | .static =>
      -- a handle is `Copy`, whatever it leads to (`types.static`)
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [{
        parameters := [{name := parameter false 0,discard := false}],
        definition := {name := staticName,fields := [],copy := true}}]}}
    | .arrow =>
      -- Logical functions retain the domain and codomain for matching.
      -- Their representation has no runtime fields or class requirements.
      let ps := (List.range 2).map fun i => ({name := parameter false i,discard := false,send := false} : Proverb.TypeParameter)
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := ps,definition := {name := "source arrow",fields := [],copy := true}}]}}
    -- its classes are its bound's (`gen.some.type`)
    | .opaque key k =>
      let some i := w.fnOf[key]? | throw "unknown source opaque type"
      let sig := w.fns[i]!
      let some o := sig.opaques[k]? | throw "unknown source opaque type"
      let ps ← parameters w sig.file sig.generics
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {oneThread := o.maybeLocal,parameters := ps,definition := {name := opaqueName key k,fields := [],copy := o.copy,linear := o.maybeLinear}}]}}
    | .tuple n =>
      let ps := (List.range n).map fun i => ({name := parameter false i,discard := false,send := false} : Proverb.TypeParameter)
      let fs := (List.range n).map fun i => (toString i,Proverb.Ty.param (parameter false i))
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := ps,definition := {name := tupleName n,fields := fs,copy := true,plain := true}}]}}
    | .entry gives =>
      modify fun s => {s with program := {s.program with genericStructs := s.program.genericStructs ++ [
        {parameters := [{name := parameter false 0,discard := false,send := false}]
         definition := {name := entryName gives,fields := [("0",.param (parameter false 0))]
                        copy := true,plain := true}}]}}
    finish w

/-- Whether some trait of the program requires itself, through the traits
its bounds require (`core.check.trait.acyclic`, reported as `P0247`): no
query runs over such a program. -/
def requiresItself (p : Proverb.Program) : Bool := Id.run do
  let edges : Std.HashMap String (List String) := p.traits.foldl (init := {}) fun m t =>
    m.insert t.name (t.bounds.map (·.name))
  for t in p.traits do
    let mut seen : Std.HashSet String := {}
    let mut todo := edges.getD t.name []
    while !todo.isEmpty && !seen.contains t.name do
      let next := todo.filter (!seen.contains ·)
      seen := next.foldl (·.insert ·) seen
      todo := next.flatMap (edges.getD · [])
    if seen.contains t.name then return true
  return false

/-- The bounds of each opaque type the query met, at its arguments: what
the query may assume of it (`gen.some.opaque`). The bound is written at the
function's own parameters; the opaque types it meets there are not the
query's. -/
private def scopeOpaques (w : World) (traitScope : Bool) : Build (List Proverb.TraitApplication) := do
  let mut out := []
  let mut next := 0
  while next < (← get).opaques.length do
    let t := (← get).opaques[next]!
    next := next + 1
    let .opaqueTy key k args := t | continue
    let some i := w.fnOf[key]? | throw "unknown source opaque type"
    let some o := w.fns[i]!.opaques[k]? | throw "unknown source opaque type"
    let a := args.toArray
    modify fun s => {s with recording := false}
    for b in o.bounds do
      out := out ++ [← application traitScope
        {b with receiver := b.receiver.subst a, arguments := b.arguments.map (·.subst a)}]
    modify fun s => {s with recording := true}
  return out

/-- Validate the complete reachable query component before any recursive query. -/
def build (w : World) (types : List Ty) (scope : TyScope) (declared : Array TraitApplication)
    (required : Array TraitApplication := #[]) (omitDeclared := false) (definedClasses := true) :
    Except String (Proverb.Program × Proverb.Generics.Scope × List Proverb.Ty × List Proverb.TraitApplication) := do
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  -- For intrinsic class queries keep the original binder numbers. A
  -- logical value never supplies a type parameter, including in the
  -- caller. A type use of its number must therefore fail well-formedness.
  if omitDeclared then discard <| (genericBounds w scope traitScope).run (start w)
  let run : Build (Proverb.Generics.Scope × List Proverb.Ty × List Proverb.TraitApplication) := do
    let args ← types.mapM (encodeArgument w scope.generics traitScope)
    let requirements ← if omitDeclared then pure [] else declared.toList.mapM (application traitScope)
    let goals ← required.toList.mapM (application traitScope)
    let requirements := requirements ++ (← scopeOpaques w traitScope)
    unless omitDeclared do discard <| genericBounds w scope traitScope
    let (ps,_) ← binders w scope.file scope.generics traitScope
    finish w
    return ({parameters := ps,bounds := requirements},args,goals)
  let ((s,args,goals),state) ← run.run (start w)
  let state := {state with program := Proverb.Generics.withReached state.program}
  Proverb.Generics.coherent state.program.impls
  if requiresItself state.program then throw "a trait requires itself"
  -- an associated type defined against its rule is not worked out
  -- (`core.check.impl.founded.assoc`, reported as `P0236`)
  let some rejected := w.invalidAssociated | throw "implementation forms have not been checked"
  if state.program.traits.any (fun t => rejected.any (traitName · == t.name)) then
    throw "an associated type defined against its rule"
  Proverb.Generics.checkDeclarations state.program definedClasses
  return (state.program,s,args,goals)

partial def decode (traitScope : Bool) (t : Proverb.Ty) : Except String Ty := do
  match t with
  | .named n =>
    if n.startsWith "source number " then
      let some n := (n.drop "source number ".length).toString.toNat? | throw "unknown source number"
      return .number n
    if !n.startsWith "source primitive " then throw "unknown source atom"
    let name := (n.drop "source primitive ".length).toString
    if intNames.contains name then return .int name
    match name with
    | "f32" => return .float 32
    | "f64" => return .float 64
    | "char" => return .char
    | "!" => return .never
    | "Nat" => return .nat
    | "Int" => return .logicInt
    | "Prop" => return .prop
    | "proof" => return .proof
    | "str" => return .str
    | _ => throw "unknown source atom"
  | .bool => return .bool
  | .unit => return .tuple []
  | .param n =>
    if n == "Self" && traitScope then return .param 0
    if !n.startsWith "p" then throw "unknown source parameter"
    let some i := (n.drop 1).toString.toNat? | throw "unknown source parameter"
    return .param (if traitScope then i+1 else i)
  | .ptr u => return .ptr (← decode traitScope u)
  | .fnPtr ps r => pointer ps r false
  | .externFn ps r => pointer ps r true
  | .slice u => return .slice (← decode traitScope u)
  | .apply n args [] =>
    let args ← args.mapM (decode traitScope)
    if n == "source arrow" then
      let [a,b] := args | throw "wrong source arrow arity"
      return .arrow a b
    if n == arrayName then
      let [a,b] := args | throw "wrong source array arity"
      return .array a b
    if n == staticName then
      let [a] := args | throw "wrong source static arity"
      return .static a
    if n.startsWith "source data " then return .adt (n.drop "source data ".length).toString args
    if n.startsWith "source opaque " then
      match ((n.drop "source opaque ".length).toString.splitOn " ") with
      | [key, k] => match k.toNat? with
        | some k => return .opaqueTy key k args
        | none => throw "unknown source opaque type"
      | _ => throw "unknown source opaque type"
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
where
  pointer (ps : List (Proverb.Mode × Proverb.Ty)) (r : Proverb.Ty) (foreign : Bool) :
      Except String Ty := do
    let params ← ps.mapM fun (m, u) => do
      let (u, gives) := match u with
        | .apply n [t] [] =>
          if n == entryName false then (t, some false)
          else if n == entryName true then (t, some true) else (u, none)
        | _ => (u, none)
      let t ← decode traitScope u
      let t := match m with
        | .val => t
        | .shr => Ty.lent t false
        | .mut => Ty.lent t true
      return match gives with
        | some g => Ty.entry t g
        | none => t
    return .fnPtr params (← decode traitScope r) foreign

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
private partial def methodHeaders (w : World) (pending seen : List String) : Build Bool := do
  let key :: rest := pending | return true
  if seen.contains key then return ← methodHeaders w rest seen
  let some (fi,n) := w.locate key | throw "trait declaration unavailable"
  let f := w.files[fi]!.src
  let gs := genericsOf w fi n
  let selfParam : Generic := {
    decl := f.elems.size, name := "Self", kind := .type, maybeLocal := traitLocal w key
    boundNodes := ((f.child n "Bounds").map f.nodes).getD #[]}
  let selfApp : TraitApplication := {
    key, receiver := .param 0
    arguments := (Array.range gs.size).map fun i => .param (i+1)}
  let sc : TyScope := {
    file := fi, generics := #[selfParam] ++ gs
    selfTy := some (.param 0), traitContext := some selfApp}
  -- Logical indices cannot pass through the type-only query. Keep the
  -- source applications for the entire chain, including the Self bound.
  if gs.any (·.kind != .type) then return false
  if (f.child n "WhereClause").isSome then return false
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

/-- What the bounds require, transitively: the traits a trait requires never
lead back to it (`core.check.trait.acyclic`), so this ends; a reported cycle
is cut off past 256 requirements. -/
private partial def closeBounds (p : Proverb.Program) :
    List Proverb.TraitApplication → List Proverb.TraitApplication → Except String (List Proverb.TraitApplication)
  | [], seen => .ok seen
  | b :: rest, seen =>
    if seen.contains b then closeBounds p rest seen
    else if seen.length ≥ 256 then .error "requirements without end"
    else
      let more := match p.traits.find? (·.name == b.name) with
        | none => []
        | some d => d.bounds.map (Proverb.Generics.substApplication
            (("Self",b.receiver)::((d.parameters.map (·.name)).zip b.types))
            (d.indices.zip b.indices))
      closeBounds p (rest ++ more) (b :: seen)

/-- A where clause can put a bound on a different receiver. Instantiate
each prerequisite in the scope of its own trait, preserving those receivers
and the order of the original bounds. -/
private def closeSourceBounds (w : World) (roots : Array TraitApplication) :
    Except String (Array TraitApplication) := do
  let mut out := roots
  for i in [:256] do
    if h : i < out.size then
      if out.size > 256 then throw "requirements without end"
      let b := out[i]
      let args := #[b.receiver] ++ b.arguments
      for parent in traitRequirements w b.key do
        let app := {parent with
          receiver := parent.receiver.subst args
          arguments := parent.arguments.map (·.subst args)}
        if !out.contains app then out := out.push app
    else return out
  if out.size > 256 then throw "requirements without end"
  return out

def methodBounds (w : World) (scope : TyScope) (roots : Array TraitApplication) :
    Except String (Array TraitApplication) := do
  let hasParents := roots.any fun root => (w.locate root.key).any fun (fi,n) =>
    let tf := w.files[fi]!
    let f := tf.src
    let nodes := ((f.child n "Bounds").map f.nodes).getD #[] ++
      (genericsOf w fi n).flatMap (·.boundNodes)
    (f.child n "WhereClause").isSome || nodes.any fun b =>
      let name := ((f.child b "PathType").bind (fun p => (segments f p).1.back?)).bind (fun t => tf.names[t]?)
      match name with
      | some (.item k) => w.kinds[k]? == some "TraitItem"
      | _ => false
  if !hasParents then return roots
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  let (simple,state) ← (methodHeaders w (roots.toList.map (·.key)) []).run (start w)
  unless simple do return ← closeSourceBounds w roots
  let (applications,state) ← (roots.toList.mapM (application traitScope)).run state
  let mut out := #[]
  for bound in ← closeBounds state.program applications [] do
    let some key := bound.name.dropPrefix? "source trait " | throw "unknown source trait"
    let receiver ← decode traitScope bound.receiver
    let arguments ← bound.types.mapM (decode traitScope)
    out := out.push {key := key.toString, receiver, arguments := arguments.toArray}
  return out

/-- Only overlapping heads need selection beyond inherited evidence. -/
def qualifiedEvidence (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (goal : TraitApplication) (selectImpl : Bool) : Bool := Id.run do
  -- A declared supertrait already supplies evidence, even when an
  -- unrelated impl has a const parameter the full query cannot encode.
  if let .ok inherited := methodBounds w scope declared then
    if inherited.contains goal then return true
  let .ok (program,s,_,[goal]) := build w [] scope declared #[goal] | return false
  if selectImpl then return (Proverb.Generics.evidence program s goal).isOk
  return Proverb.Generics.boundEvidence program s goal

inductive RequirementFailure where
  | typeArgument (index : Nat)
  | copy (index : Nat)
  | discard (index : Nat)
  | send (index : Nat)
  | bound (index : Nat)
  deriving BEq, Inhabited, Repr

/-- Whether the values of a type can be written out in full
(`types.class.literal`), where `params` says it of the type parameters in
scope; `none` where that is not known here. -/
partial def literalType (w : World) (params : Array Bool) : Ty → Option Bool
  | .int _ | .float _ | .bool | .char | .str | .static _ => some true
  | .tuple parts => all parts
  | .array elem _ | .slice elem => literalType w params elem
  | .adt key args => do
    let a ← w.adts[key]?
    if !hasClass w a.file a.node "Literal" then return false
    all ((a.fields.toList.map (·.ty) ++ a.variants.toList.flatMap (·.2)).map
      (·.subst args.toArray))
  | .param i => params[i]?
  | .assoc .. | .unknown | .error | .var _ => none
  | _ => some false
where
  all (parts : List Ty) : Option Bool :=
    parts.foldlM (fun ok t => (literalType w params t).map (ok && ·)) true

/-- Which of a declaration's parameters are bounded by `Literal`. -/
def literalParams (w : World) (sc : TyScope) : Array Bool :=
  let tf := w.files[sc.file]!
  sc.generics.map fun g => g.boundNodes.any fun b =>
    (((tf.src.child b "PathType").bind fun p => (segments tf.src p).1.back?).bind
      (tf.names[·]?)).any fun
      | .builtin _ "Literal" | .planned _ "Literal" => true
      | _ => false

/-- Whether the bounds `nodes`, written in file `fi`, name the class `c`. -/
def namesClass (w : World) (fi : Nat) (nodes : Array Nat) (c : String) : Bool :=
  let tf := w.files[fi]!
  nodes.any fun b => !tf.src.has b "Question" &&
    (((tf.src.child b "PathType").bind fun p => (segments tf.src p).1.back?).bind
      (tf.names[·]?)).any fun
      | .builtin _ n | .planned _ n => n == c
      | _ => false

/-- Whether the bounds `nodes`, written in file `fi`, give up the class `c`,
as `?Discard` does. -/
def waives (w : World) (fi : Nat) (nodes : Array Nat) (c : String) : Bool :=
  let tf := w.files[fi]!
  nodes.any fun b => tf.src.has b "Question" &&
    (((tf.src.child b "PathType").bind fun p => (segments tf.src p).1.back?).bind
      (tf.names[·]?)).any fun
      | .builtin _ n | .planned _ n => n == c
      | _ => false

/-- Whether an associated type is declared `Phantom`, or `Logical`. -/
def phantomAssociated (w : World) (key member : String) : Option Bool := do
  let (fi, n) ← w.locate key
  let f := w.files[fi]!.src
  let items ← f.child n "ItemList"
  let a ← (f.nodes items).find? fun a =>
    f.kind a == "TypeItem" && (f.child a "Ident").map f.text == some member
  let bs := ((f.child a "Bounds").map f.nodes).getD #[]
  return namesClass w fi bs "Phantom" || namesClass w fi bs "Logical"

/-- Whether a type has no runtime representation (`types.class.phantom`),
where `params` says it of the type parameters in scope; `none` where that
is not known here. A declaration's own check says it of its parts. -/
partial def phantomType (w : World) (params : Array Bool) : Ty → Option Bool
  | .nat | .logicInt | .prop | .proof | .arrow .. | .snap _ | .never => some true
  | .tuple parts => parts.foldlM (fun ok t => (phantomType w params t).map (ok && ·)) true
  | .array elem _ => phantomType w params elem
  | .adt key _ => do
    let a ← w.adts[key]?
    return hasClass w a.file a.node "Phantom" || hasClass w a.file a.node "Logical"
  | .assoc key member _ =>
    if w.lang.get? "model" == some key then some true else phantomAssociated w key member
  | .param i => params[i]?
  | .int _ | .float _ | .bool | .char | .str | .ptr _ | .static _ | .slice _ | .fnPtr .. => some false
  | _ => none

/-- Which of a declaration's parameters are bounded by `Phantom`, or by
`Logical`. -/
def phantomParams (w : World) (sc : TyScope) : Array Bool :=
  sc.generics.map fun g =>
    namesClass w sc.file g.boundNodes "Phantom" || namesClass w sc.file g.boundNodes "Logical"

/-- A missing requirement is distinct from unsupported query metadata.
Only a completely validated component can return a negative requirement verdict. -/
partial def checkRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (arguments : List (Ty × Asked)) (required : Array TraitApplication)
    (definedClasses := true) : Except String (Option RequirementFailure) := do
  if arguments.isEmpty && required.isEmpty then return none
  let inputs := arguments.map (·.1)
  -- A class query with no assumptions has no trait environment to import.
  -- Primitive and bare parameter classes are independent of it as well.
  let intrinsicClassesOnly := required.isEmpty && (declared.isEmpty || inputs.all fun
    | .param _ | .int _ | .float _ | .char | .bool => true
    | _ => false)
  let check (omitDeclared : Bool) : Except String (Option RequirementFailure) := do
    let (program,s,types,goals) ← build w inputs scope declared required omitDeclared definedClasses
    for ((t,(_,asked)),i) in (types.zip arguments).zipIdx do
      if !(Proverb.Generics.wellFormed program s t).isOk then return some (.typeArgument i)
      if asked.copy || asked.discard then
        let c ← Proverb.Generics.classes program s [] t
        if asked.copy && !c.copy then return some (.copy i)
        if asked.discard && !c.discard then return some (.discard i)
      if asked.send then
        if !(← Proverb.Generics.hasSend program (program.reached.getD []) s t) then return some (.send i)
    for (goal,i) in goals.zipIdx do
      if !(Proverb.Generics.evidence program s goal).isOk then return some (.bound i)
    return none
  let result := check intrinsicClassesOnly
  if result.isOk then return ← result
  -- The declaration in error may be one that holds this very argument
  -- (`struct Tree { inside: Dir<Tree> }`). An argument lacks its class
  -- whatever else is wrong.
  if definedClasses then
    match checkRequirements w scope declared arguments #[] false with
    | .ok (some (.typeArgument _)) | .ok (some (.bound _)) => pure ()
    | .ok (some lacking) => return some lacking
    | _ => pure ()
  if intrinsicClassesOnly || declared.isEmpty then return ← result
  -- Weakening preserves a successful derivation. A missing proof in the
  -- smaller scope cannot establish failure in the original scope.
  if let .ok none := check true then return none
  result

/-- Instantiate this implementation's prerequisites in the caller's scope.
The receiver match alone is insufficient evidence for any bound. -/
def comparisonPrerequisites (w : World) (scope : TyScope) (candidate : TraitInstance) (receiver : Ty) :
    Except String (List (Ty × Asked) × Array TraitApplication) := do
  if (w.files[candidate.file]!.src.child candidate.node "WhereClause").isSome ||
      !candidate.application.arguments.isEmpty || hasLogicalIndices w receiver then
    throw "unrepresented comparison implementation prerequisites"
  let sc : TyScope := {
    file := candidate.file, generics := candidate.generics
    selfTy := some candidate.application.receiver, traitContext := some candidate.application}
  discard <| (genericBounds w sc false).run (start w)
  let ps ← parameters w candidate.file candidate.generics
  let traitScope := scope.traitContext.any (fun a => a.receiver == .param 0 &&
    scope.generics[0]?.any (·.name == "Self"))
  let (head,_) ← (encode false candidate.application.receiver).run (start w)
  let (actual,_) ← (encode traitScope receiver).run (start w)
  let some m := Proverb.Generics.matchType (ps.map (·.name)) [] head actual {} |
    throw "receiver does not match"
  if !m.equalities.isEmpty then throw "unrepresented comparison index obligations"
  let args ← ps.mapM fun p => do
    let some t := m.types.lookup p.name | throw "undetermined comparison parameter"
    decode traitScope t
  let subst := args.toArray
  let required := (boundsOf w sc).map fun b => {b with
    receiver := b.receiver.subst subst, arguments := b.arguments.map (·.subst subst)}
  return ((args.zip ps).map (fun (t,p) => (t,({copy := p.copy,discard := p.discard,send := p.send} : Asked))), required)

private def applicationRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (calleeScope : TyScope) (traitScope : Bool) (requirements : Array TraitApplication)
    (actual : Array Ty) : Except String (Option RequirementFailure) := do
  let validate : Build Unit := do discard <| genericBounds w calleeScope traitScope
  discard <| validate.run (start w)
  let ps ← parameters w calleeScope.file calleeScope.generics
  let ps := match ps, calleeScope.generics[0]? with
    | p :: rest, some g => (if traitScope then {p with discard := selfDiscard w calleeScope.file g} else p) :: rest
    | ps, _ => ps
  -- a logical argument (`k` of `Alive<k>`) is not a type with a class
  let arguments := (actual.toList.zip ps).zip calleeScope.generics.toList
    |>.filter (·.2.kind != .logical)
    |>.map fun ((t,p),_) => (t,({copy := p.copy,discard := p.discard,send := p.send} : Asked))
  for (literal,i) in (literalParams w calleeScope).toList.zipIdx do
    if !literal then continue
    match literalType w (literalParams w scope) (actual[i]?.getD .unknown) with
    | some true => pure ()
    | some false => return some (.bound i)
    | none => throw "whether a type is Literal is not known"
  for (g,i) in calleeScope.generics.toList.zipIdx do
    if !namesClass w calleeScope.file g.boundNodes "Phantom" then continue
    match phantomType w (phantomParams w scope) (actual[i]?.getD .unknown) with
    | some true => pure ()
    | some false => return some (.bound i)
    | none => throw "whether a type is Phantom is not known"
  -- every type meets `Model` (`types.logical.model`): it asks nothing
  let required := (requirements.filter fun b => !metByEvery w b.key).map fun b => {b with
    receiver := b.receiver.subst actual,arguments := b.arguments.map (·.subst actual)}
  -- A bound on a caller parameter already supplies its dictionary. Looking
  -- for concrete implementations here would pull unrelated declarations
  -- into the query. Still check the actual types and their class constraints.
  let pending := required.filter fun goal =>
    match goal.receiver with
    | .param _ =>
      -- An exact declared application also supplies evidence when its
      -- arguments are caller parameters or primitives. Never match a
      -- placeholder for an index or an unresolved argument by equality.
      let rigid := goal.arguments.all fun
        | .param _ | .int _ | .float _ | .char | .bool => true
        | _ => false
      !rigid || !declared.contains goal
    | _ => true
  -- Model is total on type parameters. For an unconstrained class
  -- query this projection is well formed directly, without importing
  -- every implementation of Model into the source query. The caller
  -- still checks the selected implementation's trait prerequisites.
  if pending.isEmpty && !arguments.isEmpty && arguments.all (fun
      | (.assoc key "M" [.param i], {copy := false, discard := false, send := _}) =>
        w.lang.get? "model" == some key && scope.generics[i]?.any (·.kind == .type)
      | _ => false) then return none
  checkRequirements w scope declared arguments pending

/-- Class requirements of an implementation already selected by the
header checker. Its trait prerequisites are checked recursively there. -/
def instanceClasses (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (i : TraitInstance) (args : Array Ty) : Bool :=
  let sc : TyScope := {
    file := i.file, generics := i.generics,
    selfTy := some i.application.receiver, traitContext := some i.application}
  let tf := w.files[i.file]!
  let f := tf.src
  let represented := ((f.child i.node "WhereClause").map f.nodes).getD #[] |>.all fun p =>
    let ofParameter := (f.child p "PathType").any fun t => match readTy w sc t with | .param _ => true | _ => false
    ((f.child p "Bounds").map f.nodes).getD #[] |>.all fun b =>
      let tok := (f.child b "PathType").bind fun t => (segments f t).1.back?
      match tok.bind (fun n => tf.names[n]?) with
      | some (.item key) => w.kinds[key]? == some "TraitItem"
      | some (.builtin _ c) | some (.planned _ c) =>
        ofParameter && ["Copy","Discard","Send","Phantom"].contains c && !f.has b "Question"
      | _ => false
  -- The matched head and the recursive prerequisites keep all arguments.
  -- Only type parameters carry Copy or Discard obligations. Project them
  -- together with their actuals, keeping each original binder for bounds.
  let classes := (i.generics.zip args).filter fun (g, _) => g.kind != .logical
  let classScope := { sc with generics := classes.map Prod.fst }
  represented && args.size == i.generics.size &&
    match applicationRequirements w scope declared classScope false #[] (classes.map Prod.snd) with
  | .ok none => true
  | _ => false

def callRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (callee : FnSig) (actual : Array Ty) : Except String (Option RequirementFailure) := do
  if actual.size != callee.generics.size then throw "unresolved generic argument count"
  -- Preserve the full declaration and inferred arguments. Only the
  -- ordinary requirement query can omit unused receiver value indices.
  let arity := callee.generics.size - callee.unusedIndices
  let calleeScope : TyScope := {
    file := callee.file,generics := callee.generics.extract 0 arity
    selfTy := callee.owner,traitContext := callee.traitContext}
  let traitScope := callee.traitOwner.isSome
  discard <| (whereBounds w {calleeScope with generics := callee.generics} callee.node).run (start w)
  -- a call of such a function is not compared yet
  if calleeScope.generics.any (·.kind == .logical) then
    throw "logical parameters are not represented in this source query"
  applicationRequirements w scope declared calleeScope traitScope callee.bounds (actual.extract 0 arity)

/-- Check the supplied arguments independently of the nominal's field representation.
For example the implicit Discard requirement applies even to an empty enum. -/
def nominalRequirements (w : World) (scope : TyScope) (declared : Array TraitApplication)
    (a : Adt) (actual : Array Ty) : Except String (Option RequirementFailure) := do
  let sc : TyScope := {file := a.file, generics := a.generics, selfTy := none}
  let (written,_) ← (whereBounds w sc a.node).run (start w)
  if actual.size != a.generics.size || !written.isEmpty then
    throw "unrepresented nominal requirements"
  applicationRequirements w scope declared sc false (boundsOf w sc) actual

#guard (decode false (.named (atomName "usize"))).toOption == some (.int "usize")
#guard (decode false (.named (atomName "u64"))).toOption == some (.int "u64")
#guard (decode true (.param "p0")).toOption == some (.param 1)
#guard (decode true (.param "Self")).toOption == some (.param 0)

#guard (decode false (.apply "source arrow" [.bool, .unit] [])).toOption ==
  some (.arrow .bool (.tuple []))

end Reference.Types.Queries

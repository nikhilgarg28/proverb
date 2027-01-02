import Reference.Types
import Proverb.Blanket
import Proverb.GenericHead

/-! Independent G7a frontend head extraction. This does not validate member
contracts, applicability, or the core declaration environment. -/
namespace Reference.Types
open Reference Proverb.GenericHead

/-- What a `Model` implementation is written for, as far as it decides
whether a type keeps its structural model. -/
def modelHead : Ty → Option String
  | .adt k _ => some ("adt " ++ k)
  | .int n => some ("int " ++ n)
  | .char => some "char"
  | .bool => some "bool"
  | .nat => some "nat"
  | .logicInt => some "logicInt"
  | .prop => some "prop"
  | _ => none

/-- Whether some implementation of `Model` is written for the type's head:
its structural model then does not apply (`types.logical.model.replace`). -/
def replacedModel (w : World) (t : Ty) : Bool :=
  match w.lang.get? "model", modelHead t with
  | some model, some mine => w.instances.any fun i =>
      i.application.key == model && modelHead i.application.receiver == some mine
  | _, _ => false

/-- Only the default model of a nonlogical nominal type introduces a
distinct constructor (RFC 0044 T6). A replacement can reduce to an
arbitrary type, and a logical value is already its own model. -/
def structuralSource (w : World) (t : Ty) : Option Ty := do
  let .assoc key member [a@(.adt k _)] := t | none
  guard (w.lang.get? "model" == some key && modelMember w key == some member)
  let data ← w.adts[k]?
  guard (!replacedModel w a && !hasClass w data.file data.node "Logical")
  return a

/-- The constructor at the head of a type, with the patterns of its
arguments. None for a type that may be equal to one with another head, as a
projection may. -/
partial def headPattern (w : World) : Ty → Option Pattern
  | .param n => some (.variable n)
  | .int n => some (.node n [])
  | .float n => some (.node s!"f{n}" [])
  | .bool => some (.node "bool" [])
  | .nat => some (.node "nat" [])
  | .logicInt => some (.node "logicInt" [])
  | .prop => some (.node "prop" [])
  | .char => some (.node "char" [])
  | .str => some (.node "str" [])
  | .never => some (.node "!" [])
  | .tuple ts => do return .node "tuple" (← ts.mapM (headPattern w))
  | .array t n => do return .node "array" [← headPattern w t, ← headPattern w n]
  | .number n => some (.node s!"number:{n}" [])
  | .slice t => do return .node "slice" [← headPattern w t]
  | .ptr t => do return .node "Ptr" [← headPattern w t]
  | .static t => do return .node "Static" [← headPattern w t]
  -- one implementation for `fn(&P)` and one for `fn() needs(&P)` would be
  -- for one type of the core, whose pointers have the entries as their last
  -- parameters and results
  | .fnPtr ps r ext => do
    let inputs ← (ps.filter (fun | .entry _ true => false | _ => true)).mapM (headPattern w)
    let results ← (ps.filter (fun | .entry _ true => true | _ => false)).mapM (headPattern w)
    let r ← headPattern w r
    let r := if results.isEmpty then r else .node "tuple" (r :: results)
    return .node s!"fn:{ext}" (inputs ++ [r])
  | .lent t m => do return .node s!"lent:{m}" [← headPattern w t]
  | .entry t _ => headPattern w t
  | .snap t => do return .node "Snap" [← headPattern w t]
  | .adt k args => do
    let adt ← w.adts[k]?
    if args.length != adt.generics.size then none else do
      let mut out := []
      for (g,t) in adt.generics.toList.zip args do
        if g.kind == .logical then continue
        out := out ++ [← headPattern w t]
      return .node k out
  | .proof => some (.node "@" [])
  | .arrow a b => do return .node "arrow" [← headPattern w a, ← headPattern w b]
  | t => do return .node "structural-model" [← headPattern w (← structuralSource w t)]

partial def rigidReceiver : Pattern → Pattern
  | .variable n => .node s!"abstract:{n}" []
  | .node k xs => .node k (xs.map rigidReceiver)

partial def receiverMayMatch (w : World) (head actual : Ty) : Bool :=
  -- Qualified calls group the receiver and ordinary arguments into a
  -- tuple. Keep nominal model identity when comparing these heads too.
  let pattern := fun (t : Ty) => match t with
    | .tuple parts => (parts.mapM (headPattern w)).map (.node "tuple")
    | _ => headPattern w t
  match pattern head, pattern actual with
  | some h, some a => overlap [h] [rigidReceiver a]
  | _, _ =>
    -- A projection can hide one component without hiding the outer
    -- tuple or its arity. Keep the full overlap check above whenever
    -- possible so repeated parameters still share one substitution.
    match head, actual with
    | .tuple hs, .tuple ts =>
      hs.length == ts.length && (hs.zip ts).all fun (h,t) => receiverMayMatch w h t
    | _, .tuple _ =>
      match headPattern w head with
      | some (.node _ _) => false
      | _ => true
    | _, _ => true

/-- `Snap` or `ModelOf`, a type of the logic made from another type. -/
def ofType (head : String) : Bool := head == "Snap" || head == "structural-model"

/-- Whether types with this head are types of the logic; `bool` is one too. -/
def logicalHead (w : World) (head : String) : Bool :=
  ofType head || ["nat", "logicInt", "prop", "@", "arrow", "bool"].contains head ||
    (w.adts[head]?).any fun a => hasClass w a.file a.node "Logical"

/-- The type that a pattern is to the logic, with `Snap` of a type that is
known applied. A head names `ModelOf` only of a struct or enum whose model is
a type of its own. A `Static<T>` has the snapshots of `T`. -/
partial def applied (w : World) : Pattern → Pattern
  | .node "Snap" [arg] =>
    match applied w arg with
    | .node "Static" args => applied w (.node "Snap" args)
    | arg@(.node head _) =>
      if logicalHead w head then arg
      else if !intNames.contains head then .node "Snap" [arg]
      -- a pointer-sized integer has the snapshots of the integer of its width
      else .node "Snap" [.node s!"{if signed head then "i" else "u"}{width head w.pointerBits}" []]
    | arg => .node "Snap" [arg]
  | p => p

/-- Whether `v` stands in a pattern outside what `Snap` and `ModelOf` are
applied to: such a type may not depend on it. -/
partial def standsIn (v : Nat) : Pattern → Bool
  | .variable n => v == n
  | .node head xs => !ofType head && xs.any (standsIn v)

/-- Whether some types for the variables make each pair one, as types are
compared (`gen.impl.coherence`). `later` has the pairs of which one side is
`Snap` of a variable: they are looked at again when a variable is
known, and in the end each is every type of the logic for some type. -/
partial def solveTypes (w : World) (later : List (Pattern × Pattern)) :
    List (Pattern × Pattern) → Bool
  | [] => later.all fun (a, b) => [a, b].all fun
      | .variable _ => true
      | .node head _ => logicalHead w head
  | (a, b) :: rest =>
    let (a, b) := (applied w a, applied w b)
    let isOpen : Pattern → Bool
      | .node "Snap" [.variable _] => true
      | _ => false
    if a == b then solveTypes w later rest else
    match a, b with
    | .variable v, t | t, .variable v =>
      if standsIn v t then false
      else if occurs v t then solveTypes w later rest
      else solveTypes w [] ((later ++ rest).map fun (x, y) => (replace v t x, replace v t y))
    | .node x xs, .node y ys =>
      if isOpen a || isOpen b then solveTypes w ((a, b) :: later) rest
      else x == y && xs.length == ys.length && solveTypes w later (xs.zip ys ++ rest)

/-- Whether two heads can be one type. -/
def shareAType (w : World) (left right : List Pattern) : Bool :=
  left.length == right.length &&
    solveTypes w [] ((left.map (rename 0)).zip (right.map (rename 1)))

structure ImplHead where
  file : Nat
  node : Nat
  traitId : String
  parts : List Pattern
  deriving Inhabited

/-- Return known structural heads and explicitly unsupported declarations.
Bounds and associated outputs deliberately never enter the patterns. -/
def implementationHeads (w : World) : Array ImplHead × Array (Nat × Nat) := Id.run do
  let mut heads := #[]
  let mut skipped := #[]
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || w.completions.contains (fi,n) then continue
      let tys := (f.nodes n).filter (fun c => isType (f.kind c))
      if tys.size != 2 then continue
      let some tok := (segments f tys[0]!).1.back? | continue
      let some (.item key) := tf.names[tok]? |
        skipped := skipped.push (fi,n)
        continue
      let some (declFile, declNode) := w.locate key |
        skipped := skipped.push (fi,n)
        continue
      let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
      let parameters := genericsOf w declFile declNode
      let args := argNodes f (segments f tys[0]!).2
      let found : Option (List Pattern) := do
        if args.size != parameters.size then none else do
          let mut parts := [← headPattern w (readTy w sc tys[1]!)]
          for (g,a) in parameters.toList.zip args.toList do
            -- RFC 0138 checks fresh const parameters separately. Like
            -- logical indices they cannot distinguish two heads.
            if g.kind matches .logical | .const then continue
            if g.kind == .other then return ← none
            parts := parts ++ [← headPattern w (readTy w sc a)]
          return parts
      match found with
      | none => skipped := skipped.push (fi,n)
      | some parts => heads := heads.push {file := fi, node := n, traitId := key, parts}
  return (heads, skipped)

/-- Whether one of the traits is `Scope` or `ScopeMut` and the other `During`
or `DuringMut`: no type implements both (`ops.using.period`). -/
def rivalScopes (w : World) (a b : String) : Bool :=
  let among (t : String) (items : List String) := items.any (isLang w (.item t))
  let own := ["scope", "scope_mut"]
  let shared := ["during", "during_mut"]
  (among a own && among b shared) || (among a shared && among b own)

/-- The comparison wire format gives resolved names, without manifests.
Use the referenced packages to order declarations for diagnostics. Keep
file order within a package, even when the input lists a client first. -/
def inDependencyOrder {α : Type} (w : World) (xs : Array α) (file : α → Nat) : Array α := Id.run do
  let pkgs := ((w.files.filter (!·.standard)).map (·.pkg)).toList.eraseDups
  if pkgs.length ≤ 1 then return xs
  let mut links : Std.HashSet (String × String) := {}
  for f in w.files do
    if f.standard then continue
    for (_, ref) in f.names do
      let .item key := ref | continue
      let some (fi, _) := w.locate key | continue
      let dep := w.files[fi]!
      if !dep.standard && dep.pkg != f.pkg then links := links.insert (f.pkg, dep.pkg)
  let ranks := Proverb.Blanket.ranks (links.toList.map fun (a,b) => ⟨a,b,true⟩)
  let order := fun x => ranks.getD w.files[file x]!.pkg 0
  return (xs.toList.mergeSort (fun a b => order a ≤ order b)).toArray

def coherenceErrors (w : World) : Array (Nat × Nat) × Array (Nat × Nat) := Id.run do
  let (heads, skipped) := implementationHeads w
  let heads := inDependencyOrder w heads (·.file)
  let mut errors := #[]
  for i in [:heads.size] do
    let h := heads[i]!
    -- An illegal structural replacement is refused before indexing.
    let illegal := fun (g : ImplHead) => (g.parts.head? matches some (.variable _)) &&
      structuralTrait w g.traitId
    if illegal h then continue
    if (heads.toList.take i).any (fun g => !illegal g &&
        (g.traitId == h.traitId || rivalScopes w g.traitId h.traitId) && shareAType w g.parts h.parts) then
      errors := errors.push (h.file,h.node)
  return (errors,skipped)

/-- The written array lengths and nominal const arguments in a type. -/
partial def constArguments (w : World) : Ty → List Ty
  | .adt k ts =>
    let gs := ((w.adts[k]?).map (·.generics)).getD #[]
    ts.zipIdx.flatMap fun (t, i) =>
      if gs[i]?.any (·.kind == .const) then [t] else constArguments w t
  | .tuple ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts => ts.flatMap (constArguments w)
  | .array t n => constArguments w t ++ [n]
  | .slice t | .ptr t | .static t | .snap t | .lent t _ | .entry t _ | .hiddenValue t | .equal _ t => constArguments w t
  | .arrow a b => constArguments w a ++ constArguments w b
  | .fnPtr ps r _ | .any ps r => (ps ++ [r]).flatMap (constArguments w)
  | _ => []

/-- The written trait arguments in their declared positions. Logical
arguments do not contribute const occurrences to an implementation head. -/
-- spec: gen.impl.const
def traitHeadSlots (w : World) (fi head : Nat) : List (GKind × Nat) :=
  let tf := w.files[fi]!
  let (names, args) := segments tf.src head
  let declared := match names.back?.bind (tf.names[·]?) with
    | some (.item key) => traitGenerics w key
    | _ => #[]
  (argNodes tf.src args).toList.zipIdx.filterMap fun (node, i) =>
    let kind := (declared[i]?.map (·.kind)).getD .type
    if kind == .logical then none else some (kind, node)

/-- `gen.impl.const`: in the head of an implementation each array length and each const
argument of a struct or enum is a const parameter, written once (`P0295`), as (file,
the type that holds a wrong one). -/
def constHeadErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || w.completions.contains (fi,n) then continue
      let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
      let heads := (f.nodes n).filter (fun c => isType (f.kind c))
      let mut seen : List Ty := []
      for (head, i) in heads.toList.zipIdx.reverse do
        -- the implemented trait is no type: its arguments are
        let slots := if f.has n "For" && i == 0 then traitHeadSlots w fi head else [(.type,head)]
        let counts := slots.flatMap fun (kind, site) =>
          match kind with
          | .type => constArguments w (readTy w sc site)
          | .const => [constArg w sc site]
          | .logical | .other => []
        for a in counts do
          match a with
          -- the first wrong one of each type is reported
          | .number _ =>
            out := out.push (fi, head)
            break
          | .param _ =>
            if seen.contains a then
              out := out.push (fi, head)
              break
            seen := a :: seen
          | _ => pure ()
  return out

/-- The parameter a written argument names when it is a lone parameter:
the token that declares it. -/
def argumentParameter (tf : TFile) (a : Nat) : Option Nat := do
  let f := tf.src
  guard (["PathType", "PathExpr"].contains (f.kind a) && (f.child a "ValueArgs").isNone)
  let segs := (f.children a).filter (f.kind · == "PathSeg")
  guard (segs.size == 1)
  let seg := segs[0]!
  guard (f.child seg "GenericArgs").isNone
  let tok ← (f.children seg).find? (fun t => ["Ident", "SelfLower", "SelfUpper"].contains (f.kind t))
  match tf.names[tok]? with
  | some (.loc decl _) => some decl
  | _ => none

/-- The bounds of a declaration's parameters that name no trait (classes
such as `Copy` and `?Discard`, and the types of logical parameters): each
with the parameter's position and whether it is written with `?`. -/
def classBounds (w : World) (fi : Nat) (generics : Array Generic) : Array (Nat × RDef × Bool) := Id.run do
  let tf := w.files[fi]!
  let f := tf.src
  let mut out := #[]
  for i in [:generics.size] do
    for b in generics[i]!.boundNodes do
      let some path := f.child b "PathType" | continue
      let some tok := (segments f path).1.back? | continue
      let d := tf.names[tok]?.getD .unresolved
      if let .item key := d then
        if w.kinds[key]? == some "TraitItem" then continue
      out := out.push (i, d, f.has b "Question")
  return out

private def sameSet [BEq α] (a b : Array α) : Bool := a.all b.contains && b.all a.contains

/-- The `Drop` implementations that are not for their type at its own
parameters, in order, each with exactly the bounds the type declares
(`core.check.drop-def`): the file and type node of each. A parameter marked
`?Discard` may have the bound `Drop` or `Drop<Gives = ()>` besides, which says
which instances the implementation is for (`values.drop.param`). An omitted
default fixes an argument. Only an arity error is left to the type use. -/
def dropHeadErrors (w : World) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for fi in [:w.files.size] do
    let tf := w.files[fi]!
    let f := tf.src
    for n in f.nodes 0 do
      if f.kind n != "ImplItem" || !(f.has n "For") || w.completions.contains (fi,n) then continue
      let ts := (f.nodes n).filter (fun c => isType (f.kind c))
      let some traitPath := ts[0]? | continue
      let some selfPath := ts[1]? | continue
      let some tok := (segments f traitPath).1.back? | continue
      if !namesDrop w fi tok || f.kind selfPath != "PathType" then continue
      let (segs, args) := segments f selfPath
      let some last := segs.back? | continue
      let some (.item key) := tf.names[last]? | continue
      let some a := w.adts[key]? | continue
      let written := argNodes f args ++ (((f.child selfPath "ValueArgs").map f.nodes).getD #[])
      if written.size > a.generics.size ||
          (a.generics.extract written.size a.generics.size).any (·.default.isNone) then continue
      let generics := genericsOf w fi n
      let own := written.size == a.generics.size && generics.size == a.generics.size &&
        (generics.zip a.generics).all (fun (g, d) => g.kind == d.kind) &&
        (written.zip generics).all (fun (arg, g) => argumentParameter tf arg == some g.decl)
      let implScope : TyScope := {file := fi, generics, selfTy := none}
      let typeScope : TyScope := {file := a.file, generics := a.generics, selfTy := none}
      let onDrop := fun (b : TraitApplication) =>
        w.lang.get? "drop" == some b.key &&
          (classBounds w fi generics).any fun (i, _, question) => question && b.receiver == .param i
      let givesNothing := fun (e : Equality) =>
        match e.projection, e.value with
        | .assoc owner "Gives" _, .tuple [] => w.lang.get? "drop" == some owner
        | _, _ => false
      let bindings := fun (es : Array Equality) => es.map fun e => (e.projection, e.value)
      let same := own &&
        sameSet (bindings ((declarationEqualities w implScope n).filter (!givesNothing ·)))
          (bindings (declarationEqualities w typeScope a.node)) &&
        sameSet ((declarationBounds w implScope n).filter (!onDrop ·)) (declarationBounds w typeScope a.node) &&
        sameSet (classBounds w fi generics) (classBounds w a.file a.generics)
      if !same then out := out.push (fi, selfPath)
  return out

end Reference.Types

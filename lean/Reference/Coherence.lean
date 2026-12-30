import Reference.Types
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
            if g.kind == .logical then continue
            if g.kind matches .const | .other then return ← none
            parts := parts ++ [← headPattern w (readTy w sc a)]
          return parts
      match found with
      | none => skipped := skipped.push (fi,n)
      | some parts => heads := heads.push {file := fi, node := n, traitId := key, parts}
  return (heads, skipped)

def coherenceErrors (w : World) : Array (Nat × Nat) × Array (Nat × Nat) := Id.run do
  let (heads, skipped) := implementationHeads w
  let mut errors := #[]
  for i in [:heads.size] do
    let h := heads[i]!
    if (heads.toList.take i).any (fun g => g.traitId == h.traitId && overlap g.parts h.parts) then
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
  | .slice t | .ptr t | .snap t | .lent t _ | .entry t _ | .hiddenValue t | .equal _ t => constArguments w t
  | .arrow a b => constArguments w a ++ constArguments w b
  | .fnPtr ps r _ | .any ps r => (ps ++ [r]).flatMap (constArguments w)
  | _ => []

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
        let types := if f.has n "For" && i == 0 then (argNodes f (segments f head).2).toList else [head]
        for a in types.flatMap (fun t => constArguments w (readTy w sc t)) do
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

/-- `static.shared`: an implementation of `Global` keeps its value in a
`Stored` of its `Start`, and outside std its `at` is `trusted` (`P0340`). -/
def globalErrors (w : World) : Array (Nat × Nat) := Id.run do
  let some global := w.lang.get? "mem.global" | return #[]
  let some stored := w.lang.get? "mem.stored" | return #[]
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
      let some (.item key) := tf.names[tok]? | continue
      if key != global then continue
      let generics := genericsOf w fi n
      let selfTy := readTy w { file := fi, generics, selfTy := none } selfPath
      let sc : TyScope := { file := fi, generics, selfTy := some selfTy }
      let members := ((f.child n "ItemList").map f.nodes).getD #[]
      let value := fun (name : String) =>
        (members.find? fun m => f.kind m == "TypeItem" && ((f.child m "Ident").map f.text) == some name).bind
          fun m => ((f.nodes m).find? fun c => isType (f.kind c)).map (readTy w sc)
      match value "Start", value "Storage" with
      | some start, some (.adt key (first :: _)) =>
        if key != stored || first != start then out := out.push (fi, n)
      | some _, some .error => pure ()
      | some _, some _ => out := out.push (fi, n)
      | _, _ => pure ()
      let vouched := members.any fun m => f.kind m == "FnItem" && f.has m "TrustedNote"
      if !vouched && !tf.standard then out := out.push (fi, n)
  return out

end Reference.Types

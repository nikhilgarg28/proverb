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

/-- Applicability may inspect a constant argument at a use. Coherence
compares the declaration patterns after erasing constant and logical slots. -/
-- spec: gen.impl.coherence gen.impl.const
inductive HeadUse | applicability | coherence

-- spec: gen.impl.coherence gen.impl.const
def HeadUse.keeps : HeadUse → GKind → Bool
  | _, .type => true
  | _, .logical => false
  | .applicability, .const | .applicability, .other => true
  | .coherence, .const | .coherence, .other => false

/-- Arity is checked even for erased positions. Erased values are never
passed to the reader. All ordinary arguments keep their original order. -/
-- spec: gen.impl.coherence gen.impl.const
def headArguments {α : Type} (use : HeadUse) (read : α → Option Pattern) :
    List GKind → List α → Option (List Pattern)
  | [], [] => some []
  | g :: gs, a :: as =>
    if use.keeps g then do
      return (← read a) :: (← headArguments use read gs as)
    else headArguments use read gs as
  | _, _ => none

-- spec: gen.impl.coherence gen.impl.const
def arrayHead (use : HeadUse) (element : Option Pattern) (count : Unit → Option Pattern) : Option Pattern := do
  let t ← element
  match use with
  | .coherence => return .node "array" [t]
  | .applicability => return .node "array" [t, ← count ()]

/-- The constructor at the head of a type, with the patterns of its
arguments. None for a type that may be equal to one with another head, as a
projection may. -/
-- spec: gen.impl.coherence gen.impl.const
def headPatternFor (w : World) (use : HeadUse) : Ty → Option Pattern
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
  | .tuple ts => do
    let parts ← ts.attach.mapM fun child => do
      have _ := List.sizeOf_lt_of_mem child.property
      headPatternFor w use child.val
    return .node "tuple" parts
  | .array t n => arrayHead use (headPatternFor w use t) (fun _ => headPatternFor w use n)
  | .number n => some (.node s!"number:{n}" [])
  | .slice t => do return .node "slice" [← headPatternFor w use t]
  | .ptr t => do return .node "Ptr" [← headPatternFor w use t]
  -- one implementation for `fn(&P)` and one for `fn() needs(&P)` would be
  -- for one type of the core, whose pointers have the entries as their last
  -- parameters and results
  | .fnPtr ps r ext => do
    let isResult := fun (t : Ty) => match t with | .entry _ true => true | _ => false
    let read := fun (child : { t // t ∈ ps }) => do
      have _ := List.sizeOf_lt_of_mem child.property
      headPatternFor w use child.val
    let inputs ← (ps.attach.filter fun p => !isResult p.val).mapM read
    let results ← (ps.attach.filter fun p => isResult p.val).mapM read
    let r ← headPatternFor w use r
    let r := if results.isEmpty then r else .node "tuple" (r :: results)
    return .node s!"fn:{ext}" (inputs ++ [r])
  | .lent t m => do return .node s!"lent:{m}" [← headPatternFor w use t]
  | .entry t _ => headPatternFor w use t
  | .snap t => do return .node "Snap" [← headPatternFor w use t]
  | .adt k args => do
    let adt ← w.adts[k]?
    let read := fun (child : { t // t ∈ args }) => do
      have _ := List.sizeOf_lt_of_mem child.property
      headPatternFor w use child.val
    return .node k (← headArguments use read (adt.generics.toList.map (·.kind)) args.attach)
  | .proof => some (.node "@" [])
  | .arrow a b => do return .node "arrow" [← headPatternFor w use a, ← headPatternFor w use b]
  | .assoc traitName member [.adt key args] => do
    guard (structuralSource w (.assoc traitName member [.adt key args])).isSome
    return .node "structural-model" [← headPatternFor w use (.adt key args)]
  | _ => none
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

-- spec: gen.impl.coherence
def headPattern (w : World) := headPatternFor w .applicability

namespace Founded

/-- A projection in an implementation head is forbidden. Its sole
exception is the structural model of a runtime struct or enum; the
arguments of that model must themselves pass the same check. -/
-- spec: core.check.impl.founded types.logical.model.structural
def headNamesAssociated (w : World) : Ty → Bool
  | .assoc tr member [.adt k args] =>
    (structuralSource w (.assoc tr member [.adt k args])).isNone ||
      (w.adts[k]?).any (·.kind == "UnionItem") || headNamesAssociated w (.adt k args)
  | .assoc .. => true
  | .tuple ts | .adt _ ts | .trait _ ts | .hidden ts _ => ts.attach.any fun t =>
    have _ := List.sizeOf_lt_of_mem t.property
    headNamesAssociated w t.val
  | .array e _ | .slice e | .ptr e | .snap e | .lent e _ | .entry e _ | .hiddenValue e | .equal _ e => headNamesAssociated w e
  | .arrow a b => headNamesAssociated w a || headNamesAssociated w b
  | .fnPtr ps r _ | .any ps r =>
    (ps.attach.any fun t =>
      have _ := List.sizeOf_lt_of_mem t.property
      headNamesAssociated w t.val) || headNamesAssociated w r
  | _ => false
termination_by t => sizeOf t
decreasing_by all_goals simp_wf <;> omega

/-- Decide the projection restriction before any bound or member check. -/
-- spec: core.check.impl.founded
def checkHead (w : World) (i : TraitInstance) : Except (Nat × String × Nat) Unit :=
  if (i.application.receiver :: i.application.arguments.toList).any (headNamesAssociated w)
  then .error (i.file, "P0236", i.node) else .ok ()

end Founded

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

/-- Read one implementation's receiver and the ordinary trait arguments.
The same extraction is used for every recognized implementation in the world. -/
-- spec: gen.impl.coherence gen.impl.const
def declarationPatterns {α : Type} (read : α → Option Pattern) (receiver : α)
    (kinds : List GKind) (args : List α) : Option (List Pattern) := do
  let parts ← headArguments .coherence read kinds args
  return (← read receiver) :: parts

/-- The two type nodes and the trait's identifying token in a written impl. -/
-- spec: gen.impl.coherence
structure WrittenImplHead where
  traitPath : Nat
  receiver : Nat
  token : Nat

-- spec: gen.impl.coherence
def writtenImplHead (w : World) (fi n : Nat) : Option WrittenImplHead := do
  let f := w.files[fi]!.src
  guard (f.kind n == "ImplItem" && !w.completions.contains (fi,n))
  let tys := (f.nodes n).filter (fun c => isType (f.kind c))
  guard (tys.size == 2)
  return ⟨tys[0]!, tys[1]!, ← (segments f tys[0]!).1.back?⟩

-- spec: gen.impl.coherence gen.impl.const
def resolvedImplHead (w : World) (fi n : Nat) (written : WrittenImplHead) : Option ImplHead := do
  let tf := w.files[fi]!
  let some (.item key) := tf.names[written.token]? | none
  let (declFile, declNode) ← w.locate key
  let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
  let parameters := genericsOf w declFile declNode
  let args := argNodes tf.src (segments tf.src written.traitPath).2
  let read := fun a => headPatternFor w .coherence (readTy w sc a)
  let parts ← declarationPatterns read written.receiver (parameters.toList.map (·.kind)) args.toList
  return {file := fi, node := n, traitId := key, parts}

/-- Top-level occurrences of the selected files, in source order. -/
-- spec: gen.impl.coherence
def topLevelSites (w : World) : List (Nat × Nat) :=
  (List.range w.files.size).flatMap fun fi => (w.files[fi]!.src.nodes 0).toList.map (fun n => (fi,n))

-- spec: gen.impl.coherence
def implHeadRows (w : World) : List ((Nat × Nat) × Option ImplHead) :=
  (topLevelSites w).filterMap fun site =>
    (writtenImplHead w site.1 site.2).map fun h => (site, resolvedImplHead w site.1 site.2 h)

/-- Return known structural heads and explicitly unsupported declarations.
Bounds and associated outputs deliberately never enter the patterns. -/
-- spec: gen.impl.coherence gen.impl.no-specialization
def implementationHeads (w : World) : Array ImplHead × Array (Nat × Nat) :=
  let rows := implHeadRows w
  ((rows.filterMap Prod.snd).toArray, ((rows.filter (fun row => row.2.isNone)).map Prod.fst).toArray)

-- spec: gen.impl.coherence gen.impl.no-specialization
def coherenceErrors (w : World) : Array (Nat × Nat) × Array (Nat × Nat) :=
  let (known, skipped) := implementationHeads w
  let heads := known.toList
  let conflicts := heads.zipIdx.filter fun entry =>
    (heads.take entry.2).any fun g =>
      g.traitId == entry.1.traitId && overlap g.parts entry.1.parts
  ((conflicts.map fun entry => (entry.1.file, entry.1.node)).toArray, skipped)

/-- The written array lengths and nominal const arguments in a type. -/
-- spec: gen.impl.const
def constArguments (w : World) : Ty → List Ty
  | .adt k ts =>
    let gs := ((w.adts[k]?).map (·.generics)).getD #[]
    ts.attach.zipIdx.flatMap fun (t, i) =>
      have _ := List.sizeOf_lt_of_mem t.property
      if gs[i]?.any (·.kind == .const) then [t.val] else constArguments w t.val
  | .tuple ts | .assoc _ _ ts | .hidden ts _ | .trait _ ts =>
    ts.attach.flatMap fun t =>
      have _ := List.sizeOf_lt_of_mem t.property
      constArguments w t.val
  | .array t n => constArguments w t ++ [n]
  | .slice t | .ptr t | .snap t | .lent t _ | .entry t _ | .hiddenValue t | .equal _ t => constArguments w t
  | .arrow a b => constArguments w a ++ constArguments w b
  | .fnPtr ps r _ | .any ps r =>
    (ps.attach.flatMap fun t =>
      have _ := List.sizeOf_lt_of_mem t.property
      constArguments w t.val) ++ constArguments w r
  | _ => []
termination_by t => sizeOf t
decreasing_by all_goals simp_wf <;> omega

/-- Stop at the first literal or repeated parameter in a written head
component. Retain the parameters already seen for the next component. -/
-- spec: gen.impl.const
def scanConsts (seen : List Nat) : List Ty → List Nat × Bool
  | [] => (seen, true)
  | .number _ :: _ => (seen, false)
  | .param i :: ts => if i ∈ seen then (seen, false) else scanConsts (i :: seen) ts
  | _ :: ts => scanConsts seen ts

/-- Each written component has its own diagnostic location. Parameter
identity is shared between the receiver and the trait arguments. -/
-- spec: gen.impl.const
def constGroupErrors (seen : List Nat) : List (Nat × List Ty) → List Nat
  | [] => []
  | (pos, ts) :: rest =>
    let (next, ok) := scanConsts seen ts
    if ok then constGroupErrors next rest else pos :: constGroupErrors next rest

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

-- spec: gen.impl.const
def writtenConstSites (w : World) (fi n : Nat) : List (Nat × List (GKind × Nat)) :=
  let f := w.files[fi]!.src
  let heads := (f.nodes n).filter (fun c => isType (f.kind c))
  heads.toList.zipIdx.reverse.map fun (head, i) =>
    (head, if f.has n "For" && i == 0 then traitHeadSlots w fi head else [(.type, head)])

/-- A direct const slot has one occurrence. An ordinary type can contain
several, even when it is itself a trait argument. -/
-- spec: gen.impl.const
inductive ConstField where
  | count (value : Ty)
  | nested (type : Ty)

-- spec: gen.impl.const
def resolveHeadSite (w : World) (sc : TyScope) : GKind × Nat → ConstField
  | (.type, site) => .nested (readTy w sc site)
  | (.const, site) => .count (constArg w sc site)
  | _ => .count .unknown

-- spec: gen.impl.const
def writtenConstRoots (w : World) (fi n : Nat) : List (Nat × List ConstField) :=
  let sc : TyScope := { file := fi, generics := genericsOf w fi n, selfTy := none }
  (writtenConstSites w fi n).map fun (head, sites) => (head, sites.map (resolveHeadSite w sc))

-- spec: gen.impl.const
def headFieldValues (w : World) : ConstField → List Ty
  | .count value => [value]
  | .nested type => constArguments w type

-- spec: gen.impl.const
def writtenConstGroups (w : World) (fi n : Nat) : List (Nat × List Ty) :=
  (writtenConstRoots w fi n).map fun (head, fields) => (head, fields.flatMap (headFieldValues w))

/-- Read each written length or nominal const expression in a head.
The formation error or open expression would otherwise disappear once the
enclosing type is represented by an error or an unknown type. -/
-- spec: types.arg.const gen.impl.const const.eval
def headCountSites (w : World) (fi impl : Nat) : List Nat :=
  let f := w.files[fi]!.src
  ((writtenConstSites w fi impl).flatMap Prod.snd).flatMap fun
    | (.const, site) => [site]
    | (.type, root) => (List.range (f.elems[root]!.next - root)).flatMap fun i => writtenCounts w fi (root + i)
    | _ => []

/-- The position and diagnostic of each ill-formed count. An absent code
marks a source expression outside the reference evaluator. -/
-- spec: types.arg.const gen.impl.const const.eval
def headCountProblems (w : World) (fi impl : Nat) : List (Nat × Option String) :=
  let sc : TyScope := {file := fi, generics := genericsOf w fi impl, selfTy := none}
  let checked := (headCountSites w fi impl).filterMap fun site =>
    match readCount w sc site with
    | .ok _ => none
    | .error code => some (site, code)
  let other := ((writtenConstSites w fi impl).flatMap Prod.snd).filterMap fun
    | (.other, site) => some (site, none)
    | _ => none
  checked ++ other

/-- The declarations rejected by the source head check, in source order. -/
-- spec: gen.impl.const
def constHeadErrors (w : World) : Array (Nat × Nat) :=
  ((topLevelSites w).flatMap fun (fi,n) =>
    if w.files[fi]!.src.kind n != "ImplItem" || w.completions.contains (fi,n) then []
    else (constGroupErrors [] (writtenConstGroups w fi n)).map fun pos => (fi,pos)).toArray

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
(`core.check.drop-def`): the file and type node of each. An omitted default fixes an argument.
Only an arity error is left to the type use. -/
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
      let bindings := fun sc decl => (declarationEqualities w sc decl).map fun e => (e.projection, e.value)
      let same := own &&
        sameSet (bindings implScope n) (bindings typeScope a.node) &&
        sameSet (declarationBounds w implScope n) (declarationBounds w typeScope a.node) &&
        sameSet (classBounds w fi generics) (classBounds w a.file a.generics)
      if !same then out := out.push (fi, selfPath)
  return out

end Reference.Types

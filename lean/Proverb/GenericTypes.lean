import Proverb.Syntax
import Proverb.GenericHead
import Proverb.SizeChange

namespace Proverb.Generics

abbrev Types := List (String × Ty)
abbrev Indices := List (String × Term)

/-- An explicitly justified ordinary type equality, applied structurally. -/
partial def replaceType (a b t : Ty) : Ty :=
  if t == a then b else
  match t with
  | .apply n ts is => .apply n (ts.map (replaceType a b)) is
  | .assoc n s ts is m js => .assoc n (replaceType a b s)
      (ts.map (replaceType a b)) is m js
  | .ptr u => .ptr (replaceType a b u)
  | .array u n => .array (replaceType a b u) n
  | .slice u => .slice (replaceType a b u)
  | .fnPtr ps r => .fnPtr (ps.map fun (m,u) => (m,replaceType a b u)) (replaceType a b r)
  | .externFn ps r => .externFn (ps.map (replaceType a b)) (replaceType a b r)
  | .exist bs bounds body =>
    -- an equality about a type parameter a binder shadows does not apply inside
    if bs.any (fun p => a == .param p.name) then t else
    .exist bs (bounds.map fun (n,r,ts) => (n,replaceType a b r,ts.map (replaceType a b)))
      (replaceType a b body)
  | t => t

/-- The type parameters a type mentions, other than binders of a trait value
type around them. -/
partial def typeVariables : Ty → List String
  | .param n => [n]
  | .apply _ ts _ => ts.flatMap typeVariables
  | .assoc _ s ts _ _ _ => typeVariables s ++ ts.flatMap typeVariables
  | .ptr u | .array u _ | .slice u => typeVariables u
  | .fnPtr ps r => typeVariables r ++ ps.flatMap (fun (_,t) => typeVariables t)
  | .externFn ps r => typeVariables r ++ ps.flatMap typeVariables
  | .exist bs bounds body =>
    ((body :: bounds.flatMap (fun (_,r,ts) => r :: ts)).flatMap typeVariables).filter
      fun n => !bs.any (·.name == n)
  | _ => []

private partial def freshBinder (used : List String) (candidate : String) : String :=
  if used.contains candidate then freshBinder used (candidate ++ "'") else candidate

/-- Simultaneous, capture-free substitution of declaration-owned parameters.
Ordinary and logical binders inhabit separate maps. -/
partial def subst (types : Types) (indices : Indices) : Ty → Ty
  | .param n => (types.lookup n).getD (.param n)
  | .apply n ts is => .apply n (ts.map (subst types indices)) (is.map (·.substMany indices))
  | .assoc i s ts is m js => .assoc i (subst types indices s)
      (ts.map (subst types indices)) (is.map (·.substMany indices)) m
      (js.map (·.substMany indices))
  | .ptr t => .ptr (subst types indices t)
  | .array t n => .array (subst types indices t) n
  | .slice t => .slice (subst types indices t)
  | .fnPtr ps r => .fnPtr (ps.map fun (m,t) => (m,subst types indices t)) (subst types indices r)
  | .externFn ps r => .externFn (ps.map (subst types indices)) (subst types indices r)
  | .exist bs bounds body =>
    -- binders shadow; a binder that a substituted type mentions is renamed
    let outer := types.filter fun (n,_) => !bs.any (·.name == n)
    let incoming := outer.flatMap fun (_,t) => typeVariables t
    let used := incoming ++ outer.map (·.1) ++ bs.map (·.name) ++
      ((body :: bounds.flatMap (fun (_,r,ts) => r :: ts)).flatMap typeVariables)
    let (renames, _) := bs.foldl (fun (acc, used) p =>
      if incoming.contains p.name then
        let n := freshBinder used (p.name ++ "'")
        (acc ++ [(p.name, n)], n :: used)
      else (acc, used)) (([] : List (String × String)), used)
    let inner := renames.map (fun (a,b) => (a, Ty.param b)) ++ outer
    let bs := bs.map fun p => {p with name := (renames.lookup p.name).getD p.name}
    .exist bs (bounds.map fun (n,r,ts) => (n,subst inner indices r,ts.map (subst inner indices)))
      (subst inner indices body)
  | .indexed n is => .indexed n (is.map (·.substMany indices))
  | .perm n i => .perm n (i.substMany indices)
  | t => t

def substApplication (types : Types) (indices : Indices) (a : TraitApplication) : TraitApplication :=
  { a with
    receiver := subst types indices a.receiver
    types := a.types.map (subst types indices)
    indices := a.indices.map (·.substMany indices) }

def substTarget (types : Types) (indices : Indices) : CallTarget → CallTarget
  | .function n ts is => .function n (ts.map (subst types indices)) (is.map (·.substMany indices))
  | .member a n ts is => .member (substApplication types indices a) n
      (ts.map (subst types indices)) (is.map (·.substMany indices))

def substOperand (types : Types) (indices : Indices) : Operand → Operand
  | .fnInstance t => .fnInstance (substTarget types indices t)
  | o => o

def substArg (types : Types) (indices : Indices) : Arg → Arg
  | .val o => .val (substOperand types indices o)
  | a => a

def substRVal (types : Types) (indices : Indices) : RVal → RVal
  | .unary op o => .unary op (substOperand types indices o)
  | .use o => .use (substOperand types indices o)
  | .prim n a b => .prim n (substOperand types indices a) (substOperand types indices b)
  | .call n as ls bs => .call n (as.map (substArg types indices)) ls bs
  | .instance t as ls bs => .instance (substTarget types indices t)
      (as.map (substArg types indices)) ls bs
  | .construct t fs => .construct (subst types indices t)
      (fs.map fun (n,o) => (n,substOperand types indices o))
  | .variant t v os => .variant (subst types indices t) v (os.map (substOperand types indices))
  | .struct n fs => .struct n (fs.map fun (n,o) => (n,substOperand types indices o))
  | .enum n v os => .enum n v (os.map (substOperand types indices))
  | .array os => .array (os.map (substOperand types indices))
  | .emptyArray t => .emptyArray (subst types indices t)
  | .arrayRepeat o n => .arrayRepeat (substOperand types indices o) n
  | .len p => .len p
  | .callPtr o as => .callPtr (substOperand types indices o) (as.map (substArg types indices))
  | .existIntro t ws o => .existIntro (subst types indices t) (ws.map (subst types indices))
      (substOperand types indices o)

mutual
def substStmt (types : Types) (indices : Indices) : Stmt → Stmt
  | .seq a b => .seq (substStmt types indices a) (substStmt types indices b)
  | .var n t => .var n (subst types indices t)
  | .assign p v => .assign p (substRVal types indices v)
  | .caseE o as => .caseE (substOperand types indices o) (substArms types indices as)
  | .casePlace m p as => .casePlace m p (substArms types indices as)
  | .loop n b => .loop n (substStmt types indices b)
  | .ret o gs => .ret (substOperand types indices o) gs
  | .returnPlace p gs => .returnPlace p gs
  | .let_ n p => .let_ n (p.substMany indices)
  | .holdCall x f as ls bs => .holdCall x f (as.map (substArg types indices)) ls bs
  | .holdCallInstance x f as ls bs => .holdCallInstance x (substTarget types indices f) (as.map (substArg types indices)) ls bs
  | .enterInstance v enter exit x bs =>
    .enterInstance v (substTarget types indices enter) (substTarget types indices exit) x bs
  | .existOpen t names x o b =>
    -- the opened names shadow; the checker rejects names already in scope
    let t := subst types indices t
    let types := types.filter fun (n,_) => !names.contains n
    .existOpen t names x (substOperand types indices o) (substStmt types indices b)
  | .existOpenAt t names x m p b =>
    let t := subst types indices t
    let types := types.filter fun (n,_) => !names.contains n
    .existOpenAt t names x m p (substStmt types indices b)
  | s => s
def substArms (types : Types) (indices : Indices) : Arms → Arms
  | .nil => .nil
  | .cons v bs s rest => .cons v bs (substStmt types indices s) (substArms types indices rest)
end

def substFn (types : Types) (indices : Indices) (f : FnDecl) : FnDecl :=
  { f with
    params := f.params.map fun p => {p with ty := subst types indices p.ty}
    needs := f.needs.map fun p => {p with ty := subst types indices p.ty}
    needsP := f.needsP.map (·.substMany indices)
    typedPostcondition := f.typedPostcondition.map fun p => {p with
      models := p.models.map (subst types indices)
      evidence := p.evidence.map (substApplication types indices)
      proofArguments := p.proofArguments.map fun a => {
        models := a.models.map (subst types indices),
        evidence := a.evidence.map (substApplication types indices)}}
    gives := f.gives.map fun (n,t) => (n,subst types indices t)
    givesP := f.givesP.map (·.substMany indices)
    ret := subst types indices f.ret
    body := f.body.map (substStmt types indices) }

def termVariables : Term → List String
  | .var n => [n]
  | .app a b => termVariables a ++ termVariables b
  | _ => []

partial def indexVariables : Ty → List String
  | .apply _ ts is => ts.flatMap indexVariables ++ is.flatMap termVariables
  | .assoc _ s ts is _ js => indexVariables s ++ ts.flatMap indexVariables ++
      (is ++ js).flatMap termVariables
  | .ptr u | .array u _ | .slice u => indexVariables u
  | .fnPtr ps r => indexVariables r ++ ps.flatMap (fun (_,t) => indexVariables t)
  | .externFn ps r => indexVariables r ++ ps.flatMap indexVariables
  | .exist _ bounds body => indexVariables body ++
      bounds.flatMap (fun (_,r,ts) => indexVariables r ++ ts.flatMap indexVariables)
  | .indexed _ is => is.flatMap termVariables
  | .perm _ i => termVariables i
  | _ => []

private partial def freshName (used : List String) (candidate : String) : String :=
  if used.contains candidate || used.contains ("final " ++ candidate) then
    freshName used (candidate ++ "'") else candidate

private def freshMap (avoid names : List String) : List (String × String) :=
  (names.foldl (fun (used,out) n =>
    let fresh := freshName used ("$generic " ++ toString out.length)
    (fresh :: used,out ++ [(n,fresh)])) (avoid ++ names,[])).2

/-- Freshen every signature binder before substituting its enclosing trait.
Parent arguments may contain names identical to the member's original names.
The returned object is a signature: bodies are checked with their original
declaration binders and instantiated simultaneously for execution. -/
def freshSignature (m : GenericFnDecl) (avoidTypes avoidTerms : List String) : GenericFnDecl :=
  let f := m.definition
  let signatureTypes := f.ret :: (f.params ++ f.needs).map (·.ty) ++ f.gives.map (·.2) ++
    m.bounds.flatMap (fun b => b.receiver :: b.types) ++ m.equalities.flatMap (fun (a,b) => [a,b])
  let avoidTypes := avoidTypes ++ signatureTypes.flatMap typeVariables
  let avoidTerms := avoidTerms ++ signatureTypes.flatMap indexVariables ++
    (f.needsP ++ f.givesP ++ m.bounds.flatMap (·.indices)).flatMap termVariables
  let typeNames := freshMap avoidTypes (m.parameters.map (·.name))
  let names := f.lparams ++ f.lresults ++ f.params.map (·.name) ++
    f.needs.map (·.name) ++ f.gives.map (·.1)
  let termNames := freshMap ("result" :: avoidTerms) names
  let rename := fun n => (termNames.lookup n).getD n
  let ts := typeNames.map fun (a,b) => (a,Ty.param b)
  let ls := termNames.map (fun (a,b) => (a,Term.var b)) ++
    (f.params ++ f.needs).map (fun a => ("final " ++ a.name,Term.var ("final " ++ rename a.name)))
  let f := substFn ts ls {f with body := none}
  {m with
    parameters := m.parameters.map fun a => {a with name := (typeNames.lookup a.name).getD a.name}
    bounds := m.bounds.map (substApplication ts ls)
    equalities := m.equalities.map fun (a,b) => (subst ts ls a,subst ts ls b)
    definition := {f with
      lparams := f.lparams.map rename
      lresults := f.lresults.map rename
      params := f.params.map fun a => {a with name := rename a.name}
      needs := f.needs.map fun a => {a with name := rename a.name}
      gives := f.gives.map fun (n,t) => (rename n,t)} }

def substituteParent (ts : Types) (ls : Indices) (m : GenericFnDecl) : GenericFnDecl :=
  let m := freshSignature m
    (ts.map (·.1) ++ ts.flatMap (fun (_,t) => typeVariables t))
    (ls.map (·.1) ++ ls.flatMap (fun (_,t) => termVariables t) ++
      ts.flatMap (fun (_,t) => indexVariables t))
  {m with
    definition := substFn ts ls m.definition
    bounds := m.bounds.map (substApplication ts ls)
    equalities := m.equalities.map fun (a,b) => (subst ts ls a,subst ts ls b)}

/-- A structural overlap pattern. Logical arguments are omitted deliberately,
not converted into distinct nominal type names. Associated projections must
be normalized before a structural head is tested. -/
partial def pattern (parameters : List String) : Ty → Option GenericHead.Pattern
  | .param n => parameters.idxOf? n |>.map GenericHead.Pattern.variable
  | .apply n ts _ => do return .node ("apply:" ++ n) (← ts.mapM (pattern parameters))
  | .named n | .indexed n _ => some (.node ("named:" ++ n) [])
  | .int w => some (.node s!"u{w}" [])
  | .sint w => some (.node s!"i{w}" [])
  | .targetInt w sign => some (.node s!"target:{sign}:{w}" [])
  | .char => some (.node "char" [])
  | .bool => some (.node "bool" [])
  | .str => some (.node "str" [])
  | .float w => some (.node s!"f{w}" [])
  | .unit => some (.node "unit" [])
  | .ptr t => do return .node "ptr" [← pattern parameters t]
  | .array t n => do return .node s!"array:{n}" [← pattern parameters t]
  | .slice t => do return .node "slice" [← pattern parameters t]
  | .perm n _ => some (.node ("permission:" ++ n) [])
  | .fnPtr ps r => do
      let args ← ps.mapM fun (m,t) => do
        return .node (toString (repr m)) [← pattern parameters t]
      return .node "fn" (args ++ [← pattern parameters r])
  | .externFn ps r => do return .node "extern" ((← ps.mapM (pattern parameters)) ++ [← pattern parameters r])
  | .assoc .. => none
  | .exist .. => none

def head (d : ImplDecl) : Option (List GenericHead.Pattern) :=
  (d.application.receiver :: d.application.types).mapM (pattern (d.parameters.map (·.name)))

def coherent (impls : List ImplDecl) : Except String Unit := do
  let mut previous : List (String × String × List GenericHead.Pattern) := []
  for d in impls do
    let some h := head d | throw s!"{d.name}: an implementation head is not structural"
    for (traitName,name,old) in previous do
      if traitName == d.application.name && GenericHead.overlap old h then
        throw s!"{d.name}: implementation overlaps {name}"
    previous := previous ++ [(d.application.name,d.name,h)]

/-- The subterm relationship is established structurally, before any runtime
layout erasure. Projections contribute no guessed size relationship. -/
partial def properSubterm (part whole : Ty) : Bool :=
  let children : List Ty := match whole with
    | .apply _ ts _ => ts
    | .ptr t | .array t _ | .slice t => [t]
    | .fnPtr ps r => r :: ps.map (fun (_,t) => t)
    | .externFn ps r => r :: ps
    | _ => []
  children.any fun t => part == t || properSubterm part t

def sizeRelation (caller callee : Ty) : SizeChange.Rel :=
  if caller == callee then .weak
  else if properSubterm callee caller then .strict else .unknown

def relationGraph (source target : Nat) (caller callee : List Ty) : SizeChange.Graph :=
  { source, target, rows := caller.length, cols := callee.length,
    entries := caller.flatMap fun x => callee.map (sizeRelation x) }

-- Repeated indices and a tie to a declaration's own logical parameter survive
-- simultaneous substitution; different constants remain different.
#guard subst [("T",.int 32)] [("k",.var "j")]
  (.apply "Pair" [.apply "Ref" [.param "T"] [.var "k"],
    .apply "Ref" [.param "T"] [.var "k"]] [.var "k"]) ==
  .apply "Pair" [.apply "Ref" [.int 32] [.var "j"],
    .apply "Ref" [.int 32] [.var "j"]] [.var "j"]
#guard pattern [] (.apply "Owner" [] [.const "a"]) ==
  pattern [] (.apply "Owner" [] [.const "b"])
#guard pattern [] (.apply "Phantom" [.int 32] []) !=
  pattern [] (.apply "Phantom" [.bool] [])
#guard sizeRelation (.apply "Wrap" [.param "T"] []) (.param "T") == .strict
#guard sizeRelation (.param "D") (.apply "Wrap" [.param "D"] []) == .unknown
#guard sizeRelation (.param "T") (.assoc "Next" (.param "T") [] [] "Out" []) == .unknown

end Proverb.Generics

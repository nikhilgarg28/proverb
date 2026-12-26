import Proverb.GenericDeclarations

namespace Proverb.Generics.Instantiation

/- The check of the core before chapter 13 (`Check`), a conservative
parameter-flow analysis, separate from G8. Extraction is weak: wrapping
followed by extraction may be finite yet rejected. The model of
`gen.recursion` as RFC 0124 has it is `CoreSpec.Instances`. -/
private inductive Operation where
  | function (name : String)
  | member (traitName member : String)
  | defaultBody (traitName member : String)
  | aggregate (name : String)
  | associated (traitName member : String)
  deriving BEq, Inhabited
private structure Query where
  operation : Operation
  arguments : List Ty
  deriving Inhabited
private structure Node where
  parameters : List String
  operation : Operation
  head : List Ty
  queries : List Query
  deriving Inhabited

private partial def typeQueries : Ty → List Query
  | .apply n ts _ => ⟨.aggregate n,ts⟩ :: ts.flatMap typeQueries
  | .assoc n s ts _ m _ => ⟨.associated n m,s :: ts⟩ :: (s :: ts).flatMap typeQueries
  | .ptr t | .array t _ | .slice t => typeQueries t
  | .fnPtr ps r => (r :: ps.map (·.2)).flatMap typeQueries
  | .externFn ps r => (r :: ps.map (·.2)).flatMap typeQueries
  | _ => []
private def targetQuery : CallTarget → Query
  | .function n ts _ => ⟨.function n,ts⟩
  | .member a n ts _ => ⟨.member a.name n,a.receiver :: a.types ++ ts⟩
private def operandQueries : Operand → List Query
  | .fnInstance t => let q := targetQuery t; q :: q.arguments.flatMap typeQueries
  | _ => []
private def argQueries : Arg → List Query
  | .val o => operandQueries o
  | _ => []
private def rvalQueries : RVal → List Query
  | .instance t args _ _ =>
      let q := targetQuery t
      q :: q.arguments.flatMap typeQueries ++ args.flatMap argQueries
  | .call n args _ _ => ⟨.function n,[]⟩ :: args.flatMap argQueries
  | .use o | .unary _ o => operandQueries o
  | .prim _ a b => operandQueries a ++ operandQueries b
  | .construct t fs => typeQueries t ++ fs.flatMap (fun (_,o) => operandQueries o)
  | .variant t _ os => typeQueries t ++ os.flatMap operandQueries
  | .struct _ fs => fs.flatMap (fun (_,o) => operandQueries o)
  | .enum _ _ os | .array os => os.flatMap operandQueries
  | .emptyArray t => typeQueries t
  | .arrayRepeat o _ => operandQueries o
  | .callPtr o args => operandQueries o ++ args.flatMap argQueries
  | _ => []
mutual
private def stmtQueries : Stmt → List Query
  | .seq a b => stmtQueries a ++ stmtQueries b
  | .logicalIf _ a b => stmtQueries a ++ stmtQueries b
  | .var _ t => typeQueries t
  | .assign _ r => rvalQueries r
  | .caseE o arms => operandQueries o ++ armQueries arms
  | .casePlace _ _ arms => armQueries arms
  | .loop _ b => stmtQueries b
  | .ret o _ | .deedStep (.runtimeReturn o ..) => operandQueries o
  | .holdCall _ n args _ _ => ⟨.function n,[]⟩ :: args.flatMap argQueries
  | .holdCallInstance _ target args _ _ => targetQuery target :: args.flatMap argQueries
  | .enterInstance _ enter exit _ _ =>
    [enter,exit].flatMap fun t => let q := targetQuery t; q :: q.arguments.flatMap typeQueries
  | .step n _ _ => [⟨.function n,[]⟩]
  | .stepInstance target _ _ => [targetQuery target]
  | .deedStep (.callInstance target ..) => [targetQuery target]
  | .deedStep (.runtimeCall _ name args ..) =>
    ⟨.function name,[]⟩ :: args.flatMap argQueries
  | .deedStep (.runtimeCallInstance _ target args ..) =>
    rvalQueries (.instance target args [] [])
  | _ => []
private def armQueries : Arms → List Query
  | .nil => []
  | .cons _ _ b rest => stmtQueries b ++ armQueries rest
end
private def functionQueries (f : FnDecl) : List Query :=
  (f.ret :: (f.params ++ f.needs).map (·.ty) ++ f.gives.map (·.2)).flatMap typeQueries ++
    f.body.toList.flatMap stmtQueries
private def nodes (p : Program) : List Node := Id.run do
  let mut ns := p.fns.map fun f => ⟨[],.function f.name,[],functionQueries f⟩
  for f in p.genericFns do
    let parameters := f.parameters.map (·.name)
    ns := ns ++ [⟨parameters,.function f.definition.name,parameters.map Ty.param,functionQueries f.definition⟩]
  for t in p.traits do
    for m in t.members do
      if m.definition.body.isSome then
        let parameters := "Self" :: t.parameters.map (·.name) ++ m.parameters.map (·.name)
        ns := ns ++ [⟨parameters,.defaultBody t.name m.definition.name,parameters.map Ty.param,functionQueries m.definition⟩]
  for d in p.impls do
    let head := d.application.receiver :: d.application.types
    let parameters := d.parameters.map (·.name)
    for a in d.associated do
      ns := ns ++ [⟨parameters,.associated d.application.name a.name,head,typeQueries a.value⟩]
    if let some t := p.traits.find? (·.name == d.application.name) then
      for declared in t.members do
        if let some m := d.members.find? (·.definition.name == declared.definition.name) then
          let own := m.parameters.map (·.name)
          ns := ns ++ [⟨parameters ++ own,.member t.name m.definition.name,
            head ++ own.map Ty.param,functionQueries m.definition⟩]
        else if declared.definition.body.isSome then
          let own := declared.parameters.zipIdx.map fun (_,i) =>
            (List.range (parameters.length + 1)).foldl
              (fun n _ => if parameters.contains n then n ++ "'" else n) s!"$method {i}"
          ns := ns ++ [⟨parameters ++ own,.member t.name declared.definition.name,
            head ++ own.map Ty.param,[⟨.defaultBody t.name declared.definition.name,head ++ own.map Ty.param⟩]⟩]
  for d in p.genericStructs do
    let ps := d.parameters.map (·.name)
    ns := ns ++ [⟨ps,.aggregate d.definition.name,ps.map Ty.param,d.definition.fields.flatMap (fun (_,t) => typeQueries t)⟩]
  for d in p.genericEnums do
    let ps := d.parameters.map (·.name)
    ns := ns ++ [⟨ps,.aggregate d.definition.name,ps.map Ty.param,d.definition.variants.flatMap (fun (_,ts) => ts.flatMap typeQueries)⟩]
  return ns

private partial def hasProjection : Ty → Bool
  | .assoc .. => true
  | .apply _ ts _ => ts.any hasProjection
  | .ptr t | .array t _ | .slice t => hasProjection t
  | .fnPtr ps r => hasProjection r || ps.any (fun (_,t) => hasProjection t)
  | .externFn ps r => hasProjection r || ps.any (fun (_,t) => hasProjection t)
  | _ => false
private partial def patternVars : GenericHead.Pattern → List Nat
  | .variable n => [n]
  | .node _ cs => cs.flatMap patternVars
private partial def contains (part : GenericHead.Pattern) (whole : GenericHead.Pattern) : Bool :=
  part == whole || match whole with
  | .variable _ => false
  | .node _ cs => cs.any (contains part)
private def patterns (ps : List String) (side : Nat) (ts : List Ty) : List GenericHead.Pattern :=
  ts.zipIdx.map fun (t,i) => GenericHead.rename side
    ((pattern ps t).getD (.variable (ps.length + i)))

structure Flow where
  source : Nat
  target : Nat
  grows : Bool
  deriving BEq, Inhabited, Repr
private def edges (source target : Nat) (src dst : Node) (q : Query) : List Flow := Id.run do
  if q.operation != dst.operation || q.arguments.length != dst.head.length then return []
  let sp := patterns src.parameters 0 (q.arguments ++ src.parameters.map Ty.param)
  let tp := patterns dst.parameters 1 (dst.head ++ dst.parameters.map Ty.param)
  let count := q.arguments.length
  let some observed := GenericHead.solveObserved ((sp.take count).zip (tp.take count))
    (sp.drop count ++ tp.drop count) | return []
  let caller := observed.take src.parameters.length
  let callee := observed.drop src.parameters.length
  let unknown := q.arguments.any hasProjection
  return caller.zipIdx.flatMap fun (a,i) => callee.zipIdx.filterMap fun (b,j) =>
    if unknown then some ⟨source+i,target+j,true⟩
    else if a == b || contains b a then some ⟨source+i,target+j,false⟩
    else if (patternVars a).any (patternVars b |>.contains) then some ⟨source+i,target+j,true⟩
    else none

/-- This bound counts possible reachability facts, not specialization depth. -/
def reachability (count : Nat) (edges : List Flow) : List (Nat × Nat) :=
  (List.range (count * count + 1)).foldl (fun known _ =>
    (known ++ known.flatMap (fun (a,b) => known.filterMap fun (c,d) =>
      if b == c then some (a,d) else none)).eraseDups)
    (edges.map fun e => (e.source,e.target))
def finite (count : Nat) (edges : List Flow) : Bool :=
  let reach := reachability count edges
  !(edges.any fun e => e.grows && (e.source == e.target || reach.contains (e.target,e.source)))
def check (p : Program) : Except String Unit := do
  let ns := nodes p
  let offsets := (ns.foldl (fun (out,total) n => (out ++ [total],total + n.parameters.length)) ([],0)).1
  let graph := ns.zip offsets |>.flatMap fun (src,i) => src.queries.flatMap fun q =>
    ns.zip offsets |>.flatMap fun (dst,j) => edges i j src dst q
  if !finite (ns.foldl (fun n d => n + d.parameters.length) 0) graph then
    throw "recursive instantiation can grow an ordinary type parameter"

#guard finite 2 [⟨0,1,false⟩,⟨1,0,false⟩]
#guard !(finite 2 [⟨0,1,true⟩,⟨1,0,false⟩])
#guard finite 2 [⟨0,1,true⟩]
private def recursive (growing : Bool) (deedCall : Bool := false) : Program := Id.run do
  let target := CallTarget.function "recur"
    [if growing then .apply "Wrap" [.param "T"] [] else .param "T"] []
  let call := if deedCall then Stmt.deedStep (.runtimeCallInstance (.loc "r") target [] [] [] [])
    else Stmt.assign (.loc "r") (.instance target [] [] [])
  return {genericFns := [{parameters := [{name := "T",discard := false}],definition := {
    name := "recur",body := some (blk [.var "r" .unit,call,.ret .unit []])}}]}
#guard (check (recursive false)).isOk
#guard !(check (recursive true)).isOk
#guard (check (recursive false true)).isOk
#guard !(check (recursive true true)).isOk
private def addressGrowth : Program := {
  genericFns := [{parameters := [{name := "T",discard := false}],definition := {
    name := "address",body := some (.ret (.fnInstance (.function "address"
      [.apply "Wrap" [.param "T"] []] [])) [])}}] }
#guard !(check addressGrowth).isOk
private def typeGrowth : Program := {
  genericStructs := [{parameters := [{name := "T",discard := false}],definition := {
    name := "Nest",fields := [("next",.ptr (.apply "Nest" [.apply "Wrap" [.param "T"] []] []))]}}] }
#guard !(check typeGrowth).isOk

end Proverb.Generics.Instantiation

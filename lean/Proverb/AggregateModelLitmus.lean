import Proverb.TypedPostconditionLitmus
import Proverb.RuntimeModel

/-! Products use actual fields and retain nominal model identity after physical
layout renaming. These ordinary kernel certificates grant no runtime authority. -/
namespace Proverb.AggregateModelLitmus
open Litmus
abbrev Term := ProofKernel.Term
private def c (n : String) : Term := .constant n []
private def apps (f : Term) (xs : List Term) : Term := xs.foldl ProofKernel.Term.app f
private def eq (ty a b : Term) : Term := apps (.constant "Eq" [1]) [ty,a,b]
private def refl (ty a : Term) : Term := apps (.constant "Eq.refl" [1]) [ty,a]

private def transport (ty left right evidence predicate premise : Term) : Term :=
  let motive := .lam ty (.lam (eq (RuntimeModel.shift 1 ty) (RuntimeModel.shift 1 left) (.bound 0))
    (.app (RuntimeModel.shift 2 predicate) (.bound 1)))
  apps (.constant "Eq.rec" [0,1]) [ty,left,motive,premise,right,evidence]

def sample (seed fault : Nat) : Program := Id.run do
  let name := s!"Pair{seed%17}"
  let n := seed*19%65536
  let ty := Ty.named name
  let declaration : StructDecl := {
    name,copy := true,plain := true,fields := [("n",.int 32),("flag",.bool)]
    modelOrigin := if seed%2 == 0 then none else some {name := s!"Source{seed%13}",arguments := [c "Int"]}}
  let p : Program := {structs := [declaration]}
  let .ok model := RuntimeModel.type p [] ty | return p
  let identity : FnDecl := {
    name := "keep",params := [{name := "x",ty,mode := .val}],ret := ty
    body := some (.ret (mv "x") [])
    typedPostcondition := some {
      condition := .lam model (.lam model (eq model (.bound 0) (.bound 1)))
      proof := .lam model (refl model (.bound 0))}}
  let main : FnDecl := {
    name := "main",ret := .int 32
    body := some (blk [
      letv "p" ty (.struct name [("n",.nat n),("flag",.bool (seed%3 == 0))]),
      letv "q" ty (.call "keep" [.val (cp "p")] [] []),
      .ret (.copy (.field "q" "n")) []])
    typedPostcondition := some {
      condition := .lam (c "Nat") (eq (c "Nat") (.bound 0) (.nat (toString (if fault == 1 then n+1 else n))))
      proof := .pi model (.sort 0)}}
  -- The callee contributes exactly its equality contract, so rewrite the field
  -- projection along it with Eq.rec instead of assuming the call result.
  let .ok (shape,fields) := RuntimeModel.structModel p [] ty | return p
  let (tail,marker) := RuntimeModel.marker shape.origin
  let .ok value := RuntimeModel.productValue fields tail [.nat (toString n),c (if seed%3 == 0 then "Bool.true" else "Bool.false")] marker | return p
  let .ok projection := RuntimeModel.project fields tail (.bound 0) 0 | return p
  let predicate : Term := .lam model (eq (c "Nat") projection (.nat (toString n)))
  -- keep's fact is q = p. Symmetry carries the known property of p back to q.
  let symmetry := transport model (.bound 1) value (.bound 0)
    (.lam model (eq model (.bound 0) (.bound 2))) (refl model (.bound 1))
  let proof := .lam model (.lam (eq model (.bound 0) value)
    (transport model value (.bound 1) symmetry (RuntimeModel.shift 2 predicate) (refl (c "Nat") (.nat (toString n)))))
  let main := {main with typedPostcondition := main.typedPostcondition.map fun post => {post with
    proof := if fault == 2 then c "True.intro" else proof}}
  let p := {p with fns := [identity,main]}
  if fault == 3 then return {p with structs := [{declaration with modelOrigin := some {name := "Different"}}]}
  if fault == 4 then return {p with structs := [{declaration with modelOrigin := some {name,arguments := [c "True"]}}]}
  if fault == 5 then return {p with fns := [{identity with typedPostcondition := identity.typedPostcondition.map fun post =>
    {post with condition := .lam model (.lam model (eq (c "Nat") (.bound 0) (.bound 1)))}},main]}
  return p

private def extractedField (field : String) : Program :=
  {structs := [{name := "Ticket",fields := [("row",u32),("seat",u32)],linear := true}]
   fns := [{
     name := "main",ret := u32,
     body := some (blk [
       letv "t" (.named "Ticket") (.struct "Ticket" [("row",.nat 7),("seat",.nat 42)]),
       .destruct "t", letv "v" u32 (.use (.copy (.field "t" field))),
       .drop (.field "t" "row"), .ret (cp "v") []]),
     typedPostcondition := some {
       condition := .lam (c "Nat") (eq (c "Nat") (.bound 0) (.nat "42")),
       proof := refl (c "Nat") (.nat "42")}}]}

private def indexedRecord : GenericStructDecl := {
  parameters := [{name := "T"}]
  indices := ["key"]
  definition := {name := "Parcel",fields := [("value",.param "T")],plain := true}}

private def indexedProjection (value : Nat) (wrongBody wrongKey : Bool) : Program := Id.run do
  let p : Program := {genericStructs := [indexedRecord]}
  let ghost := Ty.apply "Parcel" [u32] [.var "key"]
  let actual := Ty.apply "Parcel" [u32] [.const "issued"]
  let .ok (shape, fields) := RuntimeModel.structModel p [] ghost | return p
  let .ok model := RuntimeModel.type p [] ghost | return p
  let (tail, _) := RuntimeModel.marker shape.origin
  let .ok field := RuntimeModel.project fields tail (.bound 0) 0 | return p
  let read : GenericFnDecl := { definition := {
    name := "read", lparams := ["key"], ret := u32
    params := [{name := "parcel",ty := ghost,mode := .val}]
    body := some (.ret (if wrongBody then .nat (value+1) else .copy (.field "parcel" "value")) [])
    typedPostcondition := some {
      condition := .lam model (.lam (c "Nat") (eq (c "Nat") (.bound 0) (RuntimeModel.shift 1 field)))
      proof := .lam model (refl (c "Nat") field)}}}
  let main : FnDecl := {
    name := "main", ret := u32
    body := some (blk [
      letv "parcel" actual (.construct actual [("value",.nat value)]),
      letv "answer" u32 (.instance (.function "read" [] [.const (if wrongKey then "other" else "issued")])
        [.val (mv "parcel")] [] []),
      .ret (mv "answer") []])}
  return {p with genericFns := [read], fns := [main]}

#guard let p : Program := {genericStructs := [indexedRecord]}
  let first := Ty.apply "Parcel" [u32] [.var "first"]
  let second := Ty.apply "Parcel" [u32] [.var "second"]
  first != second && (RuntimeModel.type p [] first).isOk &&
    (RuntimeModel.type p [] first).toOption == (RuntimeModel.type p [] second).toOption &&
    !(RuntimeModel.snapshotType p first).isOk

def tests : List Test := [
  {name := "a consuming record pattern proves the selected field value",rule := "values.open.move",
   accept := true,prog := extractedField "seat",run := some (.returned "42")},
  {name := "a consuming record pattern cannot prove the sibling field value",rule := "values.open.move",
   accept := false,prog := extractedField "row"},
  {name := "an indexed runtime record has a structural field model",rule := "types.logical.model.structural",
   accept := true,prog := indexedProjection 42 false false,run := some (.returned "42")},
  {name := "an indexed field model cannot certify a different value",rule := "logic.theory",
   accept := false,prog := indexedProjection 40 true false},
  {name := "a common runtime model cannot replace a different logical index",rule := "types.logical.model.structural",
   accept := false,prog := indexedProjection 42 false true}] ++ (List.range 4).flatMap fun seed => (List.range 6).map fun fault => {
  name := s!"aggregate model {seed} certificate fault {fault}"
  rule := if fault == 0 then "types.logical.model.structural" else "logic.theory"
  accept := fault == 0,prog := sample seed fault
  run := if fault == 0 then some (.returned (toString (seed*19%65536))) else none}

def generated (seed : Nat) : Program × Bool := (sample (seed/6+17) (seed%6),seed%6 == 0)
def generatedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let (p,expected) := generated seed
    (checkProgram p (some env)).isOk == expected

def generatedIndexedChecks (env : Lean.Environment) (count : Nat) : Bool :=
  (List.range count).all fun seed =>
    let fault := seed % 3
    let value := seed*137%65536
    let p := indexedProjection value (fault == 1) (fault == 2)
    (checkProgram p (some env)).isOk == (fault == 0) &&
      (fault != 0 || runMain p == .returned (toString value))
end Proverb.AggregateModelLitmus

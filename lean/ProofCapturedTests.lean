import Proverb.ProofCaptured
open Proverb Proverb.ProofJoin Proverb.ProofCaptured

private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (a b : ProofKernel.Term) : ProofKernel.Term :=
  [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def point (path : TypedPostcondition.StatementPath) : ProofControl.SourcePoint := {
  id := 20, boundary := {path := [],phase := .after}
  kernel := {
    telescope := [
      {origin := .callResult path "old" (.int 32),domain := c "Nat"},
      {origin := .callGuarantee path,domain := eq (.bound 0) (.nat "7")}]
    models := [], evidence := [], entryInputs := []
    locals := [{name := "x",ty := .int 32,value := some (.nat "0")}],readable := ["x"]}
  source := {scopes := [0,1],facts := [
    {origin := .named 8,owner := 1,type := eq (.bound 1) (.nat "7"),proof := .bound 0}]}}
private def snapshot : Snapshot := {
  id := 8,owner := 1,signature := .pi (c "Nat") (.sort 0)
  family := .lam (c "Nat") (eq (.bound 0) (.nat "7")),values := [.bound 1]}

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let points := [point [.seqLeft],point [.seqRight]]
  let .ok common := mergeCommon env [] points | throw (IO.userError "common context failed")
  let .ok automatic := mergeNamed env [] points
    | throw (IO.userError "automatic historical capture recovery failed")
  require "named joins recover an old capture while keeping the known family"
    (automatic.point.source.facts[0]!.type == eq (.bound 1) (.nat "7") &&
      (automatic.point.kernel.capture "x").toOption == some (.nat "0"))
  let literal := {points[1]! with
    kernel := {points[1]!.kernel with telescope := []}
    source := {points[1]!.source with facts := [{
      origin := .named 8,owner := 1,
      type := eq (.nat "7") (.nat "7"),proof := [c "Nat",.nat "7"].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])}]}}
  let .ok mixed := mergeNamed env [] [points[0]!,literal]
    | throw (IO.userError "literal and historical variable could not share a capture")
  require "a literal on one arm can inhabit the other arm's capture model"
    (mixed.point.source.facts[0]!.type == eq (.bound 1) (.nat "7"))
  let plus (n : ProofKernel.Term) := [n,.nat "1"].foldl ProofKernel.Term.app (c "Nat.add")
  let compound := {points[0]! with
    kernel := {points[0]!.kernel with telescope := [
      {origin := points[0]!.kernel.telescope[0]!.origin,domain := c "Nat"},
      {origin := points[0]!.kernel.telescope[1]!.origin,domain := eq (plus (.bound 0)) (.nat "7")}]}
    source := {points[0]!.source with facts := [{
      origin := .named 8,owner := 1,type := eq (plus (.bound 1)) (.nat "7"),proof := .bound 0}]}}
  let .ok compoundJoin := mergeNamed env [] [compound,literal]
    | throw (IO.userError "compound expression and literal did not share a historical capture")
  require "compound captures retain the surrounding equality and its known right side"
    (compoundJoin.point.source.facts[0]!.type == eq (.bound 1) (.nat "7") &&
      (compoundJoin.point.kernel.capture "x").toOption == some (.nat "0"))
  let compoundFact := compoundJoin.point.source.facts[0]!
  let compoundLemma : SourceLemma := {
    domains := compoundJoin.point.kernel.telescope.map (·.domain),
    goal := compoundFact.type,proof := compoundFact.proof}
  let compoundEdges ← compoundJoin.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments compoundFact.type | throw (IO.userError "compound image missing")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "a compound named witness is checked on every predecessor"
    (instantiate env [] compoundLemma compoundEdges).isOk
  require "a compound old-value proof does not describe current runtime contents"
    (!(instantiate env [] {compoundLemma with goal := eq (.nat "0") (.nat "7")} compoundEdges).isOk)
  let forgedCompound := {compound with source := {compound.source with
    facts := compound.source.facts.map fun f => {f with proof := c "True.intro"}}}
  require "an invalid compound witness cannot enter the shared context"
    (!(mergeNamed env [] [forgedCompound,literal]).isOk)
  require "native inference checks unused malformed domains too"
    (!(ProofKernel.infer env [] (.lam (.nat "1") (.nat "0"))).isOk)
  require "different universe numerals reject without an increasing recovery chain"
    (!(recoverImages env [] common [.sort 1,.sort 2]).isOk)
  let boolEq (a b : ProofKernel.Term) := [c "Bool",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
  let notBool (b : ProofKernel.Term) := [.lam (c "Bool") (c "Bool"),c "Bool.true",c "Bool.false",b].foldl
    ProofKernel.Term.app (.constant "Bool.rec" [1])
  let boolCompound := {compound with
    kernel := {compound.kernel with telescope := [
      {origin := compound.kernel.telescope[0]!.origin,domain := c "Bool"},
      {origin := compound.kernel.telescope[1]!.origin,domain := boolEq (notBool (.bound 0)) (c "Bool.false")}]}
    source := {compound.source with facts := [{
      origin := .named 8,owner := 1,
      type := boolEq (notBool (.bound 1)) (c "Bool.false"),proof := .bound 0}]}}
  let boolLiteral := {literal with source := {literal.source with facts := [{
    origin := .named 8,owner := 1,type := boolEq (c "Bool.false") (c "Bool.false"),
    proof := [c "Bool",c "Bool.false"].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])}]}}
  let .ok boolJoin := mergeNamed env [] [boolCompound,boolLiteral]
    | throw (IO.userError "Boolean compound expression was assigned the wrong model")
  require "compound inference preserves the actual Boolean model"
    (boolJoin.point.source.facts[0]!.type == boolEq (.bound 1) (c "Bool.false"))
  let generic := points.map fun p => {p with
    kernel := {p.kernel with telescope := [
      {origin := p.kernel.telescope[0]!.origin,domain := .sort 1},
      {origin := p.kernel.telescope[1]!.origin,domain := .bound 0}]}
    source := {p.source with facts := [{
      origin := .named 8,owner := 1,
      type := [.bound 1,.bound 0,.bound 0].foldl ProofKernel.Term.app (.constant "Eq" [1]),
      proof := [.bound 1,.bound 0].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])}]}}
  let .ok genericJoin := mergeNamed env [] generic
    | throw (IO.userError "dependent historical model could not be recovered")
  require "a historical generic model is introduced before its dependent value"
    (genericJoin.point.kernel.telescope.map (·.domain) == [
      .sort 1,.bound 0,[.bound 1,.bound 0,.bound 0].foldl ProofKernel.Term.app (.constant "Eq" [1])])
  let nested := points.map fun p => {p with source := {p.source with facts := [
    {origin := .named 8,owner := 1,
      type := .pi (c "Nat") (eq (.bound 2) (.bound 0)),
      proof := .lam (c "Nat") (.bound 1)}]}}
  require "a lambda-local binder is never mistaken for an outer historical capture"
    (!(mergeNamed env [] nested).isOk)
  let nested := points.map fun p => {p with source := {p.source with facts := [
    {origin := .named 8,owner := 1,
      type := .pi (c "Nat") (eq (.bound 2) (.bound 2)),
      proof := .lam (c "Nat") ([c "Nat",.bound 2].foldl ProofKernel.Term.app (.constant "Eq.refl" [1]))}]}}
  let .ok nestedJoin := mergeNamed env [] nested
    | throw (IO.userError "historical capture under a binder failed")
  require "family-local binders survive historical argument recovery"
    (nestedJoin.point.source.facts[0]!.type == .pi (c "Nat") (eq (.bound 2) (.bound 2)))
  let .ok joined := extend env [] common points [snapshot,snapshot]
    | throw (IO.userError "historical captures failed")
  let fact := joined.point.point.source.facts[0]!
  require "historical captures are fresh logical arguments, not current runtime contents"
    (joined.point.point.kernel.telescope.length == 2 &&
      (joined.point.point.kernel.capture "x").toOption == some (.nat "0") &&
      joined.snapshot.values == [.bound 1])
  let source : SourceLemma := {
    domains := joined.point.point.kernel.telescope.map (·.domain),goal := fact.type,proof := fact.proof}
  let edges ← joined.point.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments fact.type | throw (IO.userError "capture substitution failed")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "one named old-value proof transports to every actual predecessor"
    (instantiate env [] source edges).isOk
  require "old-value evidence cannot prove the current value is seven"
    (!(instantiate env [] {source with goal := eq (.nat "0") (.nat "7")} edges).isOk)
  require "a forged capture cannot reuse the stored proof"
    (!(extend env [] common points [snapshot,{snapshot with values := [.nat "0"]}]).isOk)
  require "a missing capture argument rejects"
    (!(extend env [] common points [snapshot,{snapshot with values := []}]).isOk)
  require "a mismatched signature rejects"
    (!(extend env [] common points [snapshot,{snapshot with signature := .sort 0}]).isOk)
  require "a different family cannot borrow another family's stored witness"
    (!(extend env [] common points [snapshot,{snapshot with family := .lam (c "Nat") (c "False")}]).isOk)
  require "all predecessors must carry the same declaration identity"
    (!(extend env [] common points [snapshot,{snapshot with id := 9}]).isOk)
  require "a live but different lexical owner does not replace the declaration owner"
    (!(extend env [] common points [snapshot,{snapshot with owner := 0}]).isOk)
  let missing := points.modify 1 fun p => {p with source := {p.source with facts := []}}
  require "another path cannot provide a missing named proof"
    (!(extend env [] common missing [snapshot,snapshot]).isOk)
  require "a snapshot cannot outlive its lexical declaration"
    (!(extend env [] {common with point := {common.point with source := {common.point.source with scopes := [0]}}}
      points [snapshot,snapshot]).isOk)
  require "all actual predecessor contexts must be supplied"
    (!(extend env [] common points [snapshot]).isOk)
  let duplicate := points.modify 1 fun p => {p with source := {p.source with facts := p.source.facts ++ p.source.facts}}
  require "duplicate named witnesses are ambiguous"
    (!(extend env [] common duplicate [snapshot,snapshot]).isOk)
  let forged := points.modify 1 fun p => {p with source := {p.source with
    facts := p.source.facts.map fun f => {f with proof := c "True.intro"}}}
  require "stored named witness validation cannot be omitted"
    (!(extend env [] common forged [snapshot,snapshot]).isOk)
  IO.println "proof-captured: historical values, dependent witness transport and rejection controls passed"

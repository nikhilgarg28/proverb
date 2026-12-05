import Proverb.SourceFactScope

namespace SourceFactScopeTests
open Proverb Proverb.SourceFactScope

private def t (name : String) : Term := .var name
private def cp (name : String) : Operand := .copy (.loc name)
private def eq (a b : Term) : Term := Term.mk2 "eq" a b
private def ne (a b : Term) : Term := Term.mk2 "ne" a b
private def proof (term : Term) : Code := .leaf (.let_ "proof" term)
private def ret : Code := .leaf (.ret .unit [])
private def block : List Code → Code
  | [] => .leaf .skip
  | [x] => x
  | x :: xs => .seq x (block xs)
private def branch (test : Operand) (yes no : Code) : Code :=
  .caseE test (.cons "true" [] yes (.cons "false" [] no .nil))
private def value (name : String) (ty : Ty) (r : RVal) : Code :=
  block [.leaf (.var name ty),.leaf (.assign (.loc name) r)]
private def keep : FnDecl := {
  name := "keep",params := [⟨"n",.val,.int 32⟩],ret := .int 32
  givesP := [eq (t "result") (t "n")]
  body := some (.ret (cp "n") [])}
private def assertFn : FnDecl := {
  name := "assert",params := [⟨"condition",.val,.bool⟩],ret := .unit
  givesP := [t "condition"]
  body := some ((branch (cp "condition") ret (.leaf .abort)).erase)}
private def learn (name : String := "x") : Code :=
  .leaf (.assign (.loc name) (.call "keep" [.val (cp "n")] [] []))
private def callAssert : Code := block [
  value "assertResult" .unit (.call "assert" [.val (cp "c")] [] []),
  .leaf (.end_ "assertResult")]
private def parameters : List Param := [⟨"n",.val,.int 32⟩,⟨"c",.val,.bool⟩,⟨"b",.val,.bool⟩]
private def fn (code : Code) (gives : List Term := []) (retTy : Ty := .unit) : FnDecl :=
  {name := "test",params := parameters,ret := retTy,givesP := gives,body := some code.erase}
private def program (function : FnDecl) : Program := {fns := [keep,assertFn,function]}
private def succeeds {α : Type} : Except String α → Bool
  | .ok _ => true | .error _ => false
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def expect (name : String) (code : Code) (accept : Bool)
    (gives : List Term := []) (retTy : Ty := .unit) : IO Unit := do
  let function := fn code gives retTy
  let result := SourceFactScope.checkFn (program function) function code
  unless succeeds result == accept do
    let detail := match result with | .ok _ => "accepted" | .error e => e
    throw (IO.userError s!"{name}: expected {accept}, got {detail}")

private def rootEquivalent (name : String) (body : Code) (accept : Bool)
    (gives : List Term := []) (retTy : Ty := .unit) : IO Unit := do
  let code := Code.scope 91 body
  require s!"{name}: root overlay must be eligible" code.rootScopeIsRedundant
  let function := fn code gives retTy
  let p := program function
  let ordinary := succeeds (Proverb.checkFn p function)
  let withScope := succeeds (SourceFactScope.checkFn p function code)
  require s!"{name}: omitted and retained overlays disagree" (ordinary == withScope)
  require s!"{name}: both checkers must match the planted verdict" (ordinary == accept)

def run : IO Unit := do
  let arms := Cases.cons "Off" [] ret (.cons "On" [] ret .nil)
  let tag := Code.casePlace .shr (.loc "r") arms
  let tagFn := {(fn tag) with params := [⟨"r", .shr, .named "Signal"⟩]}
  let tagProgram := {(program tagFn) with enums := [{name := "Signal", variants := [("Off",[]),("On",[.int 32])]}]}
  require "actual tag-only enum scope" (succeeds (SourceFactScope.checkFn tagProgram tagFn tag))
  require "borrowed-case metadata cannot change the mode"
    (!succeeds (SourceFactScope.checkFn tagProgram tagFn (.casePlace .mut (.loc "r") arms)))
  require "borrowed-case metadata cannot change the place"
    (!succeeds (SourceFactScope.checkFn tagProgram tagFn (.casePlace .shr (.loc "other") arms)))
  let relation := eq (t "x") (t "n")
  let declare := Code.leaf (.var "x" (.int 32))
  let leaking := block [declare,.scope 1 (learn "x"),proof relation,ret]
  let function := fn leaking
  require "ordinary core semantics are unchanged" (succeeds (Proverb.checkProgram (program function)))
  expect "inner call guarantee expires after assigning an outer place" leaking false
  expect "outer call guarantee remains visible inside and after a block"
    (block [declare,learn "x",.scope 1 (proof relation),proof relation,ret]) true
  expect "explicit prove cannot launder an inner call fact"
    (block [declare,.scope 1 (block [learn "x",proof relation]),proof relation,ret]) false
  expect "duplicate inner proof does not delete an earlier outer fact"
    (block [declare,learn "x",.scope 1 (block [proof relation,proof relation]),proof relation,ret]) true
  expect "return postcondition cannot use an exited call guarantee"
    (block [declare,.scope 1 (learn "x"),.leaf (.ret (cp "x") [])]) false
    [eq (t "result") (t "n")] (.int 32)
  expect "return checks its guarantee before the active source scope exits"
    (block [declare,.scope 1 (block [learn "x",.leaf (.ret (cp "x") [])])]) true
    [eq (t "result") (t "n")] (.int 32)
  expect "ordinary assert fact expires"
    (block [.scope 1 (.assertion (cp "c")),proof (t "c"),ret]) false
  expect "ordinary assert remains usable in its block"
    (block [.scope 1 (block [.assertion (cp "c"),proof (t "c")]),ret]) true
  expect "an assertion function is an ordinary scoped call"
    (block [.scope 1 callAssert,proof (t "c"),ret]) false
  expect "source flow guard survives a containing lexical exit"
    (block [.scope 1 (branch (cp "c") ret (.leaf .skip)),proof (t "c").not_,ret]) true
  expect "aborting condition guard differs from an ordinary assertion fact"
    (block [.scope 1 (branch (cp "c") (.leaf .skip) (.leaf .abort)),proof (t "c"),ret]) true
  let guarded := block [
    value "test" .bool (.prim "eq" (cp "n") (.nat 1)),
    branch (cp "test") ret (.leaf .skip),.leaf (.end_ "test")]
  expect "primitive relation remains part of the surviving symbolic guard"
    (block [.scope 1 guarded,proof (ne (t "n") (.nat 1)),ret]) true
  expect "the control fact never retargets a changed capture"
    (block [.scope 1 guarded,.leaf (.drop (.loc "n")),
      .leaf (.assign (.loc "n") (.use (.nat 1))),proof (ne (t "n") (.nat 1)),ret]) false
  expect "common facts from exited sibling scopes do not survive intersection"
    (block [branch (cp "b") (.scope 1 callAssert) (.scope 2 callAssert),proof (t "c"),ret]) false
  expect "synthetic branch structure does not invent source scopes"
    (block [branch (cp "b") callAssert callAssert,proof (t "c"),ret]) true
  expect "one private branch fact is not a common join fact"
    (block [branch (cp "b") callAssert (.leaf .skip),proof (t "c"),ret]) false
  expect "an outer fact stays visible through both sibling scopes"
    (block [callAssert,branch (cp "b") (.scope 1 (proof (t "c")))
      (.scope 2 (proof (t "c"))),proof (t "c"),ret]) true
  expect "break unwinds inner anonymous facts"
    (block [.loop "L" (.scope 1 (block [callAssert,.leaf (.brk "L")])),proof (t "c"),ret]) false
  expect "break retains an outer anonymous fact"
    (block [callAssert,.loop "L" (.scope 1 (.leaf (.brk "L"))),proof (t "c"),ret]) true
  expect "a loop false-condition exit carries its actual guard"
    (block [.loop "L" (.scope 1 (branch (cp "c") (.leaf (.cont "L")) (.leaf (.brk "L")))),
      proof (t "c").not_,ret]) true
  expect "an independent break does not carry the false-condition fact"
    (block [.loop "L" (.scope 1 (branch (cp "b") (.leaf (.brk "L"))
      (branch (cp "c") (.leaf (.cont "L")) (.leaf (.brk "L"))))),proof (t "c").not_,ret]) false
  expect "continue unwinds its source scopes before checking the loop head"
    (block [.loop "L" (.scope 1 (branch (cp "b")
      (block [callAssert,.leaf (.cont "L")]) (.leaf (.brk "L")))),ret]) true
  expect "nested labelled break removes each exited lexical scope"
    (block [.loop "Outer" (.scope 1 (.loop "Inner" (.scope 2
      (block [callAssert,.leaf (.brk "Outer")])))),proof (t "c"),ret]) false
  expect "nested labelled continue unwinds to the correct loop head"
    (block [.loop "Outer" (.scope 1 (branch (cp "b")
      (.loop "Inner" (.scope 2 (block [callAssert,.leaf (.cont "Outer")])))
      (.leaf (.brk "Outer")))),ret]) true
  expect "unreachable explicit source proof is not silently ignored"
    (block [ret,proof (.bool false)]) false
  expect "active scope identifiers cannot alias"
    (.scope 1 (.scope 1 ret)) false
  expect "scope zero is reserved for the permanent function frame"
    (.scope 0 ret) false
  expect "disjoint scopes may reuse an identifier without sharing facts"
    (block [.scope 1 callAssert,.scope 1 (proof (t "c")),ret]) false
  let hidden := Code.leaf (branch (cp "c") ret ret).erase
  expect "a leaf cannot hide nested source control" hidden false
  let function := fn ret
  require "metadata cannot erase to a different return"
    (!succeeds (SourceFactScope.checkFn (program function) function (.leaf .abort)))
  let permission := Ty.perm "Ticket" (.nat 0)
  let transfer := Code.scope 1 (Code.leaf (.ret .unit ["ticket"]))
  let transferFn : FnDecl := {
    name := "transfer",needs := [⟨"ticket",.val,permission⟩],gives := [("out",permission)]
    body := some transfer.erase}
  let permissions : Program := {perms := [("Ticket",true)],fns := [transferFn]}
  require "source scopes preserve a linear permission without inventing a copy"
    (succeeds (SourceFactScope.checkFn permissions transferFn transfer))
  let duplicateTransfer := Code.scope 1 (Code.leaf (.ret .unit ["ticket","ticket"]))
  let duplicateFn := {transferFn with
    gives := [("out1",permission),("out2",permission)]
    body := some duplicateTransfer.erase}
  require "scope metadata cannot authorize returning one permission twice"
    (!succeeds (SourceFactScope.checkFn {permissions with fns := [duplicateFn]} duplicateFn duplicateTransfer))
  -- Systematically vary wrapping depth and whether an earlier outer fact exists.
  -- The negative half distinguishes the scope rule from ordinary core checking.
  for depth in List.range 40 do
    let wrap := fun code => (List.range (depth + 1)).foldl
      (fun body id => Code.scope (id + 1) body) code
    expect s!"generated private fact depth {depth}"
      (block [wrap callAssert,proof (t "c"),ret]) false
    expect s!"generated outer fact depth {depth}"
      (block [callAssert,wrap (proof (t "c")),proof (t "c"),ret]) true
    expect s!"generated flow guard depth {depth}"
      (block [wrap (branch (cp "c") ret (.leaf .skip)),proof (t "c").not_,ret]) true
  IO.println "Source fact scope: 36 boundary controls and 120 generated cases passed"
  rootEquivalent "root return" ret true
  rootEquivalent "root abort" (.leaf .abort) true
  rootEquivalent "root assertion guarantee at return"
    (block [.assertion (cp "c"),ret]) true [t "c"]
  rootEquivalent "root call guarantee at return" (block [callAssert,ret]) true [t "c"]
  rootEquivalent "root call result capture at return"
    (block [declare,learn "x",.leaf (.ret (cp "x") [])]) true
    [eq (t "result") (t "n")] (.int 32)
  rootEquivalent "root common branch facts"
    (block [branch (cp "b") callAssert callAssert,ret]) true [t "c"]
  rootEquivalent "root one-arm fact is still insufficient"
    (block [branch (cp "b") callAssert (.leaf .skip),ret]) false [t "c"]
  rootEquivalent "root return uses its actual flow guard"
    (branch (cp "c") ret (.leaf .abort)) true [t "c"]
  rootEquivalent "root enclosing fact survives loop transfers"
    (block [callAssert,.loop "L" (branch (cp "b") (.leaf (.cont "L")) (.leaf (.brk "L"))),ret]) true [t "c"]
  rootEquivalent "root loop cannot invent an iteration's fact"
    (block [.loop "L" (branch (cp "b") (block [callAssert,.leaf (.cont "L")]) (.leaf (.brk "L"))),ret]) false [t "c"]
  rootEquivalent "root labelled break keeps its live facts"
    (block [.loop "Outer" (.loop "Inner" (block [callAssert,.leaf (.brk "Outer")])),ret]) true [t "c"]
  rootEquivalent "root stale result remains rejected"
    (block [declare,learn "x",.leaf (.drop (.loc "x")),
      .leaf (.assign (.loc "x") (.use (.nat 0))),.leaf (.ret (cp "x") [])]) false
    [eq (t "result") (t "n")] (.int 32)
  require "a nested source scope prevents root omission"
    (!(Code.scope 1 (.scope 2 ret)).rootScopeIsRedundant)
  require "an observation after the root prevents root omission"
    (!(block [.scope 1 callAssert,ret]).rootScopeIsRedundant)
  require "diagnostic provenance prevents root omission"
    (!(Code.scope 1 (.located 7 ret)).rootScopeIsRedundant)
  require "outer diagnostic provenance prevents root omission"
    (!(Code.located 7 (.scope 1 ret)).rootScopeIsRedundant)
  let deadProof := Code.scope 1 (block [ret,proof (.bool false)])
  require "unreachable source proofs prevent root omission" (!deadProof.rootScopeIsRedundant)
  let deadFn := fn deadProof
  require "removing the proof exclusion changes the acceptance verdict"
    (succeeds (Proverb.checkFn (program deadFn) deadFn) &&
      !succeeds (SourceFactScope.checkFn (program deadFn) deadFn deadProof))
  let hidden := Code.scope 1 (.leaf (.seq (.ret .unit []) (.let_ "hidden" (.bool false))))
  require "eligibility alone is never metadata validation" hidden.rootScopeIsRedundant
  expect "hidden control still fails validation before omission" hidden false
  require "root zero still requires metadata validation" (Code.scope 0 ret).rootScopeIsRedundant
  expect "reserved root identity still fails validation before omission" (.scope 0 ret) false
  for count in List.range 40 do
    let pad := fun body => (List.range count).foldl (fun out _ => Code.seq (.leaf .skip) out) body
    rootEquivalent s!"generated root call fact {count}" (pad (block [callAssert,ret])) true [t "c"]
    rootEquivalent s!"generated root missing fact {count}" (pad ret) false [t "c"]
    rootEquivalent s!"generated root common fact {count}"
      (pad (block [branch (cp "b") callAssert callAssert,ret])) true [t "c"]
    rootEquivalent s!"generated root guard {count}"
      (pad (branch (cp "c") ret (.leaf .abort))) true [t "c"]
  IO.println "Root-scope omission: 12 semantic controls, eligibility exclusions and 160 generated comparisons passed"

#eval run
end SourceFactScopeTests

import Lean.Elab.Command
import Reference.FinishLogic

namespace Reference.Shared.Contract.Tests
open Proverb.CoreSpec Sample

-- Opposite tags refute a path only for the same snapshot.
private def checkArms (a b : Term) (tag : String) (expected : Bool) : Bool :=
  let ctx := [("left",SortOf.arm a "true"),("right",SortOf.arm b tag)]
  let candidate := Term.clash (.var "left") (.var "right")
  (decide (infer ctx candidate = some .falseProp) == expected) &&
    ((search.fact ctx .falseProp).isSome == expected)

#guard checkArms (.var "c") (.var "c") "false" true
#guard checkArms (.var "c") (.var "d") "false" false
#guard checkArms (.var "c") (.var "c") "true" false
#guard checkArms .opaque .opaque "false" false

private def positive (x : String) : SortOf := .lt (.numeral 0) (.var x)

private def proves (facts : List (String × SortOf)) (goal : SortOf) : Bool :=
  match search.fact facts goal with
  | some proof => decide (infer facts proof = some goal)
  | none => false

-- Evidence must come from the same comparison snapshot as the arm.
private def checkGuard (op : CmpOp) (tag : String) (expected : SortOf) : Bool :=
  let lhs := Term.var "x"
  let rhs := Term.var "y"
  let ctx := [("x",SortOf.snap (.int 32 false)),("y",.snap (.int 32 false)),
              ("b",.definition .bool (.compared op lhs rhs)),("arm",.arm (.var "b") tag)]
  proves ctx expected

#guard checkGuard .eq "true" (.equal (.var "x") (.var "y"))
#guard checkGuard .ne "false" (.equal (.var "y") (.var "x"))
#guard checkGuard .eq "false" (.ne (.var "x") (.var "y"))
#guard checkGuard .ne "true" (.ne (.var "x") (.var "y"))
#guard !(checkGuard .ne "true" (.equal (.var "x") (.var "y")))
#guard checkGuard .le "false" (.lt (.var "y") (.var "x"))
#guard checkGuard .ge "true" (.neg (.lt (.var "x") (.var "y")))

#guard (infer [("b",.definition .bool (.compared .eq (.var "x") (.var "y"))),
               ("arm",.arm (.var "other") "true")]
              (.guardFact (.unfoldDef "b") (.var "arm"))).isNone

private def xPos := positive "x"
private def yPos := positive "y"
private def zPos := positive "z"

#guard proves [] (.imp (.conj xPos yPos) (.conj yPos xPos))
#guard proves [] (.imp xPos (.imp yPos xPos))
#guard !(proves [] (.imp xPos yPos))
#guard proves [("h",.disj (.conj xPos yPos) zPos),("n",.neg xPos)] zPos
#guard !(proves [("h",.disj xPos yPos),("p",.imp xPos zPos),("q",.imp yPos zPos)] zPos)
#guard !(proves [("p",xPos),("n",.neg xPos)] (.neg zPos))
#guard proves [("known",.equal (.var "x") (.value (.int 4 32 false false)))] xPos
#guard !(proves [("h",.lt (.numeral 5) (.var "x"))] (.lt (.numeral 3) (.var "x")))

-- Exercise the same contract through source selection, lowering and checkFn.
private def keepHeader : Header :=
  { params := [("x",.val,.int 32 false)], result := .int 32 false
    needs := [.positive "x"], needNames := [some "h"], resultName := "r"
    gives := [("eq",.same "r" "x"),("pos",.positive "r")] }

private def pipeline (needs : Slots (Option String)) (slot := "pos") (useProof := "known") :=
  let header : Header :=
    { params := [("n",.val,.int 32 false)], result := .int 32 false
      needs := [.positive "n"], needNames := [some "p"] }
  let call := Atom.passing "keep" [.val] [.localVar "n"]
    {needs, gives := .named [(slot,"known")]}
  checkedStatus ⟨{functions := [("keep",keepHeader)]},header,
    .bind "y" call (.statement (.prove (.positive "y") (some useProof)) (.ret (.localVar "y")))⟩

-- The caller may still use the old proposition after updating y, but
-- only a copy of the old value can use that proposition as evidence.
private def afterWrite (subject : String) :=
  let call := Atom.passing "keep" [.val] [.localVar "x"]
    {gives := .named [("pos","known")]}
  let finish := Tree.statement (.prove (.positive subject) (some "known")) (.ret (.localVar "old"))
  let body := Tree.bind "y" call
    (.bind "old" (.localVar "y") (.assign "y" (.num 0 32 false) finish)) true
  checkedStatus ⟨{functions := [("keep",keepHeader)]},{keepHeader with gives := []},body⟩

private def resolved (h : Header) (body : Tree) :=
  checkedStatus ⟨{functions := [("keep",keepHeader)]},h,body.fold resolve "body" h.bindings⟩

private def checkNames : Except String Unit := do
  let h := {keepHeader with gives := [("pos",.positive "r")]}
  let call := fun x => Atom.passing "keep" [.val] [.localVar x]
    {needs := .positional [some "h"], gives := .named [("pos","h")]}
  let use := fun x => Tree.statement (.prove (.positive x) (some "h"))
    (.ret (.localVar x) (.named [("pos",some "h")]))
  unless (resolved h (.bind "y" (call "x") (.bind "z" (call "y") (use "z")))).isNone do
    throw "an initializer must see the preceding binding"
  let shadow := fun k => Tree.bind "h" (.localVar "x") k
  unless (resolved h (shadow (.ret (.localVar "h")))).isNone do
    throw "value cannot shadow a proof"
  let some (.reject "fn.contract.discharge") :=
      resolved h (shadow (.bind "y" (call "x") (use "y")))
    | throw "hidden proof used in arguments"
  let some (.reject "logic.prove") := resolved h (shadow (use "x"))
    | throw "hidden proof used in prove"
  let some (.reject "fn.contract.return") :=
      resolved h (shadow (.ret (.localVar "x") (.positional [some "h"])))
    | throw "hidden proof used on return"
  let copy := Tree.bind "again" (.localVar "h")
    (.ret (.localVar "y") (.positional [some "again"]))
  unless (resolved h (.bind "y" (call "x") copy)).isNone do
    throw "copy of a call output lost its proof"
  let some (.reject "fn.contract.scope") := resolved h (.ret (.localVar "r"))
    | throw "the result name bound a runtime local"
  unless (resolved h (.bind "r" (.localVar "x") (.ret (.localVar "r")))).isNone do
    throw "result name prevented a local binding"

private def checkHoles : Except String Unit := do
  let h := {keepHeader with
    params := keepHeader.params ++ [("y",.val,.int 32 false)],
    needs := [.positive "x",.same "x" "y"], gives := []}
  let call := fun arg => Tree.ret (.passing "keep" [.val] [arg])
  unless (resolved h (call (.localVar "y"))).isNone do throw "bound transport"
  let inconsistent := {h with needs := [.positive "x",.equal "x" 0]}
  unless (resolved inconsistent (call (.num 0 32 false))).isNone do throw "contradictory assumptions"
  let some (.reject _) := resolved h (call (.num 0 32 false))
    | throw "consistent assumptions incorrectly prove zero positive"
  for assumptions in [inconsistent.needs, [.equal "x" 1, .equal "x" 2]] do
    let some (.reject "fn.contract.discharge") :=
      resolved {h with needs := assumptions} (call (.localVar "y"))
      | throw "inconsistent facts proved an unrelated goal"
  let invalid := Term.contradiction (.var "h")
  unless (infer [("h",.lt (.numeral 0) (.numeral 1))] invalid).isNone do
    throw "false evidence without a contradiction"

private def checkUnreachable : Except String Unit := do
  let h := {keepHeader with gives := [], needs := [Need.falseProp]}
  for arg in [none,some "h"] do
    unless (resolved h (.ret (.absurd arg))).isNone do throw "unreachable with False"
  let some (.reject "logic.unreachable") := resolved h (.ret (.absurd (some "x")))
    | throw "unreachable replaced an explicit value"
  let some (.reject "logic.unreachable") :=
    resolved {keepHeader with gives := []} (.ret (.absurd none))
    | throw "unreachable without False"
  for facts in [[Need.positive "x",.equal "x" 0],[.equal "x" 1,.equal "x" 2]] do
    unless (resolved {h with needs := facts} (.ret (.absurd none))).isNone do
      throw "contradiction failed to prove False"
  let logical := fun (ctx : List (String × SortOf)) (arg : Option String) =>
    status ((LogicalAbsurd.check ⟨ctx,.nat,arg⟩).run allRules Work.done).result
  unless (logical [("p",.falseProp)] none).isNone do throw "logical empty match"
  let some (.reject "logic.unreachable.logic") := logical [] none
    | throw "logical empty match without proof"

private def checkReview : Except String Unit := do
  let assign := Tree.assign "x" (.num 3 32 false) (.ret (.localVar "x"))
  let h : Header := {params := [("x",.val,.int 32 false)], result := .int 32 false}
  unless (resolved {h with mutableParams := ["x"]} assign).isNone do
    throw "mutable parameter lost its binding mode"
  let some (.reject "values.local") := resolved h assign
    | throw "unmarked parameter allowed a write"
  for ty in [Ty.bool, .int 8 false] do
    let eqs : Header := {params := [("a",.val,ty),("b",.val,ty),("c",.val,ty)], needs := [.same "a" "b",.same "c" "b"]}
    let goal := Tree.statement (.proveEq "a" none (.localVar "c")) .implicitReturn
    unless (resolved eqs goal).isNone do throw "scalar equality in prove!"
  let wide : Header := {params := [("x",.val,.int 8 false)], needs := [.above "x" 256]}
  let some (.gap _) := resolved wide .implicitReturn | throw "oversized threshold"

private def checkKept : Except String Unit := do
  let header : Header := {params := [("c",.val,.bool)], result := .int 32 false}
  let computed := Tree.statement (.prove (.positive "x") (some "compute")) (.ret (.localVar "x"))
  unless (resolved header (.bind "x" (.num 1 32 false) computed)).isNone do
    throw "explicit computation"
  let some (.reject "logic.prove") := resolved {keepHeader with gives := []} computed
    | throw "explicit computation used a hypothesis"
  let same := Tree.assign "x" (.num 1 32 false) .done
  let joined := Tree.bind "x" (.num 0 32 false)
    (.branch "c" same same (.ret (.localVar "x"))) true
  unless (resolved {header with resultName := "r", gives := [("pos",.positive "r")]} joined).isNone do
    throw "positive upper endpoint defined by both arms"
  let finish := Tree.statement (.prove (.positive "x") (some "h")) (.ret (.localVar "x"))
  let run := fun (body : Tree) => resolved header
    (.bind "x" (.num 5 32 false) (.bind "h" (.prove (.positive "x") none) body true) true)
  let refresh := fun (n : Int) (k : Tree) =>
    Tree.assign "x" (.num n 32 false) (.assign "h" (.proofInput none) k)
  let stale := fun (k : Tree) => Tree.assign "x" (.num 3 32 false) k
  let written := Tree.assign "h" (.prove (.positive "x") none) finish
  unless (run (stale written)).isNone do throw "written proof refresh"
  let wrong := Tree.assign "h" (.prove (.above "x" 2) none) finish
  let some (.reject "logic.kept") := run (stale wrong)
    | throw "different assigned proposition"
  let replace := fun value => Tree.bind "y" (.num 4 32 false)
    (.bind "g" (.prove (.positive "y") none)
      (.assign "y" value (.assign "g" (.localVar "h")
        (.statement (.prove (.positive "y") (some "g")) (.ret (.localVar "y"))))) true) true
  unless (resolved {keepHeader with gives := []} (replace (.localVar "x"))).isNone do
    throw "proof assignment did not use the named hypothesis"
  let some (.reject "logic.prove") := resolved {keepHeader with gives := []} (replace (.num 3 32 false))
    | throw "assignment replaced the written proof with a computed one"
  let eq := fun n => Tree.bind "x" (.num 1 64 false true)
    (.bind "h" (.prove (.equalU32 "x" n) none) (.ret (.num 0 32 false)))
  unless (resolved header (eq 1)).isNone do throw "equal unsigned models"
  let some (.reject _) := resolved header (eq (2^32)) | throw "overflowing u32 suffix"
  let branch := fun rhs => Tree.branch "c" (refresh 4 .done) rhs finish
  unless (run (branch (refresh 3 .done))).isNone do throw "distinct proof arguments at join"
  let some (.reject "logic.prove") := run (branch (stale .done))
    | throw "stale branch proof"
  let cycle := fun exit back => Tree.loop (.branch "c" exit .done back) finish
  unless (run (cycle (.transfer .leave) (refresh 4 .done))).isNone do throw "kept loop head"
  unless (run (cycle (refresh 3 (.transfer .leave)) (refresh 4 .done))).isNone do
    throw "kept loop exit"
  let some (.reject "logic.prove") := run (cycle (stale (.transfer .leave)) (refresh 4 .done))
    | throw "stale break proof"
  let back := Tree.branch "c" (stale (.transfer .again)) .done (refresh 4 .done)
  let some (.reject "logic.kept.loop") := run (cycle (.transfer .leave) back)
    | throw "stale continue proof"

private def checkTail : Except String Unit := do
  let h := {keepHeader with params := ("c",.val,.bool)::keepHeader.params, gives := []}
  let arm := fun order slots => Tree.assign "tmp"
    (.passing "keep" [.val] [.localVar "x"] {tail := some (order,slots)}) .done
  let run := fun (slots : Slots String) (right : Tree) =>
    let finish := Tree.bind "y" (.localVar "tmp")
      (.statement (.prove (.positive "y") (some "h")) (.ret (.localVar "y")))
    resolved h (.pending "tmp" (some (.int 32 false)) false
      (.branch "c" (arm 2 slots) right finish))
  let slots := Slots.named [("pos","h")]
  unless (run slots (arm 1 slots)).isNone do throw "tail binder shadowing or jump evidence"
  unless (run slots (.ret (.localVar "x"))).isNone do throw "terminal arm supplied no value"
  let some (.reject "fn.contract.tail.branches") := run slots (.assign "tmp" (.localVar "x") .done)
    | throw "one edge supplied both proofs"
  let bad := Slots.named [("missing","h")]
  let some (.reject "fn.contract.explicit.named") := run bad (arm 1 bad)
    | throw "bad tail label"

def check : Except String Unit := do
  checkTail
  checkKept
  checkReview
  checkUnreachable
  checkNames
  checkHoles
  unless (afterWrite "old").isNone do throw "old fact lost after write"
  let some (.reject "logic.prove") := afterWrite "y"
    | throw "fact for old capture applied after write"
  unless (checkedStatus ⟨{},keepHeader,.ret (.localVar "x")⟩).isNone do
    throw "failed to prove named return"
  let explicitReturn := fun (proofs : Slots (Option String)) =>
    checkedStatus ⟨{},keepHeader,.ret (.localVar "x") proofs⟩
  unless (explicitReturn (.named [("pos",some "h")])).isNone &&
      (explicitReturn (.positional [none,some "h"])).isNone do
    throw "failed to check supplied return evidence"
  let some (.reject "fn.contract.return") := explicitReturn (.positional [some "h",none])
    | throw "return evidence for the wrong slot silently replaced"
  let some (.reject "fn.contract.explicit") := explicitReturn (.positional [none])
    | throw "short positional return accepted"
  for args in [Slots.omitted,.positional [none],.positional [some "p"],
      .named [("h",some "p")],.named [("h",none)]] do
    unless (pipeline args).isNone do throw "call or postcondition failed Core checking"
  let some (.reject "fn.contract.discharge") := pipeline (.positional [some "n"])
    | throw "nonproof value used as evidence"
  let some (.reject "logic.prove") := pipeline .omitted "eq"
    | throw "wrong postcondition substituted"
  let some (.reject "logic.prove") := pipeline .omitted "pos" "absent"
    | throw "missing proof silently inferred"
  for slots in [Slots.named [("wrong",some "p")],.named [("h",none),("h",none)]] do
    let some (.reject "fn.contract.explicit.named") := pipeline slots
      | throw "bad labels accepted"
  let some (.reject "fn.contract.explicit") := pipeline (.positional [])
    | throw "short inputs accepted"
  let some (.reject "fn.contract.discharge") := pipeline (.positional [some "bad"])
    | throw "unknown proof accepted"
  let run := fun (s : Search Term SortOf) (arg : Atom) (proofs : Arguments) =>
    let call := Atom.passing "keep" [.val] [arg] proofs
    let input : Input := ⟨{functions := [("keep",keepHeader)]},{keepHeader with gives := []},
      .bind "y" call (.ret (.localVar "y"))⟩
    checkedCore input (program (logicFor input.world) s input)
  let x := Atom.localVar "x"
  let four := Atom.num 4 32 false
  let some (.reject "fn.contract.scope") := run search x {gives := .positional ["a","a"]}
    | throw "duplicate names accepted"
  let some (.modelError _) := run search x {gives := .named [("eq","x")]}
    | throw "unresolved binder collision"
  unless (run search x {gives := .named [("pos","a"),("eq","b")]}).isNone do
    throw "reordered named results"
  let some (.reject "fn.contract.discharge") := run search four {needs := .positional [some "h"]}
    | throw "written evidence silently replaced by compute"
  unless (run search four {}).isNone do throw "constant substitution"
  let unavailable := {search with fact := fun _ _ => none, compute := fun _ => none}
  let some (.gap _) := run unavailable four {} | throw "missing arithmetic procedure"
  let bogus := {unavailable with linear := fun _ _ => some (.var "h")}
  let some (.modelError "invalid proof candidate") := run bogus four {}
    | throw "trusted the procedure"
  let supplied := {unavailable with linear := fun _ _ => some (.boundProof 0 4)}
  unless (run supplied four {}).isNone do throw "valid arithmetic term rejected"

run_cmd do
  if let .error e := check then throwError e

end Reference.Shared.Contract.Tests

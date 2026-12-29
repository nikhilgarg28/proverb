import Reference.FinishCore
import Reference.FinishFixtures
namespace Reference.Shared.Sample

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

abbrev task (p : Input) := program logic search p

def File : List Input → Prop
  | [] => True
  | p::ps => (task p).Ready ∧ File ps

def verdict (ps : List Input) : Status :=
  ps.findSome? fun p => status (task p).result

def Verdict (ps : List Input) (r : Status) := File ps ∧ verdict ps = r

-- Use kernel reduction for long chains of continuations. Generate only
-- introductions and reflexivity here. The kernel checks those terms,
-- and coreSteps still has to construct the entire chapter 13 derivation.
open Lean Meta Elab Tactic in
elab "nextEvidence" : tactic => withMainContext do
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  if type.isAppOf ``Proverb.CoreSpec.FnChecks then failure
  let .ok t := Kernel.whnf (← getEnv) (← getLCtx) type | throwError "cannot reduce rule evidence"
  if let some (_,lhs,rhs) := t.eq? then
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs
      | throwError "hole evidence does not check"
    g.assign (← mkEqRefl lhs)
    replaceMainGoal []
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
  else
    unless t.isAppOfArity ``And 2 do throwError "unexpected obligation {t.getAppFn}"
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let x ← mkFreshExprSyntheticOpaqueMVar a
    let y ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b x y)
    replaceMainGoal [x.mvarId!,y.mvarId!]

macro "deriveFile" : tactic => `(tactic| (
  apply And.intro
  · repeat' first | nextEvidence | coreSteps
  · decide +kernel))

structure Case where
  name : String
  inputs : List Input
  status : Status
  checked : Verdict inputs status

macro "witness " name:ident " from " ps:term " expect " v:term : command => do
  let input := Lean.mkIdent (name.getId ++ `inputs)
  let label := Lean.Syntax.mkStrLit name.getId.toString
  `(section
    def $input := $ps
    def $name : Case := ⟨$label, $input, $v, by deriveFile⟩
    end)


theorem File.ready {p : Input} {ps : List Input} (h : File ps) (m : p ∈ ps) :
    (task p).Ready := by
  induction ps with
  | nil => cases m
  | cons a as ih =>
    rw [File] at h
    rcases List.mem_cons.mp m with rfl | t
    · exact h.1
    · exact ih h.2 t

theorem Case.derivation (c : Case) (m : p ∈ c.inputs) :
    Pipeline logic search allRules p (task p).result :=
  Work.derive (File.ready c.checked.1 m) allRules

theorem Case.traceKnockout (c : Case) (m : p ∈ c.inputs) (hit : tag ∈ (task p).used) :
    ∃ n, n.rule = tag ∧ Work.Walk (withoutRule tag) (task p) (.unspecified n (.disabled tag)) ∧
      ∀ r, Work.Walk (withoutRule tag) (task p) r → r = .unspecified n (.disabled tag) := by
  obtain ⟨n,eq,w⟩ := Work.remove_one (File.ready c.checked.1 m) hit
  exact ⟨n,eq,w,fun _ q => Work.unique q w⟩

-- The three files on #1004 and the seven edits in the review.
witness original from fixture% "finish/ok.prvb"
    expect none
witness missingApart from fixture% "finish/missing.prvb"
    expect (some (.reject "elab.hole"))
witness afterMove from fixture% "finish/read.prvb"
    expect (some (.reject "values.open.join"))
witness symmetric from fixture% "finish/ok.prvb" replacing "i !== j" with "j !== i"
    expect none
witness reversed from fixture% "finish/ok.prvb" replacing "&mut xs[i], &mut xs[j]" with "&mut xs[j], &mut xs[i]"
    expect none
witness missingBound from fixture% "finish/ok.prvb" replacing "@(i < N), " with ""
    expect (some (.reject "elab.hole"))
witness ordered from fixture% "finish/ok.prvb" replacing "i !== j" with "i < j"
    expect (some (.gap "linear"))
witness otherwise from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with "if c {} else { consume(r); }"
    expect none
witness unconditional from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with ""
    expect none
witness beforeMove from fixture% "finish/ok.prvb" replacing "if c { consume(r); }" with "let n = r.n; if c { consume(r); }"
    expect none

-- Existing litmus files. An expected gap is distinct from a rejection.
witness tooWide from fixture% "../../litmus/core-semantics/integer-out-of-range.reject.prvb"
    expect (some (.reject "types.literal.range"))
witness boundaries from fixture% "../../litmus/core-semantics/typed-integer-boundaries.accept.prvb"
    expect none
witness plainRead from fixture% "../../litmus/core-semantics/plain-join-read.reject.prvb"
    expect (some (.reject "values.open.join"))
witness plainUnused from fixture% "../../litmus/core-semantics/plain-join-unused.accept.prvb"
    expect none
witness missingField from fixture% "../../litmus/core-semantics/incomplete-whole.reject.prvb"
    expect (some (.reject "types.struct.literal"))
witness aggregate from fixture% "../../litmus/core-semantics/complete-whole.accept.prvb"
    expect (some (.gap "aggregate packing"))
witness pointerWidth from fixture% "../../litmus/type-numeric/target-type-identity.reject.prvb"
    expect (some (.reject "types.primitive"))
witness nonTail from fixture% "../../litmus/type-numeric/statement-result.reject.prvb"
    expect (some (.reject "ops.statement.result"))
witness discardIf from fixture% "../../litmus/type-numeric/statement-result.accept.prvb"
    expect (some (.gap "discarded conditional result"))
witness ignored from fixture% "../../litmus/ops-statement/ignored-variable.reject.prvb"
    expect (some (.reject "ops.statement.value"))
witness laterBinding from fixture% "../../litmus/name-binding/let-later.reject.prvb"
    expect (some (.gap "binding resolution"))
witness minusZero from fixture% "../../litmus/type-numeric/unsigned-negation.reject.prvb"
    expect (some (.reject "ops.int.neg"))
witness shadow from fixture% "../../litmus/name-binding/nearest-value.accept.prvb"
    expect none
witness inferred from fixture% "../../litmus/types-primitive/number-fixed-by-use.accept.prvb"
    expect none
witness beforeAssign from fixture% "../../litmus/values-local/read-before-assigned.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness twice from fixture% "../../litmus/values-local/assigned-twice.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness assigned from fixture% "../../litmus/values-local/assigned-later.accept.prvb"
    expect (some (.gap "deferred initialization"))
witness arrayMove from fixture% "../../litmus/values-element/move-out-of-element.reject.prvb"
    expect (some (.reject "values.element.move"))
witness dropField from fixture% "../../litmus/values-open/drop-type-field-moved.reject.prvb"
    expect (some (.reject "values.open.owned"))
witness identity from fixture% "../../litmus/logic-facts/helper-identity-statement-proofs.accept.prvb"
    expect none

def baseline := [original, missingApart, afterMove, symmetric, reversed, missingBound,
  ordered, otherwise, unconditional, beforeMove, tooWide, boundaries,
  plainRead, plainUnused, missingField, aggregate, pointerWidth, nonTail,
  discardIf, ignored, laterBinding, minusZero, shadow, inferred,
  beforeAssign, twice, assigned, arrayMove, dropField, identity]


-- The 18 files supplied verbatim in the second review of #1004.
witness review_twice from fixture% "finish/review/twice.prvb" expect none
witness review_nested from fixture% "finish/review/nested.prvb" expect none
witness review_swap_in_arm from fixture% "finish/review/swap_in_arm.prvb" expect none
witness review_armlet from fixture% "finish/review/armlet.prvb" expect none
witness review_alias from fixture% "finish/review/alias.prvb" expect none
witness review_same from fixture% "finish/review/same.prvb" expect (some (.reject "values.exclusive.elements"))
witness review_two_ifs from fixture% "finish/review/two_ifs.prvb" expect none
witness review_both from fixture% "finish/review/both.prvb" expect none
witness review_moved_local from fixture% "finish/review/moved_local.prvb" expect none
witness review_double_move from fixture% "finish/review/double_move.prvb" expect (some (.reject "values.modes.bare"))
witness review_let_after from fixture% "finish/review/let_after.prvb" expect (some (.reject "values.open.join"))
witness review_shadow from fixture% "finish/review/shadow.prvb" expect none
witness review_fieldret from fixture% "finish/review/fieldret.prvb" expect none
witness review_fieldlet from fixture% "finish/review/fieldlet.prvb" expect none
witness review_discard_call from fixture% "finish/review/discard_call.prvb" expect (some (.reject "ops.statement.value"))
witness review_tailif from fixture% "finish/review/tailif.prvb" expect none
witness review_twodrops from fixture% "finish/review/twodrops.prvb" expect none
witness review_fielddrop from fixture% "finish/review/fielddrop.prvb" expect none

-- Combinations at branch and loop boundaries.
witness joins_nested_swap from fixture% "finish/joins/nested_swap.prvb" expect none
witness joins_both_lets from fixture% "finish/joins/both_lets.prvb" expect none
witness joins_different from fixture% "finish/joins/different.prvb" expect none
witness joins_alias_same from fixture% "finish/joins/alias_same.prvb" expect (some (.reject "values.exclusive.elements"))
witness joins_loop_write from fixture% "finish/joins/loop_write.prvb" expect none
witness joins_loop_read from fixture% "finish/joins/loop_read.prvb" expect (some (.reject "values.open.join"))
witness joins_loop_bad_back from fixture% "finish/joins/loop_bad_back.prvb" expect (some (.reject "core.check.loop"))
witness joins_loop_break from fixture% "finish/joins/loop_break.prvb" expect none

def review := [review_twice, review_nested, review_swap_in_arm, review_armlet, review_alias, review_same,
  review_two_ifs, review_both, review_moved_local, review_double_move, review_let_after,
  review_shadow, review_fieldret, review_fieldlet, review_discard_call, review_tailif,
  review_twodrops, review_fielddrop]
def joins := [joins_nested_swap, joins_both_lets, joins_different, joins_alias_same,
  joins_loop_write, joins_loop_read, joins_loop_bad_back, joins_loop_break]
-- The rejected loop is review item 2, with a live control for the other arm.
witness unreachableLoop from fixture% "finish/rules/unreachable-loop.prvb"
    expect (some (.reject "ops.reachable"))
witness afterReturn from fixture% "finish/rules/after-return.prvb"
    expect (some (.reject "ops.reachable"))
witness conditionalReturn from fixture% "finish/rules/conditional-return.prvb"
    expect none
witness noBreak from fixture% "finish/rules/no-break.prvb"
    expect (some (.reject "ops.reachable"))

def corpus := baseline ++ review ++ joins ++ [unreachableLoop, afterReturn, conditionalReturn, noBreak]

def programsUsing (id : String) : List String :=
  (corpus.filter fun c => c.inputs.any fun p => (task p).used.contains id).map Case.name

def decided := corpus.filter fun c => match c.status with
  | some (.gap _) => false
  | _ => true

def traces (cases : List Case) := (cases.flatMap Case.inputs).map fun p => (task p).used
def ids (cases : List Case) := (traces cases).flatten.eraseDups

-- Every rule seen in the suite has a decided body to which Case.traceKnockout
-- applies. No separate syntax inventory is consulted by the pipeline.
#guard corpus.length == 60
#guard decided.length == 53
#guard (corpus.filter (fun c => c.status.isNone)).length == 31
#guard (ids corpus).all (fun id => id ∈ ids decided)
#guard (corpus.flatMap Case.inputs).length == 122

-- Disable each rule on every decided body. Check the first point of
-- failure, and retain the verdict when the body did not use that rule.
def exercise (p : Input) (tags : List String) : Bool :=
  let w := task p
  tags.all fun id =>
    let enabled := withoutRule id
    let r := (programWith logic search enabled p).replay enabled
    if id ∈ w.used then
      match r with
      | .unspecified n (.disabled why) => n.rule == id && why == id
      | .unspecified _ (.silent part) =>
        match id with
        | "values.open.join" => part == "join allowed" || part == "use allowed"
        | "core.check.join" => part == "join allowed"
        | "values.modes.bare" => part == "value mode"
        | "values.exclusive.elements" => part == "separation obligation"
        | "ops.reachable" => part == "statement reachable"
        | _ => false
      | _ => false
    else decide (status r = status w.result)

#guard (decided.flatMap Case.inputs).all (exercise · (ids corpus))
-- Plant an incompatible answer beside the actual Core join rule.
def contradictoryJoin : Rule CoreJoinInput Bool where
  id := "test.refuse-join"
  applies _ := true
  says _ := {checks := [false], answers := [("join allowed", false)]}

def joinWith (rules : List (Rule CoreJoinInput Bool)) :
    Work Bool :=
  (RuleSite.one .core "test.join" "join allowed" ⟨[],[]⟩ rules).run allRules Work.done

#guard status (joinWith [coreCheckJoin,contradictoryJoin]).result ==
  some (.conflict "join allowed" "core.check.join" "test.refuse-join")
#guard status (joinWith [contradictoryJoin,coreCheckJoin]).result ==
  some (.conflict "join allowed" "test.refuse-join" "core.check.join")
#guard status (joinWith []).result == some (.silent "join allowed")

def joinParts (parts : List (String × Claims Bool)) :=
  RuleSite.resolve ["join allowed","incoming shapes agree"] parts

def separateAnswers : List (String × Claims Bool) :=
  [("a",{answers := [("join allowed",true)]}),
   ("b",{answers := [("incoming shapes agree",false)]})]

#guard match joinParts separateAnswers, joinParts separateAnswers.reverse with
  | .ok a, .ok b => a == [("join allowed",true),("incoming shapes agree",false)] && a == b
  | _, _ => false

#print axioms corpus
#print axioms Case.traceKnockout
#print axioms exactly_one
#print axioms RuleSite.mergeAnswers_order
end Reference.Shared.Sample

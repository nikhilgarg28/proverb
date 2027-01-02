import Reference.ContractCallTests
import Reference.LogicFunctionsTests
import Reference.FinishDiscardTests
import Reference.FinishBorrowTests
import Reference.FinishAggregateRules
import Reference.FinishBaseline
import Reference.FinishThirdReview
import Reference.FinishFourthReview
import Reference.FinishFifthReview
import Reference.FinishValidityTests
import Reference.FinishOwnedTests
import Reference.StraightWitness
import Reference.StraightSearch
import Reference.BranchSearch
import Reference.NestedTests
import Reference.LoopSearch

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def laterReview := [
  third_apart_contradiction, third_both_break_then_code, third_break_outside, third_break_split_unused,
  third_code_after_dead_bad, third_field_in_arm, third_field_then_read, third_if_then_loop,
  third_if_then_loop_use, third_inner_moves, third_inner_moves_bad, third_let_call,
  third_local_in_loop, third_local_owned_in_loop, third_loop_break_only, third_loop_forever,
  third_loop_in_arm, third_loop_in_arm_moves, third_loop_move_no_break, third_loop_move_then_break,
  third_move_after_loop, third_nested_loops, third_plain_loop_exit_read, third_plain_loop_exit_split,
  third_plain_split, third_plain_split_then_loop, third_same_contradiction, third_shadow_in_loop,
  third_swap_alias_out, third_swap_both_edges, third_swap_in_loop, third_swap_nested_loop,
  third_swap_no_apart_loop, third_swap_then_break, third_two_field_move, third_two_field_rest,
  fourth_ret_in_arm, fourth_ret_after_move, fourth_ret_after_move_bad, fourth_ret_both,
  fourth_ret_both_then, fourth_ret_in_loop, fourth_ret_only_loop, fourth_ret_loop_move,
  fourth_ret_loop_then_code, fourth_ret_after_loop_move_bad, fourth_cont_then_code, fourth_inner_break_reach,
  fourth_inner_break_only, fourth_break_nested_arm, fourth_dead_in_arm, fourth_ret_value,
  fourth_ret_value_bad, fourth_ret_value_type, fourth_ret_missing_tail, fourth_ret_all_paths,
  fourth_ret_swap, fourth_ret_loop_swap, fourth_ret_local_drop, fourth_move_borrowed,
  fourth_ret_loop_value, fourth_loop_break_no_value, fourth_same_index_absurd, fourth_same_index,
  fourth_copy_then_use, fourth_move_twice]

def corpus := baseline ++ review ++ joins ++ ownedCases ++ [unreachableLoop, afterReturn, conditionalReturn, noBreak]
  ++ laterReview ++ fifthReview ++ borrowCases

def programsUsing (id : String) : List String :=
  (corpus.filter fun c => c.inputs.any fun p => (task p).used.contains id).map Case.name

def decided := corpus.filter fun c => match c.status with
  | some (.gap _) => false
  | _ => true

def traces (cases : List Case) := (cases.flatMap Case.inputs).map fun p => (task p).used
def ids (cases : List Case) := (traces cases).flatten.eraseDups

def declaredChecks : List (String × String) :=
  let parts := fun {I A : Type} (rs : List (Rule I A)) =>
    rs.flatMap fun r => r.checkParts.map (r.id, ·)
  parts typingRules ++ parts (sourceRules logic) ++ parts (lowerRules logic)

#guard (corpus.flatMap Case.inputs).all fun p =>
  (task p).checked.all fun c => declaredChecks.contains (c.rule,c.part)

-- Every rule seen in the suite has a decided body to which Case.traceKnockout
-- applies. No separate syntax inventory is consulted by the pipeline.
#guard corpus.length == 206 + borrowCases.length
#guard (ids corpus).all (fun id => id ∈ ids decided)

def documentedRules : List String :=
  ((include_str "rule-status.tsv").splitOn "
").filterMap fun line =>
    match line.splitOn "	" with
    | id :: "partly" :: _ | id :: "covered" :: _ => some id
    | _ => none

def registeredRules : List String :=
  typingRules.map Rule.id ++ (sourceRules logic).map Rule.id ++
  (lowerRules logic).map Rule.id

#guard registeredRules.all documentedRules.contains
#guard (ids corpus).all fun id => documentedRules.contains id
#guard corpus.all fun c => verdict c.inputs == c.status

-- Disable each rule on every decided body. Check the first point of
-- failure, and retain the verdict when the body did not use that rule.
def exercise (p : Input) (tags : List String) : Bool :=
  let w := task p
  tags.all fun id =>
    let enabled := withoutRule id
    let r := (programWith (logicFor p.world) search enabled p).replay enabled
    if id ∈ w.used then
      match r with
      | .unspecified n (.disabled why) => n.rule == id && why == id
      | .unspecified _ (.silent part) =>
        match id with
        | "values.open.join" => part == "join agreement" || part == "place availability"
        | "values.modes.bare" => part == "value mode"
        | "values.moved" => part == "place availability"
        | "mod.names.collision" => part == "distinct declarations"
        | "types.decl.finite" => part == "finite inline records"
        | "elab.drop-order" => part == "locals to end"
        | "logic.facts.flow" => part == "arm facts"
        | "logic.version" => part == "call content"
        | "fn.contract.final" => part == "call facts"
        | "values.exclusive.elements" => part == "separation obligation"
        | "ops.reachable" => part == "statement reachable"
        | "types.primitive" => ["expression type","type agreement","contract operand types","literal type","integer type choice"].contains part
        | "types.literal.range" => part == "literal fits"
        | "ops.int.neg" => part == "signed negation"
        | "values.place" => part == "expression type"
        | "values.modes.call-site" => part == "call result type"
        | "types.struct.literal" => part == "literal fields"
        | "values.element.move" => part == "element can be copied"
        | "types.array" => part == "array element type"
        | "ops.statement.value" | "ops.statement.result" => part == "statement result"
        | "types.class.copy" => part == "Copy declaration"
        | "types.enum" => part == "payload count"
        | "ops.pat.linear" => part == "discardable parts"
        | "ops.pat.forms" => part == "pattern count"
        | "ops.pat.let-place" => part == "ignored parts"
        | "values.open.owned" => ["owned field access","owned payload access"].contains part
        | "values.match.move" => ["arm payload","ignored parts"].contains part
        | "ops.match.unreachable" => part == "distinct variant arms"
        | "ops.match.exhaustive" => part == "all variants covered"
        | "types.struct" | "values.open.move" => part == "field mode"
        | "values.local" => ["initialized local","assignment permitted","place availability"].contains part
        | "values.open.use" => part == "initialized field"
        | "values.open.assign" => part == "moved field destination"
        | "core.check.hold.exit" => part == "holds at exit"
        | "values.open.borrowed" => part == "borrowed parameters restored"
        | "values.open.close" => part == "whole place"
        | "ops.loop" => part == "loop target" || part == "loop writes"
        | "elab.join" => part == "listed roots"
        | "elab.decides" => part == "Core literal"
        | "logic.hole.fact" | "logic.hole" => part == "hole term"
        | "elab.hole" => part == "no counterexample"
        | "elab.element" => part == "index model"
        | "types.class.discard" => part == "linear values consumed"
        | "values.drop" => part == "drop place" || part == "drop action"
        | _ => false
      | _ => false
    else decide (status r = status w.result)

#guard (decided.flatMap Case.inputs).all (exercise · (ids corpus))
-- The interface review gates use the ordinary pipeline, with only the
-- source registry varied, and a check-only site with two contributors.
def lessThanTen : Rule Nat Unit :=
  ⟨"A", fun _ => true, fun n => {checks := [("allowed",decide (n < 10))]}, ["allowed"]⟩

def even : Rule Nat Unit :=
  ⟨"B", fun _ => true, fun n => {checks := [("allowed",n % 2 == 0)]}, ["allowed"]⟩

def checkBoth (n : Nat) (rules : List (Rule Nat Unit)) : Status :=
  status (((RuleSite.check .typing "test" ["allowed"] n rules).run allRules Work.done).result)

#guard checkBoth 5 [lessThanTen,even] == some (.reject "B")
#guard checkBoth 11 [even,lessThanTen] == some (.rejectMany ["A","B"])
#guard checkBoth 11 [lessThanTen,even] == some (.rejectMany ["A","B"])
#guard checkBoth 2 [] == some (.silent "allowed")
#guard checkBoth 5 [even,{id := "permit", applies := fun _ => true, says := fun _ => {permits := ["allowed"]}}] ==
  some (.conflict "allowed" "permit" "B")

def alwaysMove : Rule (SourceInput Term SortOf) (SourceAnswer Term SortOf) :=
  {id := "planted.always-move"
   applies := fun i => match i.node with | .place _ true => true | _ => false
   says := fun _ => {answers := [("value mode",.move)]}}

def plantOnIdentity : List Status :=
  (fixture% "finish/rules/copy-for-gate.prvb").map fun p =>
    status (((assemble logic search p (sourceRules logic ++ [alwaysMove])).run allRules Work.done).result)

#guard plantOnIdentity == [some (.conflict "value mode" "planted.always-move" "values.modes.bare")]
#guard (fixture% "finish/rules/copy-for-gate.prvb").map (fun p =>
    status ((programWith logic search (withoutRule "ops.reachable") p).result)) ==
  [some (.silent "statement reachable")]

def independentAnswers : List (String × Claims Bool) :=
  [("arm",{answers := [("can enter",true)]}), ("exit",{answers := [("exits",false)]})]

#guard match RuleSite.resolve ["can enter","exits"] independentAnswers,
             RuleSite.resolve ["can enter","exits"] independentAnswers.reverse with
  | .ok a, .ok b => a == [("can enter",true),("exits",false)] && a == b
  | _, _ => false

#print axioms corpus
#print axioms Case.traceKnockout
#print axioms exactly_one
#print axioms RuleSite.mergeAnswers_order
end Reference.Shared.Sample

import Reference.FinishThirdReview
import Reference.FinishFourthReview

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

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

def corpus := baseline ++ review ++ joins ++ [unreachableLoop, afterReturn, conditionalReturn, noBreak]
  ++ laterReview

def programsUsing (id : String) : List String :=
  (corpus.filter fun c => c.inputs.any fun p => (task p).used.contains id).map Case.name

def decided := corpus.filter fun c => match c.status with
  | some (.gap _) => false
  | _ => true

def traces (cases : List Case) := (cases.flatMap Case.inputs).map fun p => (task p).used
def ids (cases : List Case) := (traces cases).flatten.eraseDups

-- Every rule seen in the suite has a decided body to which Case.traceKnockout
-- applies. No separate syntax inventory is consulted by the pipeline.
#guard corpus.length == 126
#guard decided.length == 113
#guard (corpus.filter (fun c => c.status.isNone)).length == 67
#guard (ids corpus).all (fun id => id ∈ ids decided)

def documentedRules : List String :=
  ((include_str "rule-status.tsv").splitOn "
").filterMap fun line =>
    match line.splitOn "	" with
    | id :: "partly" :: _ | id :: "covered" :: _ => some id
    | _ => none

def registeredRules : List String :=
  typingRules.map Rule.id ++ (sourceRules (T := Term) (L := SortOf)).map Rule.id ++
  (lowerRules logic).map Rule.id

#guard (registeredRules ++ ids corpus).all documentedRules.contains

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
        | "values.open.join" => part == "join agreement" || part == "place availability"
        | "values.modes.bare" => part == "value mode" || part == "place availability"
        | "values.exclusive.elements" => part == "separation obligation"
        | "ops.reachable" => part == "statement reachable"
        | "types.primitive" => ["expression type","type agreement","contract operand types"].contains part
        | "types.literal.range" => part == "literal fits"
        | "ops.int.neg" => part == "signed negation"
        | "values.place" => part == "expression type"
        | "values.modes.call-site" => part == "call result type"
        | "types.struct.literal" => part == "literal fields"
        | "values.element.move" => part == "element can be copied"
        | "types.array" => part == "array element type"
        | "ops.statement.value" | "ops.statement.result" => part == "statement result"
        | "types.class.copy" => part == "Copy declaration"
        | "values.open.owned" => part == "owned field access"
        | "types.struct" | "values.open.move" => part == "field mode"
        | "values.local" => part == "initialized local"
        | "ops.loop" => part == "loop target" || part == "loop writes"
        | "elab.join" => part == "listed roots"
        | "elab.decides" => part == "Core literal"
        | "logic.hole.fact" | "logic.hole" => part == "hole term"
        | "elab.hole" => part == "no counterexample"
        | "elab.element" => part == "index model"
        | "values.drop" => part == "drop place"
        | _ => false
      | _ => false
    else decide (status r = status w.result)

#guard (decided.flatMap Case.inputs).all (exercise · (ids corpus))
-- The interface review gates use the ordinary pipeline, with only the
-- source registry varied, and a check-only site with two contributors.
def lessThanTen : Rule Nat Unit :=
  ⟨"A", fun _ => true, fun n => {checks := [("allowed",decide (n < 10))]}⟩

def even : Rule Nat Unit :=
  ⟨"B", fun _ => true, fun n => {checks := [("allowed",n % 2 == 0)]}⟩

def checkBoth (n : Nat) (rules : List (Rule Nat Unit)) : Status :=
  status (((RuleSite.check .typing "test" ["allowed"] n rules).run allRules Work.done).result)

#guard checkBoth 5 [lessThanTen,even] == some (.reject "B")
#guard checkBoth 11 [even,lessThanTen] == some (.rejectMany ["A","B"])
#guard checkBoth 11 [lessThanTen,even] == some (.rejectMany ["A","B"])
#guard checkBoth 2 [] == some (.silent "allowed")
#guard checkBoth 5 [even,{id := "permit", applies := fun _ => true, says := fun _ => {permits := ["allowed"]}}] ==
  some (.conflict "allowed" "permit" "B")

def alwaysMove : Rule (SourceInput Term SortOf) SourceAnswer :=
  {id := "planted.always-move"
   applies := fun i => match i.node with | .place _ true => true | _ => false
   says := fun _ => {answers := [("value mode",.move)]}}

def plantOnIdentity : List Status :=
  (fixture% "finish/rules/copy-for-gate.prvb").map fun p =>
    status (((assemble logic search p (sourceRules ++ [alwaysMove])).run allRules Work.done).result)

#guard plantOnIdentity == [some (.conflict "value mode" "planted.always-move" "values.modes.bare")]
#guard (fixture% "finish/rules/copy-for-gate.prvb").map (fun p =>
    status ((programWith logic search (withoutRule "ops.reachable") p).result)) ==
  [some (.silent "statement reachable")]

#print axioms corpus
#print axioms Case.traceKnockout
#print axioms exactly_one
#print axioms RuleSite.mergeAnswers_order
end Reference.Shared.Sample

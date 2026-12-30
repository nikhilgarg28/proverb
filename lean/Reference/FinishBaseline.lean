import Reference.FinishTestSupport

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
witness otherwise from fixture% "finish/ok.prvb"
    replacing "if c {\n        consume(r);\n    }" with "if c {} else { consume(r); }"
    expect none
witness unconditional from fixture% "finish/ok.prvb"
    replacing "if c {\n        consume(r);\n    }" with ""
    expect none
witness beforeMove from fixture% "finish/ok.prvb"
    replacing "if c {\n        consume(r);\n    }" with "let n = r.n; if c { consume(r); }"
    expect none

-- Fixed copies of litmus programs. Shared verdicts also run the live litmus corpus.
witness tooWide from fixture% "finish/baseline/core-semantics/integer-out-of-range.reject.prvb"
    expect (some (.reject "types.literal.range"))
witness boundaries from fixture% "finish/baseline/core-semantics/typed-integer-boundaries.accept.prvb"
    expect none
witness plainRead from fixture% "finish/baseline/core-semantics/plain-join-read.reject.prvb"
    expect (some (.reject "values.open.join"))
witness plainUnused from fixture% "finish/baseline/core-semantics/plain-join-unused.accept.prvb"
    expect none
witness missingField from fixture% "finish/baseline/core-semantics/incomplete-whole.reject.prvb"
    expect (some (.reject "types.struct.literal"))
witness aggregate from fixture% "finish/baseline/core-semantics/complete-whole.accept.prvb"
    expect (some (.gap "aggregate packing"))
witness pointerWidth from fixture% "finish/baseline/type-numeric/target-type-identity.reject.prvb"
    expect (some (.reject "types.primitive"))
witness nonTail from fixture% "finish/baseline/type-numeric/statement-result.reject.prvb"
    expect (some (.reject "ops.statement.result"))
witness discardIf from fixture% "finish/baseline/type-numeric/statement-result.accept.prvb"
    expect (some (.gap "discarded conditional result"))
witness ignored from fixture% "finish/baseline/ops-statement/ignored-variable.reject.prvb"
    expect (some (.reject "ops.statement.value"))
witness laterBinding from fixture% "finish/baseline/name-binding/let-later.reject.prvb"
    expect (some (.gap "mod.names.lookup"))
witness minusZero from fixture% "finish/baseline/type-numeric/unsigned-negation.reject.prvb"
    expect (some (.reject "ops.int.neg"))
witness shadow from fixture% "finish/baseline/name-binding/nearest-value.accept.prvb"
    expect none
witness inferred from fixture% "finish/baseline/types-primitive/number-fixed-by-use.accept.prvb"
    expect none
witness beforeAssign from fixture% "finish/baseline/values-local/read-before-assigned.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness twice from fixture% "finish/baseline/values-local/assigned-twice.reject.prvb"
    expect (some (.gap "deferred initialization"))
witness assigned from fixture% "finish/baseline/values-local/assigned-later.accept.prvb"
    expect (some (.gap "deferred initialization"))
witness arrayMove from fixture% "finish/baseline/values-element/move-out-of-element.reject.prvb"
    expect (some (.reject "values.element.move"))
witness dropField from fixture% "finish/baseline/values-open/drop-type-field-moved.reject.prvb"
    expect (some (.reject "values.open.owned"))
witness identity from fixture% "finish/baseline/logic-facts/helper-identity-statement-proofs.accept.prvb"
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
witness review_double_move from fixture% "finish/review/double_move.prvb" expect (some (.reject "values.moved"))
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

end Reference.Shared.Sample

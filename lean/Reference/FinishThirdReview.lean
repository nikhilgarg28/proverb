import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

witness third_apart_contradiction from fixture% "finish/third/apart_contradiction.prvb"
    expect (some (.gap "linear"))
witness third_both_break_then_code from fixture% "finish/third/both_break_then_code.prvb"
    expect (some (.reject "ops.reachable"))
witness third_break_outside from fixture% "finish/third/break_outside.prvb"
    expect (some (.reject "ops.loop"))
witness third_break_split_unused from fixture% "finish/third/break_split_unused.prvb"
    expect none
witness third_code_after_dead_bad from fixture% "finish/third/code_after_dead_bad.prvb"
    expect (some (.reject "ops.reachable"))
witness third_field_in_arm from fixture% "finish/third/field_in_arm.prvb"
    expect (some (.gap "partial arrival"))
witness third_field_then_read from fixture% "finish/third/field_then_read.prvb"
    expect (some (.gap "unavailable projection"))
witness third_if_then_loop from fixture% "finish/third/if_then_loop.prvb"
    expect none
witness third_if_then_loop_use from fixture% "finish/third/if_then_loop_use.prvb"
    expect (some (.reject "values.open.join"))
witness third_inner_moves from fixture% "finish/third/inner_moves.prvb"
    expect none
witness third_inner_moves_bad from fixture% "finish/third/inner_moves_bad.prvb"
    expect (some (.reject "core.check.loop"))
witness third_let_call from fixture% "finish/third/let_call.prvb"
    expect none
witness third_local_in_loop from fixture% "finish/third/local_in_loop.prvb"
    expect none
witness third_local_owned_in_loop from fixture% "finish/third/local_owned_in_loop.prvb"
    expect none
witness third_loop_break_only from fixture% "finish/third/loop_break_only.prvb"
    expect none
witness third_loop_forever from fixture% "finish/third/loop_forever.prvb"
    expect none
witness third_loop_in_arm from fixture% "finish/third/loop_in_arm.prvb"
    expect none
witness third_loop_in_arm_moves from fixture% "finish/third/loop_in_arm_moves.prvb"
    expect (some (.reject "values.open.join"))
witness third_loop_move_no_break from fixture% "finish/third/loop_move_no_break.prvb"
    expect (some (.reject "core.check.loop"))
witness third_loop_move_then_break from fixture% "finish/third/loop_move_then_break.prvb"
    expect none
witness third_move_after_loop from fixture% "finish/third/move_after_loop.prvb"
    expect none
witness third_nested_loops from fixture% "finish/third/nested_loops.prvb"
    expect none
witness third_plain_loop_exit_read from fixture% "finish/third/plain_loop_exit_read.prvb"
    expect (some (.reject "values.open.join"))
witness third_plain_loop_exit_split from fixture% "finish/third/plain_loop_exit_split.prvb"
    expect none
witness third_plain_split from fixture% "finish/third/plain_split.prvb"
    expect none
witness third_plain_split_then_loop from fixture% "finish/third/plain_split_then_loop.prvb"
    expect none
witness third_same_contradiction from fixture% "finish/third/same_contradiction.prvb"
    expect (some (.reject "values.exclusive.elements"))
witness third_shadow_in_loop from fixture% "finish/third/shadow_in_loop.prvb"
    expect none
witness third_swap_alias_out from fixture% "finish/third/swap_alias_out.prvb"
    expect none
witness third_swap_both_edges from fixture% "finish/third/swap_both_edges.prvb"
    expect none
witness third_swap_in_loop from fixture% "finish/third/swap_in_loop.prvb"
    expect none
witness third_swap_nested_loop from fixture% "finish/third/swap_nested_loop.prvb"
    expect none
witness third_swap_no_apart_loop from fixture% "finish/third/swap_no_apart_loop.prvb"
    expect (some (.reject "elab.hole"))
witness third_swap_then_break from fixture% "finish/third/swap_then_break.prvb"
    expect none
witness third_two_field_move from fixture% "finish/third/two_field_move.prvb"
    expect (some (.gap "partial record"))
witness third_two_field_rest from fixture% "finish/third/two_field_rest.prvb"
    expect (some (.gap "partial record"))
end Reference.Shared.Sample

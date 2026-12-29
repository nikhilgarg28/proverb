import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

witness fourth_ret_in_arm from fixture% "finish/fourth/ret_in_arm.prvb"
    expect none
witness fourth_ret_after_move from fixture% "finish/fourth/ret_after_move.prvb"
    expect none
witness fourth_ret_after_move_bad from fixture% "finish/fourth/ret_after_move_bad.prvb"
    expect (some (.reject "values.open.join"))
witness fourth_ret_both from fixture% "finish/fourth/ret_both.prvb"
    expect none
witness fourth_ret_both_then from fixture% "finish/fourth/ret_both_then.prvb"
    expect (some (.reject "ops.reachable"))
witness fourth_ret_in_loop from fixture% "finish/fourth/ret_in_loop.prvb"
    expect none
witness fourth_ret_only_loop from fixture% "finish/fourth/ret_only_loop.prvb"
    expect none
witness fourth_ret_loop_move from fixture% "finish/fourth/ret_loop_move.prvb"
    expect none
witness fourth_ret_loop_then_code from fixture% "finish/fourth/ret_loop_then_code.prvb"
    expect (some (.reject "ops.reachable"))
witness fourth_ret_after_loop_move_bad from fixture% "finish/fourth/ret_after_loop_move_bad.prvb"
    expect (some (.reject "core.check.loop"))
witness fourth_cont_then_code from fixture% "finish/fourth/cont_then_code.prvb"
    expect (some (.reject "ops.reachable"))
witness fourth_inner_break_reach from fixture% "finish/fourth/inner_break_reach.prvb"
    expect none
witness fourth_inner_break_only from fixture% "finish/fourth/inner_break_only.prvb"
    expect (some (.reject "ops.reachable"))
witness fourth_break_nested_arm from fixture% "finish/fourth/break_nested_arm.prvb"
    expect none
witness fourth_dead_in_arm from fixture% "finish/fourth/dead_in_arm.prvb"
    expect (some (.reject "ops.reachable"))
witness fourth_ret_value from fixture% "finish/fourth/ret_value.prvb"
    expect none
witness fourth_ret_value_bad from fixture% "finish/fourth/ret_value_bad.prvb"
    expect (some (.reject "types.primitive"))
witness fourth_ret_value_type from fixture% "finish/fourth/ret_value_type.prvb"
    expect (some (.reject "types.primitive"))
witness fourth_ret_missing_tail from fixture% "finish/fourth/ret_missing_tail.prvb"
    expect (some (.reject "types.primitive"))
witness fourth_ret_all_paths from fixture% "finish/fourth/ret_all_paths.prvb"
    expect none
witness fourth_ret_swap from fixture% "finish/fourth/ret_swap.prvb"
    expect none
witness fourth_ret_loop_swap from fixture% "finish/fourth/ret_loop_swap.prvb"
    expect none
witness fourth_ret_local_drop from fixture% "finish/fourth/ret_local_drop.prvb"
    expect none
witness fourth_move_borrowed from fixture% "finish/fourth/move_borrowed.prvb"
    expect (some (.gap "move from borrowed place"))
witness fourth_ret_loop_value from fixture% "finish/fourth/ret_loop_value.prvb"
    expect none
witness fourth_loop_break_no_value from fixture% "finish/fourth/loop_break_no_value.prvb"
    expect (some (.reject "types.primitive"))
witness fourth_same_index_absurd from fixture% "finish/fourth/same_index_absurd.prvb"
    expect (some (.reject "values.exclusive.elements"))
witness fourth_same_index from fixture% "finish/fourth/same_index.prvb"
    expect (some (.reject "values.exclusive.elements"))
witness fourth_copy_then_use from fixture% "finish/fourth/copy_then_use.prvb"
    expect none
witness fourth_move_twice from fixture% "finish/fourth/move_twice.prvb"
    expect (some (.reject "values.modes.bare"))

end Reference.Shared.Sample

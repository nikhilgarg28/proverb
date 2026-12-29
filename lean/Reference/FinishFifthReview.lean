import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

witness fifth_break_drop_split_use from fixture% "finish/fifth/break_drop_split_use.prvb"
    expect (some (.reject "values.open.join"))
witness fifth_cond_not_bool from fixture% "finish/fifth/cond_not_bool.prvb"
    expect (some (.reject "types.primitive"))
witness fifth_copy_drop from fixture% "finish/fifth/copy_drop.prvb"
    expect (some (.reject "types.class.copy"))
witness fifth_discard_result from fixture% "finish/fifth/discard_result.prvb"
    expect (some (.reject "ops.statement.value"))
witness fifth_drop_field_after from fixture% "finish/fifth/drop_field_after.prvb"
    expect none
witness fifth_dup_field from fixture% "finish/fifth/dup_field.prvb"
    expect (some (.reject "mod.names.collision"))
witness fifth_dup_fn from fixture% "finish/fifth/dup_fn.prvb"
    expect (some (.reject "mod.names.collision"))
witness fifth_dup_param from fixture% "finish/fifth/dup_param.prvb"
    expect (some (.reject "mod.names.collision"))
witness fifth_dup_struct from fixture% "finish/fifth/dup_struct.prvb"
    expect (some (.reject "mod.names.collision"))
witness fifth_let_call_arg from fixture% "finish/fifth/let_call_arg.prvb"
    expect (some (.reject "values.modes.call-site"))
witness fifth_let_call_in_arm from fixture% "finish/fifth/let_call_in_arm.prvb"
    expect none
witness fifth_let_call_in_arm_bad from fixture% "finish/fifth/let_call_in_arm_bad.prvb"
    expect (some (.reject "values.open.join"))
witness fifth_let_call_loop from fixture% "finish/fifth/let_call_loop.prvb"
    expect none
witness fifth_let_call_moves from fixture% "finish/fifth/let_call_moves.prvb"
    expect none
witness fifth_let_call_moves_bad from fixture% "finish/fifth/let_call_moves_bad.prvb"
    expect (some (.reject "values.moved"))
witness fifth_let_call_ok from fixture% "finish/fifth/let_call_ok.prvb"
    expect none
witness fifth_let_call_returns_struct from fixture% "finish/fifth/let_call_returns_struct.prvb"
    expect (some (.gap "call initializer outside scalar fragment"))
witness fifth_let_call_type from fixture% "finish/fifth/let_call_type.prvb"
    expect (some (.reject "types.primitive"))
witness fifth_let_call_unit from fixture% "finish/fifth/let_call_unit.prvb"
    expect none
witness fifth_let_call_unused from fixture% "finish/fifth/let_call_unused.prvb"
    expect none
witness fifth_let_out_of_arm from fixture% "finish/fifth/let_out_of_arm.prvb"
    expect (some (.gap "mod.names.lookup"))
witness fifth_loop_cont_value from fixture% "finish/fifth/loop_cont_value.prvb"
    expect none
witness fifth_loop_drop_local from fixture% "finish/fifth/loop_drop_local.prvb"
    expect (some (.reject "core.check.loop"))
witness fifth_nested_dead_loop from fixture% "finish/fifth/nested_dead_loop.prvb"
    expect none
witness fifth_rec_struct from fixture% "finish/fifth/rec_struct.prvb"
    expect (some (.reject "types.decl.finite"))
witness fifth_recursion from fixture% "finish/fifth/recursion.prvb"
    expect none
witness fifth_ret_drop_in_loop from fixture% "finish/fifth/ret_drop_in_loop.prvb"
    expect none
witness fifth_ret_field_drop from fixture% "finish/fifth/ret_field_drop.prvb"
    expect none
witness fifth_ret_field_drop_arm from fixture% "finish/fifth/ret_field_drop_arm.prvb"
    expect none
witness fifth_ret_field_drop_local from fixture% "finish/fifth/ret_field_drop_local.prvb"
    expect none
witness fifth_ret_field_plain from fixture% "finish/fifth/ret_field_plain.prvb"
    expect none
witness fifth_ret_let_field_drop from fixture% "finish/fifth/ret_let_field_drop.prvb"
    expect none
witness fifth_ret_param_drop_other from fixture% "finish/fifth/ret_param_drop_other.prvb"
    expect none
witness fifth_ret_split_drop from fixture% "finish/fifth/ret_split_drop.prvb"
    expect none
witness fifth_ret_u32_missing_else from fixture% "finish/fifth/ret_u32_missing_else.prvb"
    expect (some (.reject "types.primitive"))
witness fifth_shadow_moved from fixture% "finish/fifth/shadow_moved.prvb"
    expect none
witness fifth_shadow_param from fixture% "finish/fifth/shadow_param.prvb"
    expect (some (.reject "types.primitive"))
witness fifth_swap_after_ret_loop from fixture% "finish/fifth/swap_after_ret_loop.prvb"
    expect none
witness fifth_swap_moved_needs from fixture% "finish/fifth/swap_moved_needs.prvb"
    expect (some (.gap "elab.join.value"))
witness fifth_swap_wrong_bound from fixture% "finish/fifth/swap_wrong_bound.prvb"
    expect (some (.reject "elab.hole"))
witness fifth_unknown_fn from fixture% "finish/fifth/unknown_fn.prvb"
    expect (some (.gap "mod.names.lookup"))
witness fifth_unknown_type from fixture% "finish/fifth/unknown_type.prvb"
    expect (some (.gap "mod.names.lookup"))
witness fifth_unknown_var from fixture% "finish/fifth/unknown_var.prvb"
    expect (some (.gap "mod.names.lookup"))

def fifthReview : List Case := [
fifth_break_drop_split_use,
  fifth_cond_not_bool,
  fifth_copy_drop,
  fifth_discard_result,
  fifth_drop_field_after,
  fifth_dup_field,
  fifth_dup_fn,
  fifth_dup_param,
  fifth_dup_struct,
  fifth_let_call_arg,
  fifth_let_call_in_arm,
  fifth_let_call_in_arm_bad,
  fifth_let_call_loop,
  fifth_let_call_moves,
  fifth_let_call_moves_bad,
  fifth_let_call_ok,
  fifth_let_call_returns_struct,
  fifth_let_call_type,
  fifth_let_call_unit,
  fifth_let_call_unused,
  fifth_let_out_of_arm,
  fifth_loop_cont_value,
  fifth_loop_drop_local,
  fifth_nested_dead_loop,
  fifth_rec_struct,
  fifth_recursion,
  fifth_ret_drop_in_loop,
  fifth_ret_field_drop,
  fifth_ret_field_drop_arm,
  fifth_ret_field_drop_local,
  fifth_ret_field_plain,
  fifth_ret_let_field_drop,
  fifth_ret_param_drop_other,
  fifth_ret_split_drop,
  fifth_ret_u32_missing_else,
  fifth_shadow_moved,
  fifth_shadow_param,
  fifth_swap_after_ret_loop,
  fifth_swap_moved_needs,
  fifth_swap_wrong_bound,
  fifth_unknown_fn,
  fifth_unknown_type,
  fifth_unknown_var]

-- This mixed element/value argument is outside the fixture syntax.
#guard match Fixture.read (include_str "finish/fifth/swap_xs_i.prvb") with
  | .error _ => true
  | _ => false

end Reference.Shared.Sample

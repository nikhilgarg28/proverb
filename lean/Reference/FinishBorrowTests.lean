import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

#guard !Counter.find [] (.ne .opaque .opaque)

witness param_assign from fixture% "finish/borrows/param_assign.prvb" expect none
witness param_early from fixture% "finish/borrows/param_early.prvb"
    expect (some (.reject "values.open.borrowed"))
witness param_move from fixture% "finish/borrows/param_move.prvb"
    expect (some (.reject "values.open.borrowed"))
witness param_refill from fixture% "finish/borrows/param_refill.prvb" expect none
witness shared_assign from fixture% "finish/borrows/shared_assign.prvb"
    expect (some (.reject "values.local"))

witness mutfields from fixture% "finish/borrows/mutfields.prvb"
    expect none
witness mutsame from fixture% "finish/borrows/mutsame.prvb"
    expect (some (.reject "values.exclusive"))
witness mixsame from fixture% "finish/borrows/mixsame.prvb"
    expect (some (.reject "values.exclusive"))
witness sharedtwice from fixture% "finish/borrows/sharedtwice.prvb"
    expect none
witness immut from fixture% "finish/borrows/immut.prvb"
    expect (some (.reject "values.local"))
witness uninit from fixture% "finish/borrows/uninit.prvb"
    expect (some (.reject "values.local"))
witness copyafter from fixture% "finish/borrows/copyafter.prvb"
    expect none

witness copybefore from fixture% "finish/borrows/copybefore.prvb" expect none
witness sib_ok from fixture% "finish/borrows/sib_ok.prvb" expect none
witness sib_move from fixture% "finish/borrows/sib_move.prvb" expect none
witness sib_move2 from fixture% "finish/borrows/sib_move2.prvb" expect (some (.reject "values.open.close"))
witness whole_after from fixture% "finish/borrows/whole_after.prvb" expect (some (.reject "values.open.close"))
witness moveafter from fixture% "finish/borrows/moveafter.prvb" expect (some (.reject "values.moved"))
witness nested_call from fixture% "finish/borrows/nested_call.prvb" expect none

witness facts_mut from fixture% "finish/borrows/facts_mut.prvb" expect (some (.reject "logic.prove"))
witness facts_sib from fixture% "finish/borrows/facts_sib.prvb" expect none
witness facts_shared from fixture% "finish/borrows/facts_shared.prvb" expect none
witness call_needs from fixture% "finish/borrows/call_needs.prvb" expect none
witness call_bad_need from fixture% "finish/borrows/call_bad_need.prvb" expect (some (.reject "fn.contract.discharge"))
witness call_gives from fixture% "finish/borrows/call_gives.prvb" expect none
witness call_old from fixture% "finish/borrows/call_old.prvb" expect none

witness keep_twice from fixture% "finish/borrows/keep_twice.prvb" expect none
witness keep_three from fixture% "finish/borrows/keep_three.prvb" expect none
witness put_keep from fixture% "finish/borrows/put_keep.prvb" expect none

witness join_sibling from fixture% "finish/borrows/join_sibling.prvb" expect none

witness loop_sibling from fixture% "finish/borrows/loop_sibling.prvb" expect none

witness nested_write from fixture% "finish/borrows/nested_write.prvb" expect (some (.reject "fn.contract.discharge"))

witness return_write from fixture% "finish/borrows/return_write.prvb" expect none

witness index_mut from fixture% "finish/borrows/index_mut.prvb" expect none
witness index_shared from fixture% "finish/borrows/index_shared.prvb" expect none
witness index_missing from fixture% "finish/borrows/index_missing.prvb" expect (some (.reject "elab.hole"))
witness index_literal from fixture% "finish/borrows/index_literal.prvb" expect none
witness index_pair from fixture% "finish/borrows/index_pair.prvb" expect none
witness index_alias from fixture% "finish/borrows/index_alias.prvb" expect (some (.reject "values.exclusive.elements"))
witness index_shared_twice from fixture% "finish/borrows/index_shared_twice.prvb" expect none
witness index_apart from fixture% "finish/borrows/index_apart.prvb" expect (some (.reject "elab.hole"))
witness index_root from fixture% "finish/borrows/index_root.prvb" expect (some (.reject "values.exclusive"))
witness index_reverse from fixture% "finish/borrows/index_reverse.prvb" expect none

witness index_frozen from fixture% "finish/borrows/index_frozen.prvb" expect none

-- The new value 3 is out of bounds. Re-reading the index at entry
-- would invalidate the certificate even though the original i is bounded.
witness index_late from fixture% "finish/borrows/index_late.prvb" expect none
witness index_oob from fixture% "finish/borrows/index_oob.prvb" expect (some (.reject "elab.hole"))
witness index_two_literals from fixture% "finish/borrows/index_two_literals.prvb" expect none

witness index_three_literals from fixture% "finish/borrows/index_three_literals.prvb" expect none
witness index_three from fixture% "finish/borrows/index_three.prvb" expect none
witness index_mixed from fixture% "finish/borrows/index_mixed.prvb" expect none
witness index_nested_write from fixture% "finish/borrows/index_nested_write.prvb" expect none

witness put_twice from fixture% "finish/borrows/put_twice.prvb" expect (some (.reject "logic.prove"))
witness missing_pair from fixture% "finish/borrows/missing_pair.prvb" expect (some (.reject "elab.hole"))
witness late_use from fixture% "finish/borrows/late_use.prvb" expect (some (.reject "elab.hole"))

-- Unrelated inconsistent or unsupported assumptions preclude a witness.
#guard !Counter.find [("bad",.ne .opaque .opaque)] (.lt (.numeral 4) (.numeral 3))
#guard !Counter.find [("bad",.unavailable)] (.lt (.numeral 4) (.numeral 3))
#guard Counter.find [("i0",.snap Ty.word),("i1",.snap Ty.word),
  ("old",.lt (.var "i0") (.numeral 3))] (.lt (.var "i1") (.numeral 3))

#guard infer [("x",.definition Ty.word (.numeral 3))] (.var "x") == some (.snap Ty.word)
#guard !Counter.find [("x",.definition Ty.word (.numeral 3))] (.equal (.var "x") (.numeral 3))
#guard !Counter.find [("b",.snap .bool),("x",.snap (.int 32 false)),
  ("h",.ne (.var "b") (.value (.bool true))),("g",.equal (.var "x") (.numeral 3))]
  (.equal (.var "b") (.value (.bool false)))
#guard !Counter.find [("x",.snap (.int 32 false))] (.lt (.var "x") (.numeral 4294967296))
#guard !Counter.find [("bad",.equal .opaque .opaque)] (.lt (.numeral 4) (.numeral 3))

private def counterWorld : World :=
  {records := [("N",{fields := [("x",.int 32 false),("y",.bool)]})]}
private def owners : Counter.Ctx := [("n",.snap (.record "N")),("m",.snap (.record "N"))]
private def projection (x f : String) := Term.field (.var x) f
#guard Counter.find owners (.lt (projection "n" "x") (.numeral 3)) counterWorld
#guard !Counter.find owners (.lt (projection "n" "x") (.numeral 4294967296)) counterWorld
#guard !Counter.find (owners ++ [("x",.equal (projection "n" "x") (projection "m" "x")),
  ("y",.equal (projection "n" "y") (projection "m" "y"))])
  (.equal (.var "n") (.var "m")) counterWorld

witness loop_return from fixture% "finish/borrows/loop_return.prvb" expect none
witness usize_known from fixture% "finish/borrows/usize_known.prvb" expect none
witness usize_known2 from fixture% "finish/borrows/usize_known2.prvb" expect none
witness usize_knownbad from fixture% "finish/borrows/usize_knownbad.prvb" expect (some (.reject "elab.hole"))
witness usize_lp_idx from fixture% "finish/borrows/usize_lp_idx.prvb" expect (some (.reject "elab.hole"))
witness usize_oob_block2 from fixture% "finish/borrows/usize_oob_block2.prvb" expect (some (.reject "elab.hole"))
witness if_same from fixture% "finish/borrows/if_same.prvb" expect none
witness if_put from fixture% "finish/borrows/if_put.prvb" expect (some (.reject "fn.contract.discharge"))
witness join_outer from fixture% "finish/borrows/join_outer.prvb" expect none
witness join_restore from fixture% "finish/borrows/join_restore.prvb" expect none
witness join_outer_fact from fixture% "finish/borrows/join_outer_fact.prvb" expect none
witness join_distinct from fixture% "finish/borrows/join_distinct.prvb" expect (some (.reject "logic.prove"))
witness join_temporary from fixture% "finish/borrows/join_temporary.prvb" expect none
witness join_exits from fixture% "finish/borrows/join_exits.prvb" expect none
witness join_head from fixture% "finish/borrows/join_head.prvb" expect (some (.reject "logic.prove"))

witness bound_if from fixture% "finish/borrows/bound_if.prvb" expect none
witness bound_loop from fixture% "finish/borrows/bound_loop.prvb" expect none
witness bound_outer from fixture% "finish/borrows/bound_outer.prvb" expect none
witness usize_need from fixture% "finish/borrows/usize_need.prvb" expect none
witness nested_nest from fixture% "finish/borrows/nested_nest.prvb" expect none
witness nested_nestl from fixture% "finish/borrows/nested_nestl.prvb" expect none
witness nested_lif from fixture% "finish/borrows/nested_lif.prvb" expect none
witness nested_lnest from fixture% "finish/borrows/nested_lnest.prvb" expect none
witness nested_ret2 from fixture% "finish/borrows/nested_ret2.prvb" expect none
witness nested_w11 from fixture% "finish/borrows/nested_w11.prvb" expect none
witness nested_bnest from fixture% "finish/borrows/nested_bnest.prvb" expect none
witness nested_w12 from fixture% "finish/borrows/nested_w12.prvb" expect (some (.reject "logic.prove"))
witness nested_w13 from fixture% "finish/borrows/nested_w13.prvb" expect (some (.reject "logic.prove"))
witness nested_oself from fixture% "finish/borrows/nested_oself.prvb" expect none
witness nested_whole2 from fixture% "finish/borrows/nested_whole2.prvb" expect none
witness nested_w2 from fixture% "finish/borrows/nested_w2.prvb" expect none
witness nested_whole from fixture% "finish/borrows/nested_whole.prvb" expect none
witness nested_wmix from fixture% "finish/borrows/nested_wmix.prvb" expect none
witness nested_w6 from fixture% "finish/borrows/nested_w6.prvb" expect none
witness nested_usj from fixture% "finish/borrows/nested_usj.prvb" expect none
witness nested_w7 from fixture% "finish/borrows/nested_w7.prvb" expect (some (.reject "logic.prove"))
witness nested_opaque from fixture% "finish/nested_opaque.prvb" expect (some (.gap "equality search"))

witness output_setvis from fixture% "finish/borrows/output_setvis.prvb" expect none
witness output_r1 from fixture% "finish/borrows/output_r1.prvb" expect none
witness output_r2 from fixture% "finish/borrows/output_r2.prvb" expect none
witness output_r6 from fixture% "finish/borrows/output_r6.prvb" expect none
witness output_r4 from fixture% "finish/borrows/output_r4.prvb" expect none
witness output_r5 from fixture% "finish/borrows/output_r5.prvb" expect none
witness output_mixed from fixture% "finish/borrows/output_mixed.prvb" expect none
witness borrowed_tail from fixture% "finish/borrows/borrowed_tail.prvb"
    expect (some (.gap "match pattern on borrowed place"))
witness owned_tail from fixture% "finish/borrows/owned_tail.prvb" expect none
witness shared_enum_match from fixture% "finish/borrows/shared_enum_match.prvb"
    expect (some (.gap "match pattern on borrowed place"))
witness mut_enum_match from fixture% "finish/borrows/mut_enum_match.prvb"
    expect (some (.gap "match pattern on borrowed place"))
witness owned_enum_match from fixture% "finish/borrows/owned_enum_match.prvb"
    expect none

def borrowCases := [
  borrowed_tail,owned_tail,shared_enum_match,mut_enum_match,owned_enum_match,
  output_mixed,output_setvis,output_r1,output_r2,output_r6,output_r4,output_r5,
  nested_opaque,
  nested_nest,nested_nestl,nested_lif,nested_lnest,nested_ret2,
  nested_w11,nested_bnest,nested_w12,nested_w13,nested_oself,
  nested_whole2,nested_w2,nested_whole,nested_wmix,nested_w6,
  nested_usj,nested_w7,
  usize_need,bound_outer,bound_loop,bound_if,join_head,join_exits,join_temporary,join_distinct,join_outer_fact,join_restore,join_outer,
  if_put,if_same,usize_oob_block2,usize_lp_idx,usize_knownbad,usize_known2,usize_known,
  loop_return,keep_three,put_keep,put_twice,missing_pair,late_use,
  index_three_literals,index_three,index_mixed,index_nested_write,
  return_write,nested_write,loop_sibling,join_sibling,keep_twice,
  index_late,index_oob,index_two_literals,
  index_frozen,index_mut,index_shared,index_missing,index_literal,index_pair,
  index_alias,index_shared_twice,index_apart,index_root,index_reverse,
  facts_mut,facts_sib,facts_shared,call_needs,call_bad_need,call_gives,call_old,
  copybefore,sib_ok,sib_move,sib_move2,whole_after,moveafter,nested_call,
  mutfields,mutsame,mixsame,sharedtwice,immut,uninit,copyafter,
  param_assign,param_early,param_move,param_refill,shared_assign]
#guard param_assign.inputs.any fun p => p.header.writtenStars == ["g"]
#guard borrowed_tail.inputs.any fun p => p.header.writtenStars == ["p"]
#guard nested_call.inputs.any fun p => p.header.writtenStars == ["x"]
#guard borrowCases.all fun c => verdict c.inputs == c.status

-- An old fact is usable at a place only while that place still names its
-- old value. A call may leave the same fact usable at a disjoint field.
open Proverb.CoreSpec in
private def preservedFields (mode : Mode) : Option (Bool × Bool) := do
  let w : World := {records := [("N",{fields := [("x",.int 32 false),("y",.int 32 false)]})]}
  let h : Header := {params := [("n",.mut,.record "N")]}
  let old := initial logic h
  let fact := fun base f => SortOf.equal (logic.part base (.field f)) (.numeral 3)
  let flow := old.addLogic [("hx",fact (.var "n") "x"),("hy",fact (.var "n") "y")]
  let pass := passArguments logic (sourceRules logic) w {flow} "site" [(mode,.field "n" "x")]
  let .accept (_,out) := (pass.run allRules Work.done).result | none
  let some ⟨_,_,.whole v⟩ := out.lookup "n" | none
  return ((lookup out.logic (fact v "x")).isSome,(lookup out.logic (fact v "y")).isSome)

#guard preservedFields .shr == some (true,true)
#guard preservedFields .mut == some (false,true)
end Reference.Shared.Sample

import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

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

witness keep_twice from fixture% "finish/equality/keep_twice.prvb" expect (some (.gap "equality search"))

witness join_sibling from fixture% "finish/equality/join_sibling.prvb" expect (some (.gap "equality search"))

witness loop_sibling from fixture% "finish/equality/loop_sibling.prvb" expect (some (.gap "equality search"))

witness nested_write from fixture% "finish/equality/nested_write.prvb" expect (some (.gap "equality search"))

witness return_write from fixture% "finish/borrows/return_write.prvb" expect none

def borrowCases := [return_write,nested_write,loop_sibling,join_sibling,keep_twice,facts_mut,facts_sib,facts_shared,call_needs,call_bad_need,call_gives,call_old,
  copybefore,sib_ok,sib_move,sib_move2,whole_after,moveafter,nested_call,
  mutfields,mutsame,mixsame,sharedtwice,immut,uninit,copyafter,
  param_assign,param_early,param_move,param_refill,shared_assign]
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

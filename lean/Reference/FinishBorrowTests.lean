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

def borrowCases := [param_assign,param_early,param_move,param_refill,shared_assign]
#guard borrowCases.all fun c => verdict c.inputs == c.status
end Reference.Shared.Sample

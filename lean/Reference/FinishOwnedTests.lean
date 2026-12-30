import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

witness deferredAssigned from fixture% "finish/baseline/values-local/assigned-later.accept.prvb"
    expect none
witness deferredPaths from fixture% "finish/owned/deferred_paths.prvb"
    expect none
witness deferredLoopReassign from fixture% "finish/owned/deferred_loop_reassign.prvb"
    expect (some (.reject "values.local"))
witness partialSame from fixture% "finish/owned/partial_same.prvb"
    expect none
witness partialDrop from fixture% "finish/owned/partial_drop.prvb"
    expect (some (.reject "values.open.join"))
witness partialPlain from fixture% "finish/owned/partial_plain.prvb"
    expect none

def ownedCases : List Case :=
  [deferredAssigned,deferredPaths,deferredLoopReassign,partialSame,partialDrop,partialPlain]

#guard ownedCases.all fun c => verdict c.inputs == c.status

end Reference.Shared.Sample

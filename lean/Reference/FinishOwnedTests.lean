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

witness fieldReinitialize from fixture% "finish/owned/field_reinitialize.prvb"
    expect none
witness fieldUnderEmptyRoot from fixture% "finish/owned/field_under_empty_root.prvb"
    expect (some (.gap "field assignment on uninitialized local"))
witness fieldUnderMovedRoot from fixture% "finish/owned/field_under_moved_root.prvb"
    expect (some (.gap "field assignment under moved-out root"))

def ownedCases : List Case :=
  [deferredAssigned,deferredPaths,deferredLoopReassign,partialSame,partialDrop,partialPlain,
   fieldReinitialize,fieldUnderEmptyRoot,fieldUnderMovedRoot]

#guard ownedCases.all fun c => verdict c.inputs == c.status

end Reference.Shared.Sample

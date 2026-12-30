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

witness letRecordRest from fixture% "finish/owned/let_record_rest.prvb"
    expect none
witness letRecordKeepsDrop from fixture% "finish/owned/let_record_keeps_drop.prvb"
    expect none
witness letTupleWildcard from fixture% "finish/owned/let_tuple_wildcard.prvb"
    expect none
witness letWholeWildcard from fixture% "finish/owned/let_whole_wildcard.prvb"
    expect none
witness letWholeAfterField from fixture% "finish/owned/let_whole_after_field.prvb"
    expect (some (.reject "values.open.close"))
witness letRootHasDrop from fixture% "finish/owned/let_root_has_drop.prvb"
    expect (some (.reject "values.open.owned"))

-- These programs are retained as source inputs. Until their forms are in the
-- fragment, importing them returns a named gap.
#guard match Fixture.read (include_str "finish/owned/let_temporary.prvb") with
  | .error _ => true
  | .ok _ => false
#guard match Fixture.read (include_str "finish/owned/let_ignored_linear.prvb") with
  | .error e => e == "linear pattern classes outside fragment"
  | .ok _ => false

def ownedCases : List Case :=
  [deferredAssigned,deferredPaths,deferredLoopReassign,partialSame,partialDrop,partialPlain,
   fieldReinitialize,fieldUnderEmptyRoot,fieldUnderMovedRoot,
   letRecordRest,letRecordKeepsDrop,letTupleWildcard,letWholeWildcard,
   letWholeAfterField,letRootHasDrop]

#guard ownedCases.all fun c => verdict c.inputs == c.status

end Reference.Shared.Sample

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
    expect none
witness partialSibling from fixture% "finish/owned/partial_sibling.prvb"
    expect none
witness partialBreak from fixture% "finish/owned/partial_break.prvb"
    expect none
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

-- The small fixture parser still excludes multi-argument calls and Abort.
#guard match Fixture.read (include_str "finish/owned/let_temporary.prvb") with
  | .error _ => true
  | .ok _ => false
#guard match Fixture.read (include_str "finish/owned/let_ignored_linear.prvb") with
  | .error e => e == "linear pattern classes outside fragment"
  | .ok _ => false

witness enumCopy from fixture% "finish/owned/enum_copy.prvb"
    expect none
witness enumDrop from fixture% "finish/owned/enum_drop.prvb"
    expect none
witness enumTagOnly from fixture% "finish/owned/enum_no_binds.prvb"
    expect none
witness enumPlain from fixture% "finish/owned/enum_plain.prvb"
    expect none
witness enumPlainReuse from fixture% "finish/owned/enum_plain_reuse.prvb"
    expect (some (.reject "values.open.join"))
witness enumUnreachable from fixture% "finish/owned/enum_duplicate.prvb"
    expect (some (.reject "ops.match.unreachable"))
witness enumPayloadEscape from fixture% "finish/eighth/enum_payload_escape.reject.prvb"
    expect (some (.gap "mod.names.lookup"))
witness enumIncomplete from fixture% "finish/owned/enum_missing.prvb"
    expect (some (.reject "ops.match.exhaustive"))

witness matchRecordRest from fixture% "finish/owned/match_record_rest.prvb"
    expect none
witness matchTupleWildcard from fixture% "finish/owned/match_tuple_wildcard.prvb"
    expect none
witness matchWholeAfterField from fixture% "finish/owned/match_whole_after_field.prvb"
    expect (some (.reject "values.open.close"))

-- Seed 1004, case 395. The loop lists the array after a split that
-- consumed a Drop parameter on just one path.
witness loopAfterSplit from fixture% "finish/owned/case_00395.prvb"
    expect none

witness flagsLiteral from fixture% "finish/construction/bool_fields.accept.prvb"
    expect none
witness unitVariant from fixture% "finish/construction/unit_variant.accept.prvb"
    expect none
witness variantPayload from fixture% "finish/construction/variant_payload.accept.prvb"
    expect none

-- The constructor must save the first operand before reading the next.
#guard verdict (fixture% "finish/construction/read_first.accept.prvb") == none
#guard verdict (fixture% "finish/construction/move_first.reject.prvb") == some (.reject "values.moved")
#guard verdict (fixture% "finish/construction/same_argument.reject.prvb") == some (.reject "values.moved")
#guard verdict (fixture% "finish/construction/nested.accept.prvb") == none

-- A field and the argument of its enum initializer need distinct slots.
#guard verdict (fixture% "finish/construction/record_enum.accept.prvb") == none
#guard verdict (fixture% "finish/construction/record_enum_move.accept.prvb") == none

#guard verdict (fixture% "finish/eighth/enum_wrong_arity.reject.prvb") == some (.reject "ops.pat.forms")
#guard verdict (fixture% "finish/eighth/struct_nested_whole.reject.prvb") == some (.reject "values.open.close")
witness refillNested from fixture% "finish/eighth/struct_nested_refill.accept.prvb"
    expect none
witness replaceGuard from fixture% "finish/eighth/assign_drops_old.accept.prvb"
    expect none
witness temporaryLet from fixture% "finish/places/let_temporary.accept.prvb"
    expect none

-- The edge following a store uses the next source site. Temporary
-- construction slots must already be gone on every arriving edge.
witness armCall from fixture% "finish/places/review_t1.accept.prvb"
    expect none
witness loopField from fixture% "finish/places/review_l2.accept.prvb"
    expect none
witness partialStore from fixture% "finish/places/review_a1.accept.prvb"
    expect none
#guard verdict (fixture% "finish/places/review_r1.accept.prvb") == none
#guard verdict (fixture% "finish/places/review_immutable.reject.prvb") == some (.reject "values.local")

def ownedCases : List Case :=
  [armCall,loopField,partialStore,deferredAssigned,deferredPaths,deferredLoopReassign,partialSame,partialDrop,partialSibling,partialBreak,partialPlain,
   fieldReinitialize,fieldUnderEmptyRoot,fieldUnderMovedRoot,
   letRecordRest,letRecordKeepsDrop,letTupleWildcard,letWholeWildcard,
   letWholeAfterField,letRootHasDrop,
   enumCopy,enumDrop,enumTagOnly,enumPlain,enumPlainReuse,enumUnreachable,enumPayloadEscape,enumIncomplete,
   matchRecordRest,matchTupleWildcard,matchWholeAfterField,loopAfterSplit,refillNested,replaceGuard,temporaryLet,flagsLiteral,unitVariant,variantPayload]

#guard ownedCases.all fun c => verdict c.inputs == c.status

end Reference.Shared.Sample

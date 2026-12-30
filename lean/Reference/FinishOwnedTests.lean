import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

-- These assertions exercise the whole verdict path. They do not count
-- as Core certificates.
def ownedVerdicts : List (List Input × Status) :=
  [(fixture% "finish/baseline/values-local/assigned-later.accept.prvb",none),
   (fixture% "finish/owned/deferred_paths.prvb",none),
   (fixture% "finish/owned/deferred_loop_reassign.prvb",some (.reject "values.local")),
   (fixture% "finish/owned/partial_same.prvb",none),
   (fixture% "finish/owned/partial_drop.prvb",some (.reject "values.open.join")),
   (fixture% "finish/owned/partial_plain.prvb",none)]

#guard ownedVerdicts.all fun (inputs,expected) => verdict inputs == expected

end Reference.Shared.Sample

import Reference.NestedSearch

namespace Reference.NestedSearch

run_cmd do
  let env ← Lean.getEnv
  match thirdJump env with
  | .error e => throwError e
  | .ok witness => Lean.logInfo witness
  let counts ← search env 40 11
  -- Accepted, join and branch, two of each, loop, combined loop, bounded runs.
  unless counts == (4,4,3,4,4,10) do throwError "unexpected nested coverage {counts}"

end Reference.NestedSearch

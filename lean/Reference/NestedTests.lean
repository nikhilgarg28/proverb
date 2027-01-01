import Reference.NestedSearch

namespace Reference.NestedSearch

run_cmd do
  let env ← Lean.getEnv
  match thirdJump env with
  | .error e => throwError e
  | .ok witness => Lean.logInfo witness
  let counts ← search env 40 11
  unless counts == (5,3,2) do throwError "unexpected nested coverage {counts}"

end Reference.NestedSearch

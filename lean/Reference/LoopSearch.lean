import Reference.BranchSearch

/-! The condition stream is ordinary Core data. On continue we shift
the second bit into the first and write false to the second. Thus even
[true,true] exits on the third visit, without changing the machine. -/
namespace Reference.LoopSearch
open Proverb.CoreSpec Reference.Shared.Sample Reference.Straight.Search
open Reference.BranchSearch

def loopHeader : Shared.Header :=
  {header with params := header.params ++ [("next",.val,.bool),("side",.val,.bool)]}

def checkLoop (h : Shared.Header) (src : S) :=
  let world : Shared.World := {w with functions := ("probe",loopHeader)::w.functions}
  let K := logicFor world
  checkFn K (Shared.declarations K world) (oracle world) (h.sig K) src

def shift : S :=
  .clear (.loc "flag") (.assign (.loc "flag") (.use (.copy (.loc "next")))
    (.clear (.loc "next") (.assign (.loc "next") (.use (.const (.bool false))) (.continue "again" []))))

def loopBody (atHead atExit : Bool) (step left right tail : List String) : Except String S := do
  let stop : S := .break "again" []
  let exits : S := .case (.copy (.loc "side")) "exitChoice"
    [("true",none,← emit left stop),("false",none,← emit right stop)]
  let body := branch (← emit step shift) exits
  let head : List (Listed Term) := [("flag","f"),("next","n")]
  let box (listed : Bool) : List (Listed Term) := if listed then [("b","box")] else []
  return .loop "again" (head ++ box atHead) [] [] (box atExit) [] body (← emit tail done)

def inputs := [false,true]

def exitPhrases : List (List String) := [
  [], ["drop b"], ["unpack b"], ["unpack b","pack b"], ["unpack b","drop b.child"],
  ["unpack b","var g","g=b.child","take g","end g"]]

def replaceChild := ["unpack b","drop b.child","b.child=mk()","pack b"]

def searchLoops (env : Lean.Environment) : Except String (List (Nat × Nat)) := do
  for (h,s) in [(takeH,takeSrc),(mkH,mkSrc)] do
    if let .error e := checkLoop h s then throw s!"callee: {e.rule} {e.detail}"
  for flag in inputs do
    for next in inputs do
      for side in inputs do
        if let .error e := checkLoop entryH (caller flag [next,side]) then
          throw s!"caller: {e.rule} {e.detail}"
  let mut counts := []
  for (atHead,atExit) in [(false,false),(false,true),(true,false),(true,true)] do
    let mut count := 0
    let mut replacements := 0
    for step in [[],["unpack b","pack b"],replaceChild,["drop b"],["unpack b","drop b.child"]] do
      for left in exitPhrases do
        for right in exitPhrases do
          for tail in tails do
            let src ← loopBody atHead atExit step left right tail
            if (checkLoop loopHeader src).isOk then
              count := count + 1
              if step == replaceChild then replacements := replacements + 1
              for flag in inputs do
                for next in inputs do
                  for side in inputs do
                    let visits := if flag then (if next then 3 else 2) else 1
                    let result := run env flag src loopHeader [next,side] visits
                    let label := s!"{atHead}/{atExit} {step} {left}/{right} {tail} {flag} {next} {side}"
                    match result with
                    | .ok none => pure ()
                    | .ok (some fault) => throw s!"{label}: {repr fault}"
                    | .error e => throw s!"{label}: {e}"
    counts := (count,replacements)::counts
  return counts.reverse

run_cmd do
  match searchLoops (← Lean.getEnv) with
  | .error e => throwError e
  | .ok counts =>
    -- Each pair counts accepted bodies and those that allocate a new
    -- child on the back edge. Pin both to catch a vacuous search.
    unless counts == [(20,0),(8,0),(54,18),(24,8)] do
      throwError "unexpected loop coverage: {counts}"

end Reference.LoopSearch

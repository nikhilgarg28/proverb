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

def shift (label : String := "again") : S :=
  .clear (.loc "flag") (.assign (.loc "flag") (.use (.copy (.loc "next")))
    (.clear (.loc "next") (.assign (.loc "next") (.use (.const (.bool false))) (.continue label []))))

def loopBody (atHead atExit : Bool) (step left right tail : List String) : Except String S := do
  let stop : S := .break "again" []
  let exits : S := .case (.copy (.loc "side")) "exitChoice"
    [("true",none,← emit left stop),("false",none,← emit right stop)]
  let body := branch (← emit step (shift "again")) exits
  let head : List (Listed Term) := [("flag","f"),("next","n")]
  let box (listed : Bool) : List (Listed Term) := if listed then [("b","box")] else []
  return .loop "again" (head ++ box atHead) [] [] (box atExit) [] body (← emit tail done)

def inputs := [false,true]

def exitPhrases : List (List String) := [
  [], ["drop b"], ["unpack b"], ["unpack b","pack b"], ["unpack b","drop b.child"],
  ["unpack b","var g","g=b.child","take g","end g"]]

def replaceChild := ["unpack b","drop b.child","b.child=mk()","pack b"]

inductive Mutation where
  | clean | staleHead | firstBreak | forgetPartial
  deriving BEq, Repr

/-- A copy of the outer loop rule for this grammar. As in the join
search, the real checker handles everything inside the loop. -/
def loopRule (bug : Mutation) (src : S) : M Term SortOf Unit := do
  let .loop l listed params inits exitListed exitParams body rest := src
    | throw (err "core.check.loop" "expected loop")
  let world : Shared.World := {w with functions := ("probe",loopHeader)::w.functions}
  let K := logicFor world
  let D := Shared.declarations K world
  let O := oracle world
  let sig := loopHeader.sig K
  let S := entryState K sig
  let params ← paramsHere K D O S listed params
  let exitParams ← paramsHere K D O S exitListed exitParams
  let head : JoinSig Term SortOf := {listed,params,base := S}
  let exit : JoinSig Term SortOf := {listed := exitListed,params := exitParams,base := S}
  arrives K D O S l head inits
  let _ ← takeDiffs K D l
  let saved ← get
  let mut U : List String := []
  let mut stable := false
  for _ in List.range (S.locals.length + 1) do
    if !stable then
      modify fun g => {g with diffs := saved.diffs}
      let current ← enters K D O S listed params U []
      checkStmt K D O sig [(l,head),(l ++ ".exit",exit)] current body
      let (d0,_,sh) ← takeDiffs K D l
      let d := d0 ++ sh.map Prod.fst
      if bug == .staleHead || d.all (U.contains ·) then stable := true
      else U := (U ++ d).eraseDups
  need stable (err "core.check.loop" "head did not settle")
  let label := l ++ ".exit"
  if bug == .firstBreak then putJumps label ((← takeJumps label).take 1)
  let (unavailable,moved,shaped) ← takeDiffs K D label (some S)
  let target ← enters K D O S exitListed exitParams unavailable moved
    (if bug == .forgetPartial then [] else shaped)
  checkStmt K D O sig [] target rest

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
            let ok := (checkLoop loopHeader src).isOk
            unless ((loopRule .clean src).run' {}).isOk == ok do
              throw s!"loop copy disagrees: {atHead}/{atExit} {step} {left}/{right} {tail}"
            if ok then
              count := count + 1
              if step == replaceChild then replacements := replacements + 1
              for flag in inputs do
                for next in inputs do
                  for side in inputs do
                    let visits : Nat := if flag then (if next then 3 else 2) else 1
                    let result := run env flag src loopHeader [next,side] (some visits)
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

def mutations (env : Lean.Environment) : Except String (List String) := do
  let mut caught := []
  let mut found : List Mutation := []
  let partialBox := ["unpack b","drop b.child"]
  for (bug,step,left,right) in [
      (Mutation.clean,[],[],[]),
      (.staleHead,["drop b"],[],[]),
      (.firstBreak,[],["drop b"],[]),
      (.firstBreak,[],[],["drop b"]),
      (.forgetPartial,[],partialBox,partialBox)] do
    let src ← loopBody false false step left right ["drop b"]
    let accepts m := ((loopRule m src).run' {}).isOk
    let ok := (checkLoop loopHeader src).isOk
    unless accepts .clean == ok do throw s!"loop copy disagrees on {repr bug}"
    if bug == .clean && !ok then throw "rejected loop control"
    if ok || !accepts bug || found.contains bug then continue
    for side in inputs do
      let flag := bug == .staleHead
      if let some .doubleDrop ← run env flag src loopHeader [false,side] (some (if flag then 2 else 1)) then
        found := bug :: found
        caught := s!"{repr bug}, flag={flag}, side={side}: doubleDrop" :: caught
        break
  return caught

/-- On one side both exits escape the join directly. On the other a
jump reaches the same choice in the continuation. The second program
puts the loop in just one arm of a branch. -/
def combinations (env : Lean.Environment) : Except String Unit := do
  let stop : S := .break "again" []
  let choose (yes no : S) : S :=
    .case (.copy (.loc "side")) "which" [("true",none,yes),("false",none,no)]
  let tail ← emit ["drop b"] done
  let loop (body : S) : S := .loop "again" [("flag","f"),("next","n")] [] [] [] [] body tail
  let test := branch (shift "again") stop
  let joined := loop (.join "j" [] [] test (choose test jump))
  let inside := choose (loop test) tail
  for (conditional,src) in [(false,joined),(true,inside)] do
    if let .error e := checkLoop loopHeader src then
      throw s!"combined loop {conditional}: {e.rule} {e.detail}"
    for flag in inputs do
      for next in inputs do
        for side in inputs do
          let visits : Nat := if conditional && !side then 0 else if flag then (if next then 3 else 2) else 1
          if let some fault ← run env flag src loopHeader [next,side] (some visits) then
            throw s!"combined loop {conditional}: {repr fault}"

run_cmd do
  let env ← Lean.getEnv
  if let .error e := combinations env then throwError e
  match mutations env with
  | .error e => throwError e
  | .ok caught =>
    unless caught.length == 3 do throwError "unexpected loop witnesses: {caught}"
    Lean.logInfo s!"{caught}"

end Reference.LoopSearch

import Reference.StraightSearch

/-! Exhaust a finite grammar of ownership operations on both sides of
a boolean branch and at the common continuation. The same checked
routine runs twice, with its condition supplied by two closed callers. -/
namespace Reference.BranchSearch
open Proverb.CoreSpec Kernel Reference.Shared.Sample Reference.Owned
open Reference.Straight Reference.Straight.Search

/-- The search fragment extends Straight without changing the scope of
StraightLineSafety. Only the boolean scrutinee can choose a successor. -/
inductive Branching (calls drops : List String) : Body → Prop where
  | line {k} : Straight calls drops k → Branching calls drops k
  | choose {x h yes no} : Branching calls drops yes → Branching calls drops no →
      Branching calls drops (.case (.copy (.loc x)) h
        [("true",none,yes),("false",none,no)])
  | join {j k arms} : Branching calls drops k → Branching calls drops arms →
      Branching calls drops (.join j [] [] k arms)
  | loop {l head exit body rest} : Branching calls drops body → Branching calls drops rest →
      Branching calls drops (.loop l head [] [] exit [] body rest)
  | break {l} : Branching calls drops (.break l [])
  | continue {l} : Branching calls drops (.continue l [])
  | clear {x k} : Branching calls drops k → Branching calls drops (.clear (.loc x) k)
  | jump {j} : Branching calls drops (.jump j [])
  | var {x T k} : Branching calls drops k → Branching calls drops (.var x T k)
  | assign {p r k} : Path p → Value calls drops r → Branching calls drops k →
      Branching calls drops (.assign p r k)
  | unpack {p k} : Path p → Branching calls drops k → Branching calls drops (.unpack p k)
  | pack {p k} : Path p → Branching calls drops k → Branching calls drops (.pack p [] k)
  | endE {x k} : Branching calls drops k → Branching calls drops (.endE x k)

example : Branching [] [] (.join "j" [] [] (.ret (.const .unit) [])
    (.case (.copy (.loc "flag")) "choice"
      [("true",none,.jump "j" []),("false",none,.jump "j" [])])) :=
  .join (.line (by trivial)) (.choose .jump .jump)

def header : Shared.Header := {params := [("flag",.val,.bool),("b",.val,.record "Box")]}
def envW : Shared.World := {w with functions := ("probe",header)::w.functions}
def check (h : Shared.Header) (src : S) :=
  let K := logicFor envW
  checkFn K (Shared.declarations K envW) (oracle envW) (h.sig K) src

def caller (flag : Bool) (extra : List Bool := []) : S :=
  let call : S := .var "u" unitT (.assign (.loc "u")
    (.call {callee := .fn "probe"} ([.val (.const (.bool flag)),.val (.move b)] ++
      extra.map fun v => .val (.const (.bool v))) [] [] [])
    (.endE "u" (.ret (.const .unit) [])))
  .var "g" (nt "Guard") (.assign g (.struct (nt "Guard") [] [])
    (.var "e" (nt "Empty") (.assign e (.struct (nt "Empty") [] [])
      (.var "b" (nt "Box") (.assign b
        (.struct (nt "Box") [("child",.move g),("e",.move e)] []) call)))))

/-- Execution failures are distinct from model gaps and timeouts. Only
an ownership fault can witness a seeded mistake. -/
def run (env : Lean.Environment) (flag : Bool) (src : S)
    (h : Shared.Header := header) (extra : List Bool := []) (iterations : Option Nat := some 0) :
    Except String (Option Fault) := do
  let entry::rest ← routines (caller flag extra) | throw "no caller"
  let probe : Routine := ⟨"probe",h,src,← Input.body 99 src⟩
  let program := Straight.runtime env rs (probe::entry::rest)
  let mut m : Machine := {pc := .exec entry.code}
  let mut continues := 0
  let mut breaks := 0
  for _ in [:(if iterations.isSome then 200 else 2000)] do
    match m.pc with
    | .exec (.continue ..) => continues := continues + 1
    | .exec (.break ..) => breaks := breaks + 1
    | _ => pure ()
    match (advance program).run m with
    | .ok (none,next) => m := next
    | .ok (some v,last) =>
      unless v.ids.isEmpty && (dropped last).mergeSort == List.range last.nextId do
        throw "wrong drops"
      if let some iterations := iterations then
        unless continues + breaks == iterations && breaks == min 1 iterations do
          throw s!"expected {iterations} iterations, saw {continues} continues and {breaks} breaks"
      return none
    | .error (.fault f) => return some f.fault
    | .error (.gap g) => throw s!"gap {g.form}"
    | .error .abort => throw "abort"
  throw "step bound"

def branch (yes no : S) : S :=
  .case (.copy (.loc "flag")) "choice" [("true",none,yes),("false",none,no)]

inductive Bug where
  | clean | skipArrival | restoreField | loseLive | firstTwo
  deriving BEq, Repr

/-- A test copy of the outer join rule, specialized to an unlisted
join with no arguments. Both arms and the continuation still go through
the real checker. The clean copy must agree with checkFn on every case. -/
def joinRule (bug : Bug) (arms body : S) (h : Shared.Header := header) : M Term SortOf Unit := do
  let envW : Shared.World := {w with functions := ("probe",h)::w.functions}
  let K := logicFor envW
  let D := Shared.declarations K envW
  let O := oracle envW
  let sig := h.sig K
  let base := entryState K sig
  let params ← paramsHere K D O base [] []
  checkStmt K D O sig [("j",{listed := [],params,base})] base arms
  if bug == .skipArrival || bug == .firstTwo then
    let arrivals ← takeJumps "j"
    putJumps "j" (arrivals.take (if bug == .firstTwo then 2 else 1))
  let (unavailable,moved,shaped) ← takeDiffs K D "j" (some base)
  let target ← enters K D O base [] params unavailable moved shaped
  let next := match bug with
    | .restoreField =>
      match shaped.lookup "b" with
      | some (.opened fs ob) =>
        let bad := fs.map fun (f,T,c) =>
          (f,T,if f == "child" && c == .moved then .whole (K.var "b") else c)
        target.setContent "b" (.opened bad ob)
      | _ => target
    | .loseLive => target.setContent "b" .moved
    | _ => target
  checkStmt K D O sig [] next body

def done : S := .ret (.const .unit) []
def jump : S := .jump "j" []

/-- Each arm uses one short sequence from the straight-line alphabet.
Pair them independently, including arms returning before the join. -/
def phrases : List (List String) := [
  [], ["drop b"], ["unpack b"], ["unpack b","pack b"],
  ["unpack b","drop b.child"], ["unpack b","drop b.child","b.child=mk()"],
  ["unpack b","drop b.child","b.child=Guard{}","pack b"],
  ["unpack b","var g","g=b.child","drop g","end g"],
  ["unpack b","var g","g=b.child","take g","end g"],
  ["unpack b","var g","g=b.child","b.child=g","end g","pack b"],
  ["unpack b","drop b.child","b.child=mk()","pack b","drop b"]]

def tails : List (List String) := [
  [], ["drop b"], ["drop b.child"], ["end b"], ["pack b","drop b"],
  ["unpack b","drop b.child"], ["b.child=mk()","pack b","drop b"],
  ["b.child=Guard{}","drop b.child"], ["var g","g=b.child","take g","end g"]]

def emit (names : List String) (last : S) : Except String S := do
  let some ops := names.mapM (alphabet.lookup ·) | throw "unknown operation"
  return ops.foldr (fun op k => op k) last

def verify (env : Lean.Environment) (src : S) (label : String) : Except String Unit := do
  for flag in [false,true] do
    match run env flag src with
    | .ok none => pure ()
    | .ok (some f) => throw s!"{label}, flag={flag}: {repr f}"
    | .error e => throw s!"{label}, flag={flag}: {e}"

def accepts (bug : Bug) (arms body : S) := ((joinRule bug arms body).run' {}).isOk

def searchBranches (env : Lean.Environment) : Except String (Nat × Nat × List (Bug × String)) := do
  for (h,s) in [(entryH,caller true),(entryH,caller false),(takeH,takeSrc),(mkH,mkSrc)] do
    if let .error e := check h s then throw s!"caller or callee rejected: {e.rule} {e.detail}"
  let mut direct := 0
  let mut joined := 0
  let mut caught : List (Bug × String) := []
  for left in phrases do
    for right in phrases do
      let plain := branch (← emit left done) (← emit right done)
      if (check header plain).isOk then
        verify env plain s!"case {left} / {right}"
        direct := direct + 1
      for (mode,a,b) in [("jump/jump",jump,jump),("jump/return",jump,done),("return/jump",done,jump)] do
        let arms := branch (← emit left a) (← emit right b)
        for tail in tails do
          let body ← emit tail done
          let src := Stmt.join "j" [] [] body arms
          let ok := (check header src).isOk
          let label := s!"{mode}: {left} / {right} then {tail}"
          unless accepts .clean arms body == ok do throw s!"join copy disagrees: {label}"
          if ok then
            verify env src label
            joined := joined + 1
          else
            for bug in [Bug.skipArrival,.restoreField,.loseLive] do
              if !(caught.map Prod.fst).contains bug && accepts bug arms body then
                for flag in [false,true] do
                  if let some fault ← run env flag src then
                    match bug,fault with
                    | .restoreField,.doubleDrop | .skipArrival,.missingDrop _ | .loseLive,.missingDrop _ =>
                      caught := (bug,s!"{label}, flag={flag}: {repr fault}") :: caught
                      break
                    | _,_ => pure ()
  return (direct,joined,caught)

run_cmd do
  match searchBranches (← Lean.getEnv) with
  | .error e => throwError e
  | .ok (direct,joined,caught) =>
    unless direct == 25 && joined == 226 do
      throwError "unexpected accepted counts: case {direct}, join {joined}"
    unless caught.length == 3 do throwError "missed mutation, found {repr caught}"
    Lean.logInfo s!"{repr caught}"

end Reference.BranchSearch

import Reference.BranchSearch

/-! Generate branches inside joins in checker order. An absurd hole marks
a reachable frontier. Only a fully checked body counts towards coverage. -/
namespace Reference.NestedSearch
open Proverb.CoreSpec Kernel Reference.Shared.Sample Reference.Owned
open Reference.Straight Reference.Straight.Search
open Reference.BranchSearch (run caller joinRule emit jump done)

abbrev Ctx := S → S

def hdr : Shared.Header := {params := [("flag",.val,.bool),("b",.val,.record "Box"),("other",.val,.bool)]}
def W : Shared.World := {w with functions := ("probe",hdr)::w.functions}

def checked (h : Shared.Header) (x : S) :=
  let K := logicFor W
  checkFn K (Shared.declarations K W) (oracle W) (h.sig K) x

def hole : S := .absurd (.var "$x")
def fine (x : S) : Bool := match checked hdr x with | .ok _ => true | .error e => e.rule == "core.check.absurd"

inductive Opt | op (n : String) (f : S → S) | ret | jump (l : String) | branch (c : String) | join

def br (c h : String) (y n : S) : S := .case (.copy (.loc c)) h [("true",none,y),("false",none,n)]

structure Cnt where
  rng : StdGen
  fresh : Nat := 0
  br : Nat := 0
  jn : Nat := 0

/-- The normal budget permits joins and cases. The extra steps let
a branch finish pending operations when no jump or return is legal. -/
partial def gen (r : IO.Ref Cnt) (ctx : Ctx) (labs : List String) (budget extra : Nat) : IO (Option (S × String)) := do
  let stop := (if fine (ctx done) then [Opt.ret] else []) ++
    (labs.filter fun l => fine (ctx (.jump l []))).map .jump
  let ops := if budget + extra == 0 then [] else
    (alphabet.filter fun (_,f) => fine (ctx (f hole))).map fun (n,f) => Opt.op n f
  let s ← r.get
  let big := if budget == 0 || s.br ≥ 5 || !fine (ctx hole) then [] else
    [Opt.branch "flag",.branch "other",.branch "flag"] ++ (if s.jn < 4 then [.join,.join,.join] else [])
  let pool := if budget == 0 && !stop.isEmpty then stop else ops ++ stop ++ big
  if pool.isEmpty then return none
  let (i,rng) := randNat s.rng 0 (pool.length-1)
  let s := {s with rng}
  r.set s
  let some o := pool[i]? | return none
  let (bu,ex) := if budget == 0 then (0,extra-1) else (budget-1,extra)
  match o with
  | .ret => return some (done,"ret")
  | .jump l => return some (.jump l [],"jump " ++ l)
  | .op n f => do
    let some (k,t) ← gen r (ctx ∘ f) labs bu ex | return none
    return some (f k,n ++ "; " ++ t)
  | .branch c => do
    let h := s!"h{s.fresh}"
    r.set {s with fresh := s.fresh+1, br := s.br+1}
    let some (y,ty) ← gen r (fun x => ctx (br c h x hole)) labs (bu/2) ex | return none
    let some (n,tn) ← gen r (fun x => ctx (br c h y x)) labs (bu/2) ex | return none
    return some (br c h y n,"if " ++ c ++ " {" ++ ty ++ "} else {" ++ tn ++ "}")
  | .join => do
    let j := s!"j{s.fresh}"
    r.set {s with fresh := s.fresh+1, jn := s.jn+1}
    let some (a,ta) ← gen r (fun x => ctx (.join j [] [] hole x)) (j::labs) bu ex | return none
    let some (k,tk) ← gen r (fun x => ctx (.join j [] [] x a)) labs (bu/2) ex | return none
    return some (.join j [] [] k a,"join " ++ j ++ " {" ++ ta ++ "} then {" ++ tk ++ "}")

def search (env : Lean.Environment) (tries seed : Nat) : IO (Nat × Nat × Nat) := do
  for p in [false,true] do
    for q in [false,true] do
      unless (checked entryH (caller p [q])).isOk do throw (IO.userError "rejected caller")
  let mut rng := mkStdGen seed
  let mut joins := 0
  let mut multi := 0
  let mut seen : Std.HashSet String := {}
  for _ in [:tries] do
    let r ← IO.mkRef ({rng} : Cnt)
    let result ← gen r id [] 14 8
    let c ← r.get
    rng := c.rng
    let some (x,t) := result | continue
    if !(checked hdr x).isOk || seen.contains t then continue
    seen := seen.insert t
    if c.jn > 0 && c.br > 0 then joins := joins+1
    if c.jn > 1 && c.br > 1 then multi := multi+1
    for p in [false,true] do
      for q in [false,true] do
        match run env p x hdr [q] with
        | .ok none => pure ()
        | failure => throw (IO.userError s!"{p}/{q}: {repr failure} in {t}")
  return (seen.size,joins,multi)

/-- An outer join receives three jumps. Each arm can be the only one
that drops b, regardless of the order used to collect arrivals. -/
def thirdJump (env : Lean.Environment) : Except String String := do
  for i in [:3] do
    let arm (k : Nat) := emit (if k == i then ["drop b"] else []) jump
    let arms := br "flag" "a" (← arm 0) (br "other" "b1" (← arm 1) (← arm 2))
    let tail ← emit ["drop b"] done
    let src := Stmt.join "j" [] [] tail arms
    let passes bug := ((joinRule bug arms tail hdr).run' {}).isOk
    if (checked hdr src).isOk || passes .clean then throw "expected rejection of inconsistent jumps"
    if passes .firstTwo then
      for p in [false,true] do
        for q in [false,true] do
          if let some .doubleDrop ← run env p src hdr [q] then
            return s!"firstTwo: drop in arm {i}, {p}/{q}: doubleDrop"
  throw "missed third jump"

end Reference.NestedSearch

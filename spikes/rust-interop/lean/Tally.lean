import Bridge
import SurveyData
open Bridge Survey

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l.lookup k with
  | some c => (k, c + 1) :: l.filter (·.1 ≠ k)
  | none => (k, 1) :: l

def tally (label : String) (caps : Caps) (top : Nat := 0) : IO Unit := do
  let E' := { E with caps := caps }
  let mut ok := 0
  let mut reasons : List (String × Nat) := []
  for (x : Row) in rows do
    match mapFn E' 400 (x.kind.endsWith " unsafe") false x.info x.ps x.ret with
    | .ok _ => ok := ok + 1
    | .error e =>
      reasons := bump reasons e.kind
  IO.println s!"{label}: {ok}/{rows.length} cross ({ok * 100 / rows.length}%)"
  if top > 0 then
    for (k, c) in ((reasons.toArray.qsort (fun a b => a.2 > b.2)).toList.take top) do
      IO.println s!"    {c}\t{k}"

def crates (caps : Caps) : IO Unit := do
  let E' := { E with caps := caps }
  let mut per : List (String × Nat × Nat) := []
  for (x : Row) in rows do
    let c := x.crate_
    let good := match mapFn E' 400 (x.kind.endsWith " unsafe") false x.info x.ps x.ret with | .ok _ => 1 | .error _ => 0
    per := match per.lookup c with
      | some (a, b) => (c, a + good, b + 1) :: per.filter (·.1 ≠ c)
      | none => (c, good, 1) :: per
  for (c, a, b) in per.reverse do IO.println s!"    {c}: {a}/{b} ({a * 100 / b}%)"

#eval do
  tally "baseline rules (+ U128/I128)" {} 12
  crates {}
  tally "+ L lifetimes (Ref<k, T>)" { lifetimes := true }
  tally "+ G generics (ToRust/FromRust)" { toRust := true }
  tally "+ G + N7 closures" { toRust := true, closures := true }
  tally "+ L + G + N7" { lifetimes := true, toRust := true, closures := true }
  tally "+ N2 never" { never := true }
  tally "+ N8 inline slices" { inlineSlices := true }
  tally "+ N9 copied slices" { copySlices := true }
  tally "+ N10 mut str" { mutStr := true }
  tally "+ L + S statics" { lifetimes := true, statics := true }
  tally "all assumptions" Caps.all 15
  crates Caps.all

#eval do
  IO.println "ablation (all assumptions except one):"
  tally "  - L lifetimes" { Caps.all with lifetimes := false }
  tally "  - G generics" { Caps.all with toRust := false }
  tally "  - N7 closures" { Caps.all with closures := false }
  tally "  - N2 never" { Caps.all with never := false }
  tally "  - N8 inline slices" { Caps.all with inlineSlices := false }
  tally "  - N9 copied slices" { Caps.all with copySlices := false }
  tally "  - N10 mut str" { Caps.all with mutStr := false }
  tally "  - S statics" { Caps.all with statics := false }
  tally "  - W wide lengths" { Caps.all with wideLen := false }
  tally "  - W and N9" { Caps.all with wideLen := false, copySlices := false }

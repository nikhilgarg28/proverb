import Bridge
import SurveyData
open Bridge Survey

def bump (l : List (String × Nat × List String)) (k : String) (ex : String) : List (String × Nat × List String) :=
  match l.lookup k with
  | some (c, xs) => (k, c + 1, if xs.length < 4 then xs ++ [ex] else xs) :: l.filter (·.1 ≠ k)
  | none => (k, 1, [ex]) :: l

def pct (a b : Nat) : String := if b = 0 then "-" else s!"{a * 1000 / b / 10}.{a * 1000 / b % 10}%"

def ffi : List String := ["libc", "linux_raw_sys", "windows_sys", "rustix"]

def summary (label : String) (caps : Caps) (top : Nat) (skipFfi := false) : IO Unit := do
  let E' := { E with caps := caps }
  let mut perKind : List (String × Nat × Nat) := []
  let mut reasons : List (String × Nat × List String) := []
  let mut ok := 0
  let mut tot := 0
  for (x : Row) in rows do
    let c := x.crate_
    let f := x.name
    let k := x.kind
    if skipFfi && ffi.contains c then continue
    tot := tot + 1
    let good := match mapFn E' 400 (k.endsWith " unsafe") false x.info x.ps x.ret with
      | .ok _ => true
      | .error _ => false
    if good then ok := ok + 1
    let kk := (k.splitOn " unsafe").headD k
    perKind := match perKind.lookup kk with
      | some (a, b) => (kk, a + (if good then 1 else 0), b + 1) :: perKind.filter (·.1 ≠ kk)
      | none => (kk, (if good then 1 else 0), 1) :: perKind
    match mapFn E' 400 (k.endsWith " unsafe") false x.info x.ps x.ret with
    | .error e => reasons := bump reasons e.kind s!"{c}::{f}"
    | .ok _ => pure ()
  IO.println s!"{label}: {ok}/{tot} cross ({pct ok tot})"
  for (k, a, b) in perKind.reverse do IO.println s!"    {k}: {a}/{b} ({pct a b})"
  if top > 0 then
    IO.println "  refusals:"
    for (k, c, xs) in ((reasons.toArray.qsort (fun a b => a.2.1 > b.2.1)).toList.take top) do
      IO.println s!"    {c}\t{k.take 120}\t  e.g. {xs}"

def perCrate (caps : Caps) : IO Unit := do
  let E' := { E with caps := caps }
  let mut per : List (String × Nat × Nat) := []
  for (x : Row) in rows do
    let c := x.crate_
    let k := x.kind
    let good := match mapFn E' 400 (k.endsWith " unsafe") false x.info x.ps x.ret with | .ok _ => 1 | .error _ => 0
    per := match per.lookup c with
      | some (a, b) => (c, a + good, b + 1) :: per.filter (·.1 ≠ c)
      | none => (c, good, 1) :: per
  let sorted := per.toArray.qsort (fun x y => x.2.1 * y.2.2 < y.2.1 * x.2.2)
  IO.println "  per crate, worst first (all assumptions):"
  for (c, a, b) in sorted.toList.take 30 do IO.println s!"    {c}: {a}/{b} ({pct a b})"
  let full := sorted.toList.filter (fun x => x.2.1 = x.2.2)
  IO.println s!"  crates at 100%: {full.length} of {sorted.size}"

def traits (caps : Caps) : IO Unit := do
  let E' := { E with caps := caps }
  let mut vt := 0
  let mut ok := 0
  let mut reasons : List (String × Nat × List String) := []
  let mut sealed := 0
  for ((c, nm, tid, sl) : String × String × Nat × Bool) in traitRows do
    if sl then sealed := sealed + 1; continue
    match E'.trait tid with
    | none => reasons := bump reasons "not surveyed" s!"{c}::{nm}"
    | some T =>
      match traitFor E' 4000 tid >>= fun (n', ms) => mapMethods E' 4000 .toProverb true n' ms with
      | .ok _ => vt := vt + 1
      | .error _ => pure ()
      match implementable E' 4000 tid with
      | .ok _ => ok := ok + 1
      | .error e => reasons := bump reasons e.kind s!"{c}::{nm}"
  IO.println s!"traits a Proverb type could implement: {ok}/{traitRows.length - sealed} not sealed ({sealed} sealed; {vt} as vtables by methods alone)"
  for (k, c, xs) in ((reasons.toArray.qsort (fun a b => a.2.1 > b.2.1)).toList.take 12) do
    IO.println s!"    {c}\t{k.take 120}\t  e.g. {xs}"

#eval do
  summary "baseline" {} 0
  summary "all assumptions" Caps.all 25
  summary "all assumptions, without FFI-binding crates (libc, linux-raw-sys, windows-sys, rustix)" Caps.all 25 true
  perCrate Caps.all
  traits Caps.all
  let ms := macroRows.filter (fun (x : String × Nat) => x.2 > 0)
  let total := (macroRows.map (fun (x : String × Nat) => x.2)).foldl (· + ·) 0
  IO.println s!"exported macros: {total} in {ms.length} crates: {ms}"

#eval do
  IO.println "ablation on the top 100 (all assumptions except):"
  summary "  - W wide lengths" { Caps.all with wideLen := false } 0
  summary "  - N9 copied slices" { Caps.all with copySlices := false } 0
  summary "  - W and N9" { Caps.all with wideLen := false, copySlices := false } 0
  summary "  - L lifetimes" { Caps.all with lifetimes := false } 0
  summary "  - G generics" { Caps.all with toRust := false } 0
  summary "  - N7 closures" { Caps.all with closures := false } 0
  summary "  - S statics" { Caps.all with statics := false } 0
  summary "  - D trait values" { Caps.all with anyValues := false } 0

/-- Per crate: does every public function cross, can Proverb implement every
trait outsiders may implement, and does the crate export macros? -/
def portable (label : String) (caps : Caps) (contracts : Bool) : IO Unit := do
  let E' := { E with caps := caps }
  let crates := (rows.map (·.crate_) ++ traitRows.map (·.1) ++ macroRows.map (·.1)).eraseDups
  let mut fnOk := 0
  let mut allOk := 0
  let mut noMacro := 0
  let mut macroOnly := 0
  let mut blocked : List (String × String) := []
  for c in crates do
    let rs := rows.filter (·.crate_ == c)
    let ts := traitRows.filter (fun x => x.1 == c && !x.2.2.2)
    let ms := ((macroRows.lookup c).getD 0)
    if rs.isEmpty && ts.isEmpty then
      macroOnly := macroOnly + 1
      continue
    let badFn := rs.filter (fun x =>
      match mapFn E' 400 (x.kind.endsWith " unsafe") contracts x.info x.ps x.ret with | .ok _ => false | .error _ => true)
    let badTr := ts.filter (fun ((_, _, tid, _) : String × String × Nat × Bool) =>
      match implementable E' 4000 tid with | .ok _ => false | .error _ => true)
    if badFn.isEmpty then fnOk := fnOk + 1
    if badFn.isEmpty && badTr.isEmpty then
      allOk := allOk + 1
      if ms == 0 then noMacro := noMacro + 1
    else
      blocked := (c, s!"{badFn.length} fns, {badTr.length} traits") :: blocked
  IO.println s!"{label}: of {crates.length} crates ({macroOnly} export only macros):"
  IO.println s!"    every function crosses: {fnOk}"
  IO.println s!"    every function and every implementable-by-outsiders trait: {allOk} ({noMacro} of them export no macros)"
  IO.println s!"    blocked: {blocked.reverse}"

#eval do
  IO.println ""
  portable "baseline" {} false
  portable "all rules, unsafe fns refused" Caps.all false
  portable "all rules, every unsafe fn given a contract" Caps.all true

#eval do
  IO.println ""
  portable "all rules except trait values, unsafe fns refused" { Caps.all with anyValues := false } false

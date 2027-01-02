import Proverb.SpareValues
open Proverb.SpareValues
def words (s : String) : List String := (s.splitOn " ").filter (· != "")
def showL (l : Layout) : String :=
  let s := match l.spare with | some s => s!"{s.start} {s.bytes} {s.first} {s.count}" | none => "0 0 0 0"
  s!"{l.size} {l.align} {if l.never then 1 else 0} {s}"
def start : Array Layout := #[bool, char, .scalar 1, .scalar 2, .scalar 4, .scalar 8, .scalar 16, pointer 8, slice 8, {}, never]
def main : IO Unit := do
  let mut pool := start
  let mut (n, bad) := (0, 0)
  for line in (← IO.FS.readFile "/private/tmp/claude-502/s/925039670424/scratchpad/ord/cases.txt").splitOn "\n" do
    if line == "" then continue
    if line == "-" then pool := start; continue
    let [what, want, at_] := line.splitOn "\t" | throw (IO.userError line)
    let kind :: groups := what.splitOn ";" | throw (IO.userError line)
    let p := pool
    let groups := groups.map fun g => (words g).map fun i => p[i.toNat!]!
    let least := (words kind)[1]!.toNat!
    let (l, offs) := match (words kind)[0]! with
      | "s" => (product groups.head! least, [(place groups.head! (least := least)).2])
      | "c" => (fixed groups.head! least, [(asDeclared groups.head! least).2])
      | _ => let e := enum (· / 8) groups; (e.layout, e.fields)
    let offs := " ; ".intercalate (offs.map fun v => " ".intercalate (v.map toString))
    n := n + 1
    if showL l != want || offs != at_ then
      bad := bad + 1
      if bad < 6 then IO.println s!"{line}\n  {showL l} | {offs}"
    pool := pool.push l
  IO.println s!"{n} types, {bad} differ"

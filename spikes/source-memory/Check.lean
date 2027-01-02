import Std
/- Run from spikes/source-memory. All generated object files stay in a temporary directory. -/
open System

def deps := ["IMM", "Laws", "Serial", "Lower", "Dependency"]
def modules := ["Meaning", "Gate", "Safety", "Examples", "Events", "Replay", "Lost", "Controls", "Audit"]

def build (work dir : FilePath) (args : Array String) (expected : Option String := none) :
    IO Unit := do
  let r ← IO.Process.output {
    cmd := "lean", cwd := some dir,
    args := #["-DwarningAsError=true"] ++ args, env := #[("LEAN_PATH",some work.toString)]}
  let report := r.stdout ++ r.stderr
  if let some marker := expected then
    unless r.exitCode != 0 && report.contains marker do
      throw (IO.userError s!"Mutation should fail at {marker}\n{report.take 1800}")
  else
    if r.exitCode != 0 then throw (IO.userError report)
    IO.print report

-- Re-run the very same rejection examples on altered definitions in isolation.
def mutations (work here : FilePath) : IO Unit := do
  let gate ← IO.FS.readFile (here / "Gate.lean")
  let tests ← IO.FS.readFile (here / "Controls.lean")
  let pre := (gate.splitOn "theorem unchanged").head!
  let cases := (tests.splitOn "-- Untrusted tests").getLast!.splitOn "example :"
  let input := pre ++ "def halfA : Wallet := fun _ => .half .atomic\n" ++
    String.join (cases.tail.map fun e => "example :" ++ e)
  let file := work / "Mutation.lean"
  IO.FS.writeFile file input
  build work work #["Mutation.lean"]
  for (old,newVal,marker) in [
      ("| .half c => if op.shared","| .half c => if true","Op.store 3"),
      ("| .atomic => atomicResult","| .dead | .atomic => atomicResult","Cell.dead"),
      ("| .acquire => good == .acquire","| .acquire => true || good == .acquire","Op.cas"),
      ("if p.byteOffset != 0","if false","byteOffset := 4")] do
    let mutant := input.replace old newVal
    if mutant == input then throw (IO.userError s!"missing mutation site {old}")
    IO.FS.writeFile file mutant
    build work work #["Mutation.lean"] (some marker)
    IO.println s!"Detected mutation in Gate: {old} -> {newVal}"

def main (args : List String) : IO Unit := do
  let here ← IO.currentDir
  let base := here / ".." / ".." / "lean"
  unless ← (base / "Proverb/Ledger.lean").pathExists do
    throw (IO.userError "Run from spikes/source-memory. Expected ../../lean/Proverb/Ledger.lean.")
  let tool ← IO.Process.output {cmd := "lean",args := #["--version"]}
  IO.print tool.stdout
  IO.FS.withTempDir fun work => do
    IO.FS.createDirAll (work / "Proverb")
    awaitBuildLedger work base
    for name in deps do
      IO.println s!"Checking IMM dependency {name}"
      build work (here / ".." / "imm") #["-o",(work / (name ++ ".olean")).toString,name ++ ".lean"]
    for name in modules do
      IO.println s!"Checking {name}"
      build work here #["-o",(work / (name ++ ".olean")).toString,name ++ ".lean"]
    mutations work here
    if let [out] := args then
      build work here #["--run","Validate.lean",out]
    else if args.isEmpty then
      IO.println "Lean-only run. Supply a destination directory to run LLVM and GenMC."
    else throw (IO.userError "Expected zero arguments or a single output directory.")
    IO.println "All requested checks passed."
where
  awaitBuildLedger (w base : FilePath) :=
    build w base #["-o",(w / "Proverb/Ledger.olean").toString,"Proverb/Ledger.lean"]

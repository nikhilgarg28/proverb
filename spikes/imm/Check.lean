import Std
/- Run from spikes/imm. All generated object files stay in a temporary directory. -/
open System

def modules := ["IMM","Laws","Serial","Lower","Dependency","Program","Corp","Heap","Runtime",
  "Integration","Custody","LLVM","Negative","Audit"]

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

def mutations (work here : FilePath) : IO Unit := do
  for (name,old,newVal,marker) in [
      ("Program","casdep := cmp","casdep := cmp.take 0","decide"),
      ("Program","addr := a.deps","addr := a.deps.take 0","decide"),
      ("Program","ctrl := s.control","ctrl := s.control.take 0","decide"),
      ("LLVM","| .load l => [.load l result.toNat]","| .load l => [.load (l+1) result.toNat]","is not definitionally equal"),
      ("Runtime","(some (.retired,slot))","(some (.finished,slot))","unique (joinJob")] do
    let source ← IO.FS.readFile (here / (name ++ ".lean"))
    let mutant := source.replace old newVal
    if mutant == source then throw (IO.userError s!"missing mutation site {old}")
    IO.FS.writeFile (work / "Mutation.lean") mutant
    awaitBuild work marker
    IO.println s!"Detected mutation in {name}: {old} -> {newVal}"
where
  awaitBuild w m := build w w #["Mutation.lean"] (some m)

def main (args : List String) : IO Unit := do
  let here ← IO.currentDir
  let base := here / ".." / ".." / "lean"
  unless ← (base / "Proverb/Ledger.lean").pathExists do
    throw (IO.userError "Run from spikes/imm. Expected ../../lean/Proverb/Ledger.lean.")
  let tool ← IO.Process.output {cmd := "lean",args := #["--version"]}
  IO.print tool.stdout
  IO.FS.withTempDir fun work => do
    IO.FS.createDirAll (work / "Proverb")
    awaitBuildLedger work base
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

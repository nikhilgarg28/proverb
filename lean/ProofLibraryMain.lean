import Proverb.ProofLibrary
open Lean Proverb.ProofLibrary

/-- `proof-library <terms> <declarations>`: a library's logical declarations
as `cargo xtask diff-library` writes them, checked by Lean's kernel. -/
def main (args : List String) : IO UInt32 := do
  let [terms, declarations] := args
    | IO.eprintln "usage: proof-library <terms> <declarations>"; return 2
  initSearchPath (← findSysroot)
  let initial ← importModules #[{module := `Init}] {}
  let bytes ← IO.FS.readBinFile terms
  let text ← IO.FS.readFile declarations
  let result := do
    let store ← Proverb.ProofKernel.Store.read bytes
    let library ← fromJson? (α := Library) (← Json.parse text)
    check initial store library
    return library
  match result with
  | .ok l =>
    IO.println s!"Lean's kernel accepts {l.definitions.length} definitions and \
      {l.inductives.length} inductive types, \
      {l.judgements.size} judgements ({l.unfinished.length} declarations unfinished), and refuses {l.wrong.length} wrong definitions"
    unless l.programs.isEmpty do
      let sum (f : Program → Nat) := l.programs.foldl (· + f ·) 0
      IO.println s!"After them it accepts {l.programs.size} programs, with \
        {sum (·.definitions.length)} definitions and {sum (·.inductives.length)} inductive types \
        of their own and {sum (·.judgements.size)} judgements"
    return 0
  | .error e =>
    IO.eprintln s!"Lean's kernel: {e}"
    return 1

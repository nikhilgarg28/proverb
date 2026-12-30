import Proverb.CoreSpec.Export
import Proverb.ProofLibrary

/-! The shipped standard library carries stand-ins for erased proofs.
Replay the full proof export before checking bodies that use those declarations.
This trial runs the executable `checkFn`; its soundness against `CoreStage.Valid` is unproved. -/

open Lean Proverb.CoreSpec.Kernel

structure CompilerBody where
  fixture : String
  name : String
  program : Exported
  deriving FromJson

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error why => throw (IO.userError s!"{path}: {why}")

def readAs (α : Type) [FromJson α] (path : System.FilePath) : IO α := do
  match fromJson? (← readJson path) with
  | .ok value => pure value
  | .error why => throw (IO.userError s!"{path}: {why}")

def main (args : List String) : IO UInt32 := do
  let [library, terms, proofs, bodies, output] := args |
    IO.eprintln "usage: SharedCompilerBodiesMain <library.json> <library.terms> <library.proof.json> <bodies.json> <output.json>"
    return 2
  let prelude ← readAs Exported library
  let candidates ← readAs (Array CompilerBody) bodies
  let env ← Proverb.ProofKernel.initial
  let proofDecls ← readAs Proverb.ProofLibrary.Declarations proofs
  unless (proofDecls.definitions.map (·.name)) == (prelude.definitions.map (·.name)) &&
      (proofDecls.inductives.map (·.name)) == (prelude.inductives.map (·.name)) &&
      proofDecls.reserved == prelude.reserved do
    throw (IO.userError "the proof export and the structural prefix have different declarations")
  let .ok store := Proverb.ProofKernel.Store.read (← IO.FS.readBinFile terms) |
    throw (IO.userError "invalid library term store")
  let admitted := do
    let initial ← Proverb.ProofKernel.Admitted.start env
    return ((← (Proverb.ProofLibrary.admit store initial proofDecls).run {}).1)
  let A ← match admitted with
    | .ok A => pure A
    | .error why => throw (IO.userError why)
  IO.println "Checking compiler bodies with the full standard-library proof export."
  let sharedDefs := prelude.definitions.foldl (init := ({} : Std.HashSet String)) (fun names d => names.insert d.name)
  let sharedInds := prelude.inductives.foldl (init := ({} : Std.HashSet String)) (fun names i => names.insert i.name)
  let preceding := prelude.definitions.map fun (d : Proverb.ProofKernel.Definition) => d.name
  let reports := candidates.map fun c =>
    let linked := { c.program.after prelude with
      pointerWidth? := c.program.pointerWidth? <|> prelude.pointerWidth?
      bound := prelude.bound ++ c.program.bound }
    -- Portable compiler output omits derived declarations for snapshots.
    let (verdict, detail) := match (linked.program env).prepareTypes with
      | .error why => ("unavailable", toString why)
      | .ok p =>
        let ds := p.definitions.filter (fun (d : Proverb.ProofKernel.Definition) => !sharedDefs.contains d.name)
        let is := p.inductives.filter (fun (i : Proverb.ProofKernel.Inductive) => !sharedInds.contains i.name)
        match A.extend is ds p.reserved preceding with
        | .error (name, why) => ("unavailable", s!"{name}: {why}")
        | .ok C => match p.fns.lookup c.name, p.bodies.lookup c.name with
          | some sig, some body => match checkFn {p with proofContext := some C} sig body with
            | .ok _ => ("accept", "")
            | .error why => ("reject", toString why)
          | _, _ => ("unavailable", "missing compiler signature or body")
    Json.mkObj [("fixture",toJson c.fixture),("name",toJson c.name),
      ("kernel",toJson verdict),("detail",toJson detail)]
  IO.FS.writeFile output (toJson reports).compress
  return 0

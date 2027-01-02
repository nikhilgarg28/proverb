import Proverb.CoreSpec.Export
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.IRRun
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.CellLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (unit let_ usize p_ permission)
def u32l (n:Int) := GenericRunLitmus.int n 32 false
def showR (r : Run.Outcome) := match r with
        | .returned [.int v] => s!"{v}" | .returned _ => "returned other" | .stuck w => "stuck: " ++ w | _ => "other"
def go (n : String) (R : Program) : IO Unit := do
    let env ← Proverb.ProofKernel.initial
    let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
    match fixture base.exported n R with
    | .ok x => IO.FS.writeFile s!"/tmp/w10/rev1311/j/{n.map fun c => if c.isAlphanum then c else '-'}.json" ((Lean.toJson x).compress)
    | .error e => IO.println e
    match R.check with
    | .ok _ =>
      IO.println s!"{n}: ACCEPTED"
      IO.println ("  run " ++ showR (Run.run R "main"))
      for l in [Erase.link R, Erase.link R .alwaysShare] do
          IO.println ("  ir " ++ match l with | .ok ir => showR (IRRun.run ir) | .error e => "link: " ++ e.message)
    | .error e => IO.println s!"{n}: {e}"
def text : StaticDecl := { name := "LOG", ty := .str, init := .const (.str "hello"), shared := true }
def textSig : Sg := { logSig with ret := .places [(false, .str)] }
def holdL (a : List (Arg KTm KTy)) (s : S) : S := .holdCall "l" { callee := .fn "log" } a [] [] [] s
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P d sig body := sharedProgram base d sig body
  let add (Q : Program) (n : String) (g : Sg) (b : S) : Program := { Q with fns := (n,g) :: Q.fns, bodies := (n,b) :: Q.bodies }

  let rd : S := let_ "x" u32 (.use (.copy (.stat "LOG"))) <| .ret (.copy (loc "x")) []
  let free : Sg := { logSig with params := [] }
  let plain : StaticDecl := { name := "LOG", ty := u32, init := .const (.int 3 32 false false) }
  let Q := P logStatic free rd
  go "read plain, shared first" { Q with statics := Q.statics ++ [plain] }
  go "read plain, plain first" { Q with statics := plain :: Q.statics }
  let p2 : StaticDecl := { name := "LOG", ty := u32, init := .const (.int 4 32 false false) }
  go "two plain" { Q with statics := [plain, p2], fns := Q.fns.filter (·.1 != "log") }
  let lenSig : Sg := { params := [("s", .shr, .str)], ret := .owned u32 }
  let T := add (P text textSig (withRight <| atLog <| let_ "x" u32 (call "len" [] [.shr (loc "l")]) <| .release "l" [] <| endRight <| .ret (.copy (loc "x")) [])) "len" lenSig zero32
  let T' := add (P text textSig (let_ "x" u32 (call "len" [] [.shr (.stat "LOG")]) <| .ret (.copy (loc "x")) [])) "len" lenSig zero32
  let T' := { T' with statics := [{ text with shared := false }], fns := T'.fns.filter (·.1 != "log") }
  go "text shared, used" T
  go "text plain, used" T'

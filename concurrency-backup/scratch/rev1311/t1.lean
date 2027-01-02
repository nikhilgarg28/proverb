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
  -- text
  go "shared text held only" (P text textSig (withRight <| atLog <| .release "l" [] <| endRight zero32))
  let lenSig : Sg := { params := [("s", .shr, .str)], ret := .owned u32 }
  go "shared text passed" (add (P text textSig (withRight <| atLog <| let_ "x" u32 (call "len" [] [.shr (loc "l")]) <| .release "l" [] <| endRight <| .ret (.copy (loc "x")) [])) "len" lenSig zero32)
  -- string first byte via reborrow forwarder
  let fw : Sg := { params := [("r", .shr, permission)], ret := .places [(false, beside)] }
  let rd : S := withRight <| .holdCall "l" { callee := .fn "fw" } [.shr (loc "r")] [] [] [] <| let_ "t" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| endRight <| .ret (.copy (loc "t")) []
  go "forwarder" (add (P logStatic logSig rd) "fw" fw (holdL [.shr (loc "r")] (.retPlaces [loc "l"] [])))
  -- the place outlives its right
  go "right ends first" (P logStatic logSig (withRight <| atLog <| endRight <| let_ "t" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| .ret (.copy (loc "t")) []))
  -- no needs
  let free : Sg := { logSig with params := [] }
  go "no needs, twice" (P logStatic free (holdL [] <| .holdCall "m" {callee := .fn "log"} [] [] [] [] <| let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| let_ "x" u32 (.use (.copy (.field (loc "m") "tag"))) <| .release "m" [] <| .release "l" [] <| .ret (.copy (loc "x")) []))
  -- erased / cAbi / generic
  go "erased" (P logStatic { logSig with erased := true } zero32)
  go "cabi" (P logStatic { logSig with cAbi := true } zero32)
  go "typeparam" (P logStatic { logSig with typeParams := [{name := "T"}] } zero32)
  go "results" (P logStatic { logSig with results := 1 } zero32)
  go "needs by mut" (P logStatic { logSig with params := [("r", .mut, permission)] } zero32)
  -- called as a value
  go "plain call" (P logStatic free (let_ "x" beside (call "log" [] []) zero32))
  -- address of the held place
  go "static address of the held place" (P logStatic free (holdL [] <| let_ "x" (.static beside) (.use (.staticAddr (loc "l"))) <| .release "l" [] zero32))
  -- assign through
  go "assign tag" (P logStatic free (holdL [] <| .assign (.field (loc "l") "tag") (.use (u32l 3)) <| .release "l" [] zero32))
  -- another static with the address, both orders
  let holder : StaticDecl := { name := "H", ty := .static beside, init := .address "LOG" }
  let Q := P logStatic free zero32
  go "address in static" { Q with statics := holder :: Q.statics }
  go "address in static after" { Q with statics := Q.statics ++ [holder] }
  go "address in shared static" { Q with statics := { holder with shared := true } :: Q.statics }
  -- a plain and a shared static of one name
  let plain : StaticDecl := { name := "LOG", ty := u32, init := .const (.int 3 32 false false) }
  go "two of one name" { Q with statics := plain :: Q.statics }
  go "two of one name'" { Q with statics := Q.statics ++ [plain] }
  -- a cell in array, tuple, unions
  let arr : StaticDecl := { name := "LOG", ty := .array (content u32) (.lit 2), init := .repeated (.within "cell" (.fields [.const (.int 7 32 false false)])), shared := true }
  go "array" (P arr { free with ret := .places [(false, arr.ty)] } (holdL [] <| .release "l" [] zero32))
  let zs : StaticDecl := { name := "LOG", ty := content unit, init := .within "cell" (.fields [.const .unit]), shared := true }
  go "zero size" (P zs { free with ret := .places [(false, zs.ty)] } (holdL [] <| let_ "p" (.ptr unit) (call "cell_at" [unit] [.shr (loc "l")]) <| .release "l" [] zero32))
  let nested : StaticDecl := { name := "LOG", ty := content (content u32), init := .within "cell" (.fields [.fields [.const (.int 7 32 false false)]]), shared := true }
  go "cell in cell" (P nested { free with ret := .places [(false, nested.ty)] } (holdL [] <| .release "l" [] zero32))
  let perm : StaticDecl := { name := "LOG", ty := content permission, init := .within "cell" (.fields [.fields []]), shared := true }
  go "permission in cell" (P perm { free with ret := .places [(false, perm.ty)] } (holdL [] <| .release "l" [] zero32))
  let lin : StaticDecl := { name := "LOG", ty := content (ConstParamLitmus.held (.nat 1)), init := .within "cell" (.fields [.fields []]), shared := true }
  go "linear in cell" (P lin { free with ret := .places [(false, lin.ty)] } (holdL [] <| .release "l" [] zero32))
  let sub : StaticDecl := { logStatic with init := .fields [.const (.int 1 32 false false), .within "cell::x" (.fields [.const (.int 7 32 false false)])] }
  go "within a submodule" (P sub free zero32)
  go "within ''" (P { logStatic with init := .fields [.const (.int 1 32 false false), .within "cellx" (.fields [.const (.int 7 32 false false)])] } free zero32)
  -- through a trait member
  let Lt : TraitDecl := { name := "Lg", interface := .lam (.sort 1) boolTy, members := [("log", { params := [], ret := .places [(false, beside)] })] }
  let Li : Impl := { name := "lg_u8", ty := u8, trait := "Lg", witness := star, members := [("log", "log")] }
  let M (b : S) := let Q := P logStatic free b; { Q with traits := Q.traits ++ [Lt], impls := Q.impls ++ [Li] }
  let viaM (t : Ty) (e : Kernel.Ev) : S := .holdCall "l" { callee := .member "Lg" [t] "log", evidence := [e] } [] [] [] [] <| let_ "t" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| .ret (.copy (loc "t")) []
  go "member, known" (M (viaM u8 (.impl "lg_u8" [] [] [])))
  go "member, generic" (add (M (let_ "x" u32 (.call {callee := .fn "gen", types := [u8], evidence := [.impl "lg_u8" [] [] []]} [] [] [] []) <| .ret (.copy (loc "x")) [])) "gen" { typeParams := [{name := "X", bounds := ["Lg"]}], params := [], ret := .owned u32 } (viaM (.param "X") (.bound (.param "X") 0 [])))

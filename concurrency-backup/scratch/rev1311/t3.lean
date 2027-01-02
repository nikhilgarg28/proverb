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
    | .ok x => IO.FS.writeFile s!"/tmp/w10/rev1311/j3/{n.map fun c => if c.isAlphanum then c else '-'}.json" ((Lean.toJson x).compress)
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


  let free : Sg := { logSig with params := [] }
  let W (structs : List StructDecl) (enums : List EnumDecl) (d : StaticDecl) (b : S) (one : Option String := none) : Program :=
    let Q := P d { free with ret := .places [(false, d.ty)] } b
    { Q with structs := Q.structs ++ structs, enums := Q.enums ++ enums, oneThread := one <|> Q.oneThread }
  let seven : Datum := .within "cell" (.fields [.const (.int 7 32 false false)])
  let ot : StructDecl := { name := "OneThread", fields := [], phantom := true, plain := true, «sealed» := some "marker" }
  let lc : StructDecl := { name := "LocalCell", fields := [("c", content u32), ("t", .named "OneThread" [] [] [])], plain := true, «sealed» := some "marker" }
  let lcd : StaticDecl := { name := "LOG", ty := .named "LocalCell" [] [] [], init := .within "marker" (.fields [seven, .fields []]), shared := true }
  let L := W [ot, lc] [] lcd (holdL [] <| .release "l" [] zero32) (some "OneThread")
  IO.println s!"isSend LocalCell = {isSend L lcd.ty}"
  go "one thread" L
  let lg : StructDecl := { name := "WithId", fields := [("i", .logical (.ty (c "Nat")) .plain), ("c", content u32)], plain := true }
  go "id field" (W [lg] [] { name := "LOG", ty := .named "WithId" [] [] [], init := .fields [.const .unit, seven], shared := true } zero32)
  go "id field left out" (W [lg] [] { name := "LOG", ty := .named "WithId" [] [] [], init := .fields [seven], shared := true } zero32)
  let nt : StructDecl := { name := "IdOnly", fields := [("i", .logical (.ty (c "Nat")) .plain)], plain := true }
  go "logical struct in a cell" (W [nt] [] { name := "LOG", ty := content (.named "IdOnly" [] [] []), init := .within "cell" (.fields [.fields []]), shared := true } zero32)
  go "logical content" (W [] [] { name := "LOG", ty := content (.logical (.ty (c "False")) .plain), init := .within "cell" (.fields [.const .unit]), shared := true } zero32)
  go "uninhabited content" (W [] [] { name := "LOG", ty := content .never, init := .within "cell" (.fields [.const .unit]), shared := true } zero32)
  let en : EnumDecl := { name := "En", variants := [("N", []), ("C", [content u32, u32])], plain := true }
  let ent : Ty := .named "En" [] [] []
  let ed (d : Datum) : StaticDecl := { name := "LOG", ty := ent, init := d, shared := true }
  go "enum" (W [] [en] (ed (.variant "C" [seven, .const (.int 5 32 false false)])) (holdL [] <| .release "l" [] zero32))
  go "enum with too few parts" (W [] [en] (ed (.variant "C" [seven])) zero32)
  go "cell data as variant" (W [] [en] { name := "LOG", ty := content u32, init := .within "cell" (.variant "x" [.const (.int 7 32 false false)]), shared := true } zero32)
  go "cell data as bare const" (W [] [en] { name := "LOG", ty := content u32, init := .within "cell" (.const (.int 7 32 false false)), shared := true } zero32)
  go "cell data of other type" (W [] [en] { name := "LOG", ty := content u32, init := .within "cell" (.fields [.const (.int 7 8 false false)]), shared := true } zero32)
  go "cell data out of range" (W [] [en] { name := "LOG", ty := content u32, init := .within "cell" (.fields [.const (.int 4294967296 32 false false)]), shared := true } zero32)
  let num : StaticDecl := { name := "N", ty := u32, init := .const (.int 7 32 false false) }
  let ad := W [] [] { name := "LOG", ty := content (.static u32), init := .within "cell" (.fields [.address "N"]), shared := true } (holdL [] <| let_ "r" permission (.struct permission [] []) <| .holdCall "h" { callee := .fn "get", types := [.static u32] } [.shr (loc "l"), .shr (loc "r")] [] [] [] <| let_ "x" (.static u32) (.use (.copy (loc "h"))) <| .release "h" [] <| .release "l" [] <| endRight zero32)
  go "address in cell" { ad with statics := ad.statics ++ [num] }
  go "itself" (W [] [] { name := "LOG", ty := content (.static u32), init := .within "cell" (.fields [.address "LOG"]), shared := true } zero32)
  go "no cells in a plain static" (let Q := P { name := "LOG", ty := .array (content u32) (.lit 0), init := .array [] } free zero32; { Q with fns := Q.fns.filter (·.1 != "log") })
  go "shared of plain u32" (W [] [] { num with name := "LOG", shared := true } (holdL [] <| let_ "x" u32 (.use (.copy (loc "l"))) <| .release "l" [] <| .ret (.copy (loc "x")) []))
  let two (k : S → S) (goal pf : KTm) : S := holdL [] <| let_ "x" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| holdL [] <| let_ "y" u32 (.use (.copy (.field (loc "l") "tag"))) <| .release "l" [] <| .letE "h" (.ty goal) pf <| k zero32
  let N := c "Nat"
  let val (x : String) := (v x)
  let U := image L u32
  go "one call, tag is itself" (W [] [] logStatic (two id (eq U (val "x") (val "x")) (apps (c "Eq.refl" [1]) [U, v "x"])))
  go "two calls agree" (W [] [] logStatic (two id (eq U (val "x") (val "y")) (apps (c "Eq.refl" [1]) [U, v "x"])))
  let _ := N

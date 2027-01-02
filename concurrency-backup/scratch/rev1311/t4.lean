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


  let B := P logStatic free zero32
  let mo (t : KTm) : KTm := match intModel 32 false "q" with | .app f _ => .app f t | x => x
  let U := c "Nat"
  let same : Sg := { params := [("a", .val, u32), ("b", .val, u32)], needs := [{ name := "h", ty := .ty (eq U (mo (v "a")) (mo (v "b"))) }], ret := .owned u32 }
  let cs (pf : KTm) (a b : Operand KTm KTy) (k : S) : S := let_ "z" u32 (.call { callee := .fn "same", types := [] } [.val a, .val b] [.term pf] [] []) k
  let h2 (x : String) (k : S) : S := .holdCall x { callee := .fn "log" } [] [] [] [] k
  let tg (x : String) : Operand KTm KTy := .copy (.field (loc x) "tag")
  let fl (x : String) : KTm := mo (.field (v x) "tag")
  let rf (t : KTm) : KTm := apps (c "Eq.refl" [1]) [U, t]
  let T2 (d : StaticDecl) (a b : Operand KTm KTy) (pf : KTm) := add (P d free (h2 "l" <| h2 "m" <| cs pf a b <| .release "m" [] <| .release "l" [] zero32)) "same" same zero32
  go "one place" (T2 logStatic (tg "l") (tg "l") (rf (fl "l")))
  go "two places" (T2 logStatic (tg "l") (tg "m") (rf (fl "l")))
  go "its value 1" (T2 logStatic (tg "l") (u32l 1) (rf (fl "l")))
  go "its value 1'" (T2 logStatic (tg "l") (u32l 1) (rf (.nat 1)))
  let lp : S := h2 "l" <| let_ "a" u32 (.use (tg "l")) <| let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| cs (rf (fl "l")) (.copy (loc "a")) (tg "l") <| .release "l" [] zero32
  go "tag over a write to the cell" (add (P logStatic free lp) "same" same zero32)
  go "False from the place" (T2 logStatic (tg "l") (tg "m") (v "l"))
  go "tag over a write, as u32 const" (T2 logStatic (u32l 1) (u32l 1) (rf (.nat 1)))
  for (n, a, b) in [("auto one place", "l", "l"), ("auto two places", "l", "m")] do
    let Q := T2 logStatic (tg a) (tg b) (rf (mo (.field (.now 0 a) "tag")))
    IO.println (n ++ match Q.fill with | .ok _ => ": filled and accepted" | .error e => s!": {e}")
  let Q := T2 logStatic (tg "l") (u32l 1) (rf (.nat 1))
  IO.println ("auto value" ++ match Q.fill with | .ok _ => ": accepted" | .error e => s!": {e}")
  let lp : S := h2 "l" <| let_ "a" u32 (.use (tg "l")) <| let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| cs (rf (mo (.field (.now 0 "l") "tag"))) (.copy (loc "a")) (tg "l") <| .release "l" [] zero32
  IO.println ("auto tag over write" ++ match (add (P logStatic free lp) "same" same zero32).fill with | .ok _ => ": accepted" | .error e => s!": {e}")
  let H0 (ps) (b : S) : Program := (add (add (P logStatic free zero32) "same" same zero32) "t" { params := ps, ret := .owned u32 } b)
  let sn (Q : Program) : Program := Q.withSnapshots
  let pt (t : KTm) : KTm := (logic (sn (H0 [] zero32))).part t (.field "tag")
  let show2 (n : String) (Q : Program) := IO.println ("R " ++ n ++ match (sn Q).fill with | .ok _ => ": accepted" | .error e => s!": {e}")
  show2 "ctl param struct" (H0 [("x", .shr, beside)] (cs (rf (mo (pt (v "x")))) (tg "x") (tg "x") zero32))
  show2 "one place" (H0 [] (h2 "l" <| cs (rf (mo (pt (.now 0 "l")))) (tg "l") (tg "l") <| .release "l" [] zero32))
  show2 "two places" (H0 [] (h2 "l" <| h2 "m" <| cs (rf (mo (pt (.now 0 "l")))) (tg "l") (tg "m") <| .release "m" [] <| .release "l" [] zero32))
  show2 "value 1" (H0 [] (h2 "l" <| cs (rf (.nat 1)) (tg "l") (u32l 1) <| .release "l" [] zero32))
  show2 "tag over a write" (H0 [] (h2 "l" <| let_ "a" u32 (.use (tg "l")) <| let_ "u" unit (call "put_in" [] [.shr (loc "l"), u32c 9]) <| cs (rf (mo (pt (.now 0 "l")))) (.copy (loc "a")) (tg "l") <| .release "l" [] zero32))
  let whole : Sg := { params := [("a", .shr, beside), ("b", .shr, beside)], ret := .owned u32, needs := [{ name := "h", ty := .ty (eq (image (sn (H0 [] zero32)) beside) (v "a") (v "b")) }] }
  let W2 (b : S) := add (H0 [] b) "samep" whole zero32
  let cw (pf : KTm) (a b : String) (k : S) : S := let_ "z" u32 (.call { callee := .fn "samep", types := [] } [.shr (loc a), .shr (loc b)] [.term pf] [] []) k
  let rp (t : KTm) := apps (c "Eq.refl" [1]) [image (sn (H0 [] zero32)) beside, t]
  show2 "whole, one place" (W2 (h2 "l" <| cw (rp (.now 0 "l")) "l" "l" <| .release "l" [] zero32))
  show2 "whole, two places" (W2 (h2 "l" <| h2 "m" <| cw (rp (.now 0 "l")) "l" "m" <| .release "m" [] <| .release "l" [] zero32))

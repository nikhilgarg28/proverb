import Proverb.CoreSpec.Fuzz
import Proverb.CoreSpec.MemRunLitmus

/-! Random writes through loans of one word (`transmute.view.mut`).
The two disjoint loans can be live at once. A nested loan must not
cache the bytes of the other half when it is taken or released. -/
namespace Proverb.CoreSpec.Kernel.ViewFuzz
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open Proverb.CoreSpec.Kernel.KernelLitmus (S loc)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call)
open Proverb.CoreSpec.Kernel.MemRunLitmus (let_ u8 u32 u64 memSig)

private def pair : Ty := .named "Pair" [] [] []
private def octets : Ty := .named "Bytes" [] [] []

private def word : StructDecl := {
  name := "Pair", plain := true, copy := true, fields := [("lo", u32), ("hi", u32)] }

private def bytes : StructDecl := {
  name := "Bytes", plain := true, copy := true,
  fields := (List.range 4).map fun i => (s!"b{i}", u8) }

private def loan (x : String) (p : Place KTm KTy) (a b : Ty) (s : S) : S :=
  .holdCall x { callee := .fn "edit", types := [a, b] } [.mut p] [] [] [] s

/-- Alternate writes to the two halves, varying both the subfield
and the number of repeated writes. Read the entire word on release. -/
private def edits (g : Fuzz.Gen) (which : Bool) : Nat → S → S
  | 0, rest => rest
  | n+1, rest =>
    let (i, g) := g.rand 4
    let (b, g) := g.rand 256
    let target := if which then "left" else "right"
    let_ s!"old{n}" u8 (.replace (.field (loc target) s!"b{i}") (int b 8 false)) <|
      edits g (!which) n rest

def program (base : Program) (seed : Nat) : Program :=
  let g : Fuzz.Gen := { seed }
  let (_, g) := g.rand 1
  let start := g.seed
  let (n, g) := g.rand 12
  let (side, g) := g.rand 2
  let (i, g) := g.rand 4
  let through : Ty := if seed % 2 == 0 then .float 64 else .slice u32
  let tail : S := if seed % 3 == 0 then
      -- Write a whole new value through the original place, then read a
      -- selected byte back through two shared views.
      let_ "first" u64 (.replace (loc "x") (int g.seed 64 false)) <|
      .holdCall "both" { callee := .fn "see", types := [u64, pair] } [.shr (loc "x")] [] [] [] <|
      .holdCall "one" { callee := .fn "see", types := [u32, octets] }
        [.shr (.field (loc "both") (if side == 0 then "lo" else "hi"))] [] [] [] <|
      let_ "out" u8 (.use (.copy (.field (loc "one") s!"b{i}"))) <|
      .release "one" [] <| .release "both" [] <| .ret (.copy (loc "out")) []
    else .ret (.copy (loc "x")) []
  let body := let_ "x" u64 (.use (int start 64 false)) <|
    loan "through" (loc "x") u64 through <|
    loan "halves" (loc "through") through pair <|
    loan "left" (.field (loc "halves") "lo") u32 octets <|
    loan "right" (.field (loc "halves") "hi") u32 octets <|
    edits g (side == 0) (n+2) <|
    .release "right" [] <| .release "left" [] <|
    .release "halves" [] <| .release "through" [] tail
  let result := if seed % 3 == 0 then u8 else u64
  { base with
    structs := word :: bytes :: base.structs
    fns := base.fns ++ [("see", memSig .view), ("edit", memSig .viewMut),
      ("main", { params := [], ret := .owned result })]
    bodies := base.bodies ++ [("main", body)] }

end Proverb.CoreSpec.Kernel.ViewFuzz

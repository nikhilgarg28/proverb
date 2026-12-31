/-
Trait values in the core (chapter 25): the executable chapter 13 checker
over the proof kernel on the programs of `CoreSpec.TraitValueLitmus`, each
against the rule it expects, and each accepted one run by `CoreSpec.Run`
against the value it should return.

  lake env lean --run TraitValueTests.lean
-/
import Proverb.CoreSpec.Syntax
import Proverb.CoreSpec.Context
import Proverb.CoreSpec.Rules
import Proverb.CoreSpec.Lemmas
import Proverb.CoreSpec.Examples
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.ExecExamples
import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Prim
import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Exact
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.TraitValueLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Print
import Proverb.CoreSpec.TermStore
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.TraitValueLitmus
open Proverb.CoreSpec.Run (Cell)

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let base := KernelLitmus.withDecls base
  let mut bad := 0
  for t in cases do
    let P := program base t
    let (got, rule) := match P.check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let mut ok := rule == t.expect
    let mut ran := ""
    if let some want := t.result then
      match Proverb.CoreSpec.Run.run P "main" with
      | .returned [.int v] =>
        ran := s!", returns {v}"
        ok := ok && v == want
      | .returned _ => ran := ", returns other cells"; ok := false
      | .aborted => ran := ", aborts"; ok := false
      | .stuck why => ran := s!", stuck: {why}"; ok := false
      | .outOfFuel => ran := ", out of fuel"; ok := false
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}{ran}"
  -- Keep witness and evidence identical. The second construction is
  -- ill-typed solely because the bound asks for the wrong associated type.
  let byte := GenericRunLitmus.u8
  let word := GenericRunLitmus.u32
  for (item, expected) in [(word, "ok"), (byte, "core.check.evidence")] do
    let ty : Ty := .any [([("Stream", [], [("Item", item)])], false)] [] word
    let pack := RVal.anyMk ty [byte] [] [.impl "stream_byte" [] [] []] (GenericRunLitmus.int 7 32 false)
    let test : Case := { name := "associated type", expect := expected
                         body := .var "v" ty <| .assign (KernelLitmus.loc "v") pack <|
                           .ret (GenericRunLitmus.int 0 32 false) [] }
    let p := program base test
    let p := { p with
      traits := p.traits ++ [
        ({ name := "Stream", assocs := ["Item"], interface := .lam (.sort 1) (.lam (.sort 1) boolTy) } : TraitDecl)]
      impls := p.impls ++ [
        ({ name := "stream_byte", trait := "Stream", ty := byte, witness := KernelLitmus.star, assocTys := [("Item", word)], members := [] } : Impl)] }
    let got := match p.check with
      | .ok _ => "ok"
      | .error e => e.rule
    unless got == expected do
      IO.println s!"FAIL associated type: expected {expected}, got {got}"
      bad := bad + 1
  IO.println s!"\n{cases.length + 2 - bad} of {cases.length + 2} trait value programs as expected"
  pure (if bad == 0 then 0 else 1)

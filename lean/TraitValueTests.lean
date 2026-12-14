/-
Trait values in the core (chapter 25): the executable chapter 13 checker
over the proof kernel on the programs of `CoreSpec.TraitValueLitmus`, each
against the rule it expects, and each accepted one run by `CoreSpec.Run`
against the value it should return.

  lake env lean --run TraitValueTests.lean
-/
import Proverb
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.TraitValueLitmus
open Proverb.CoreSpec.Run (Cell)

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Lists.withLists (Integers.withIntegers (Pointers.withPointers (DeedLitmus.withWitnesses (Deeds.withDeeds { env }))))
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
  IO.println s!"\n{cases.length - bad} of {cases.length} trait value programs as expected"
  pure (if bad == 0 then 0 else 1)

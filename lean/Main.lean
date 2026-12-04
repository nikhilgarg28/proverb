import Proverb
open Proverb Proverb.Litmus

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let reports := (tests ++ GenericLitmus.tests ++ TypedPostconditionLitmus.tests ++ LogicalWitnessLitmus.tests ++ LogicalEvidenceLitmus.tests ++ MemberCertificateLitmus.tests).map (runTest · (some env))
  for r in reports do IO.println r.line
  let bad := reports.filter (!·.ok)
  IO.println s!"\n{reports.length - bad.length} of {reports.length} litmus programs behave as specified"
  let t := Fuzz.fuzz 20000
  IO.println s!"\nrandom programs: {t.accepted} accepted, {t.rejected} rejected"
  IO.println s!"  rejected programs that reach undefined behaviour when run anyway: {t.caught}"
  IO.println s!"  accepted programs that reach undefined behaviour: {t.unsound.length} {t.unsound.take 5}"
  let witnesses := LogicalWitnessLitmus.generatedChecks env 1000
  IO.println s!"generated logical witness cases: 1000; expectations agree: {witnesses}"
  let genericWitnesses := LogicalWitnessLitmus.generatedGenericChecks env 1000
  IO.println s!"generated generic logical witnesses: 1000; expectations agree: {genericWitnesses}"
  let certificates := TypedPostconditionLitmus.generatedChecks env 1000
  IO.println s!"generated generic certificates: 1000; expectations agree: {certificates}"
  let evidence := LogicalEvidenceLitmus.generatedChecks env 1000
  IO.println s!"generated logical-evidence certificates: 1000; expectations agree: {evidence}"
  let members := MemberCertificateLitmus.generatedChecks env 1000
  IO.println s!"generated member certificates: 1000; expectations agree: {members}"
  let comparisons := TypedPostconditionLitmus.generatedComparisonChecks env 1000
  IO.println s!"generated comparison certificates: 1000; expectations agree: {comparisons}"
  let macroCases := MacroLitmus.cases.map MacroLitmus.runCase
  for (_, line) in macroCases do IO.println line
  let macrosOk := macroCases.all (·.1)
  let m := MacroLitmus.fuzz 5000
  IO.println s!"random macro uses: {m.accepted} accepted and {m.rejected} rejected by the cheap check, {m.expanded} expanded"
  IO.println s!"  accepted by the cheap check and rejected by expansion: {m.unsound.length} {m.unsound.take 5}"
  IO.println s!"  rejected by the cheap check and accepted by expansion: {m.imprecise.length}"
  let integers := IntegerModel.edgeTests && IntegerModel.matrixTests
  IO.println s!"integer contract edge/width matrix: {integers}"
  pure (if bad.isEmpty && t.unsound.isEmpty && macrosOk && m.unsound.isEmpty && integers && witnesses && genericWitnesses && certificates && evidence && members && comparisons then 0 else 1)

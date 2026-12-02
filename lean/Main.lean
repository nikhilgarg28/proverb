import Proverb
open Proverb Proverb.Litmus

def main : IO UInt32 := do
  let reports := tests.map runTest
  for r in reports do IO.println r.line
  let bad := reports.filter (!·.ok)
  IO.println s!"\n{reports.length - bad.length} of {reports.length} litmus programs behave as specified"
  let t := Fuzz.fuzz 20000
  IO.println s!"\nrandom programs: {t.accepted} accepted, {t.rejected} rejected"
  IO.println s!"  rejected programs that reach undefined behaviour when run anyway: {t.caught}"
  IO.println s!"  accepted programs that reach undefined behaviour: {t.unsound.length} {t.unsound.take 5}"
  let integers := IntegerModel.edgeTests && IntegerModel.matrixTests
  IO.println s!"integer contract edge/width matrix: {integers}"
  pure (if bad.isEmpty && t.unsound.isEmpty && integers then 0 else 1)

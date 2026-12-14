import Proverb
open Proverb Proverb.Litmus

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let reports := (tests ++ GenericLitmus.tests ++ SignedModelLitmus.tests ++ AggregateModelLitmus.tests ++ EnumModelLitmus.tests ++ EnumMatchLitmus.tests ++ EnumLoopLitmus.tests ++ TypedPostconditionLitmus.tests ++ TypedRequirementLitmus.tests ++ LogicalWitnessLitmus.tests ++ LogicalEvidenceLitmus.tests ++ MemberCertificateLitmus.tests).map (runTest · (some env))
  for r in reports do IO.println r.line
  let bad := reports.filter (!·.ok)
  IO.println s!"\n{reports.length - bad.length} of {reports.length} litmus programs behave as specified"
  let t := Fuzz.fuzz 20000 env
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
  let signedModels := SignedModelLitmus.generatedChecks env 1000
  IO.println s!"generated signed model certificates: 1000; expectations agree: {signedModels}"
  let aggregateModels := AggregateModelLitmus.generatedChecks env 1000
  IO.println s!"generated aggregate model certificates: 1000; expectations agree: {aggregateModels}"
  let enumModels := EnumModelLitmus.generatedChecks env 1000
  IO.println s!"generated enum model certificates: 1000; expectations agree: {enumModels}"
  let enumMatches := EnumMatchLitmus.generatedChecks env 1000
  IO.println s!"generated enum match certificates: 1000; expectations agree: {enumMatches}"
  let enumLoops := EnumLoopLitmus.generatedChecks env 1000
  IO.println s!"generated enum loop certificates: 1000; expectations agree: {enumLoops}"
  let deedReturns := GenericLitmus.generatedRuntimeDeedResultChecks env 64
  IO.println s!"generated runtime deed returns: 64; expectations agree: {deedReturns}"
  let deedProofExports := GenericLitmus.generatedRuntimeDeedProofExportChecks env 64
  IO.println s!"generated runtime deed proof exports: 64; expectations agree: {deedProofExports}"
  let deedValueExports := GenericLitmus.generatedRuntimeDeedValueExportChecks env 64
  IO.println s!"generated runtime deed value exports: 64; expectations agree: {deedValueExports}"
  let deedProofImports := GenericLitmus.generatedRuntimeDeedProofImportChecks env 64
  IO.println s!"generated runtime deed proof imports: 64; expectations agree: {deedProofImports}"
  let erasedWrappers := GenericLitmus.generatedErasedDeedWrapperChecks env 64
  IO.println s!"generated erased permission wrappers: 64; expectations agree: {erasedWrappers}"
  let deedTransfers := GenericLitmus.generatedDeedTransferChecks env 64
  IO.println s!"generated deed transfers: 64; expectations agree: {deedTransfers}"
  let deedRecords := GenericLitmus.generatedDeedRecordChecks env 64
  IO.println s!"generated deed records: 64; expectations agree: {deedRecords}"
  let sharedRecords := GenericLitmus.generatedSharedRecordChecks env 64
  IO.println s!"generated shared deed records: 64; expectations agree: {sharedRecords}"
  let sharedRecordInputs := GenericLitmus.generatedSharedRecordInputChecks env 64
  IO.println s!"generated dependent shared record inputs: 64; expectations agree: {sharedRecordInputs}"
  let recordEdges := GenericLitmus.generatedRecordEdgeChecks env 64
  IO.println s!"generated permission record control-flow cases: 64; expectations agree: {recordEdges}"
  let recordResultIndices := GenericLitmus.generatedRecordResultIndexChecks env 64
  IO.println s!"generated record results with fresh indices: 64; expectations agree: {recordResultIndices}"
  let recordOutputs := GenericLitmus.generatedRecordOutputChecks env 64
  IO.println s!"generated owned record outputs: 64; expectations agree: {recordOutputs}"
  let mutableRecords := GenericLitmus.generatedMutableRecordChecks env 64
  IO.println s!"generated exclusive permission record inputs: 64; expectations agree: {mutableRecords}"
  let ownedRecords := GenericLitmus.generatedOwnedRecordChecks env 64
  IO.println s!"generated owned permission record inputs: 64; expectations agree: {ownedRecords}"
  let indexedDeedMembers := GenericLitmus.generatedIndexedDeedMemberChecks env 64
  IO.println s!"generated indexed deed member calls: 64; expectations agree: {indexedDeedMembers}"
  let permissionLaws := GenericLitmus.generatedPermissionLawChecks env 64
  IO.println s!"generated permission law calls: 64; expectations agree: {permissionLaws}"
  let packedPermissions := GenericLitmus.generatedPackedPermissionChecks env 64
  IO.println s!"generated nominal permission records: 64; expectations agree: {packedPermissions}"
  let integers := IntegerModel.edgeTests && IntegerModel.matrixTests
  IO.println s!"integer contract edge/width matrix: {integers}"
  pure (if bad.isEmpty && t.unsound.isEmpty && integers && signedModels && aggregateModels && enumModels && enumMatches && enumLoops && deedReturns && deedProofExports && deedValueExports && deedProofImports && erasedWrappers && deedTransfers && deedRecords && sharedRecords && sharedRecordInputs && ownedRecords && mutableRecords && recordOutputs && recordResultIndices && recordEdges && indexedDeedMembers && permissionLaws && packedPermissions && witnesses && genericWitnesses && certificates && evidence && members && comparisons then 0 else 1)

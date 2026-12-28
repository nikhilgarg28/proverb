import Lean.Util.CollectAxioms
import Reference.Validity.Access
import Reference.Validity.Apart
import Reference.Validity.Arithmetic
import Reference.Validity.ArmParts
import Reference.Validity.ArmCases
import Reference.Validity.Smaller
import Reference.Validity.StructuralCalls
import Reference.Validity.CallTree
import Reference.Validity.CallMeasure
import Reference.Validity.RecursiveCall
import Reference.Validity.InductionCases
import Reference.Validity.NestedCases
import Reference.Validity.PartUse
import Reference.Validity.PartEvidence
import Reference.Validity.PropOccurrence
import Reference.Validity.ProofExit
import Reference.Validity.ArrayLayout
import Reference.Validity.AssociatedAdmission
import Reference.Validity.AssociatedBounds
import Reference.Validity.AssociatedClassStage
import Reference.Validity.BooleanOrder
import Reference.Validity.BoundReach
import Reference.Validity.CastSlot
import Reference.Validity.Character
import Reference.Validity.CheckedDerive
import Reference.Validity.ClassicalGuard
import Reference.Validity.Configuration
import Reference.Validity.Constant
import Reference.Validity.Conversion
import Reference.Validity.CoreOverlap
import Reference.Validity.DecidableCases
import Reference.Validity.DecidableDerive
import Reference.Validity.DecidableInstance
import Reference.Validity.DecidableLibrary
import Reference.Validity.DecidableMember
import Reference.Validity.DecidableRequest
import Reference.Validity.DecidableTuple
import Reference.Validity.DeciderReach
import Reference.Validity.DeciderSignature
import Reference.Validity.DecisionCall
import Reference.Validity.DecisionCases
import Reference.Validity.DecisionFact
import Reference.Validity.DecisionHeader
import Reference.Validity.DecisionUses
import Reference.Validity.DecisionRecursion
import Reference.Validity.DecisionEquation
import Reference.Validity.DecisionLogic
import Reference.Validity.DecisionAtom
import Reference.Validity.DecisionForm
import Reference.Validity.DecisionScan
import Reference.Validity.DecisionPrimitive
import Reference.Validity.FormCases
import Reference.Validity.DecisionInput
import Reference.Validity.DecisionRun
import Reference.Validity.DecisionFunction
import Reference.Validity.FunctionCases
import Reference.Validity.UseCases
import Reference.Validity.DecisionPrelude
import Reference.Validity.DecisionUse
import Reference.Validity.GeneratedBody
import Reference.Validity.GeneratedPlan
import Reference.Validity.GeneratedRun
import Reference.Validity.GeneratedExport
import Reference.Validity.GeneratedCases
import Reference.Validity.GeneratedGuards
import Reference.Validity.GeneratedList
import Reference.Validity.KnownIdentity
import Reference.Validity.KnownValues
import Reference.Validity.DecisionOpening
import Reference.Validity.OpeningCases
import Reference.Validity.GeneratedBranches
import Reference.Validity.EquationPattern
import Reference.Validity.StrategyEquation
import Reference.Validity.EquationLaw
import Reference.Validity.EquationCases
import Reference.Validity.EquationPremise
import Reference.Validity.StrategyTerm
import Reference.Validity.TermArms
import Reference.Validity.StrategyGoal
import Reference.Validity.StrategyAccess
import Reference.Validity.TermCases
import Reference.Validity.StrategyFind
import Reference.Validity.StrategySwap
import Reference.Validity.StrategyOpen
import Reference.Validity.StrategyEncoding
import Reference.Validity.StrategyFacts
import Reference.Validity.StrategyCases
import Reference.Validity.SplitOrder
import Reference.Validity.BranchReduce
import Reference.Validity.BranchGoals
import Reference.Validity.StrategyParts
import Reference.Validity.PartSound
import Reference.Validity.SplitCases
import Reference.Validity.PartCases
import Reference.Validity.StrategyDecided
import Reference.Validity.SimplifyChoice
import Reference.Validity.RewriteBudget
import Reference.Validity.StrategySimplify
import Reference.Validity.StrategyLearn
import Reference.Validity.LearnSound
import Reference.Validity.DirectDecision
import Reference.Validity.SimplifyCases
import Reference.Validity.BudgetCases
import Reference.Validity.SpecializeTerm
import Reference.Validity.BoundValue
import Reference.Validity.StrategySpecialize
import Reference.Validity.SpecializeCases
import Reference.Validity.SpecializeModel
import Reference.Validity.ForallIntro
import Reference.Validity.ForallUse
import Reference.Validity.ForallProof
import Reference.Validity.ForallCases
import Reference.Validity.StrategyBody
import Reference.Validity.StrategyEvent
import Reference.Validity.StrategyTrace
import Reference.Validity.StrategyDemand
import Reference.Validity.StrategyReport
import Reference.Validity.StrategyReads
import Reference.Validity.StrategyCycle
import Reference.Validity.StrategyRun
import Reference.Validity.RunIsolation
import Reference.Validity.RunDepth
import Reference.Validity.RunCases
import Reference.Validity.RunAttempts
import Reference.Validity.StoredProof
import Reference.Validity.StrategyStore
import Reference.Validity.StoreCases
import Reference.Validity.RunSchedule
import Reference.Validity.ProofDue
import Reference.Validity.DueUse
import Reference.Validity.DueCases
import Reference.Validity.ByArgument
import Reference.Validity.ByLookup
import Reference.Validity.ByDispatch
import Reference.Validity.ByCases
import Reference.Validity.BySearch
import Reference.Validity.ByClosures
import Reference.Validity.OpeningAccess
import Reference.Validity.NameGrant
import Reference.Validity.NameList
import Reference.Validity.NameGraph
import Reference.Validity.NameSite
import Reference.Validity.NameEffect
import Reference.Validity.NameCases
import Reference.Validity.NameExamples
import Reference.Validity.OpeningRecord
import Reference.Validity.ProofInputs
import Reference.Validity.ProofRecheck
import Reference.Validity.PublishedOpening
import Reference.Validity.ProofUpdate
import Reference.Validity.OpeningErasure
import Reference.Validity.DependencyCases
import Reference.Validity.DeclarationInputs
import Reference.Validity.OpeningAudience
import Reference.Validity.OpeningIdentity
import Reference.Validity.VisibleOpening
import Reference.Validity.OpeningScope
import Reference.Validity.PrivacyCases
import Reference.Validity.PrivateAccess
import Reference.Validity.SignatureOrder
import Reference.Validity.SignatureCycles
import Reference.Validity.SignatureSchedule
import Reference.Validity.SignatureJobs
import Reference.Validity.SignatureCall
import Reference.Validity.SignatureTree
import Reference.Validity.SignatureEntry
import Reference.Validity.SignatureFields
import Reference.Validity.SignatureProgram
import Reference.Validity.SignatureBatch
import Reference.Validity.SignatureView
import Reference.Validity.SignatureCases
import Reference.Validity.SignatureExamples
import Reference.Validity.WrittenEquality
import Reference.Validity.WrittenCheck
import Reference.Validity.WrittenEquation
import Reference.Validity.WrittenEvidence
import Reference.Validity.WrittenConversion
import Reference.Validity.WrittenStrategy
import Reference.Validity.WrittenCases
import Reference.Validity.WrittenExamples
import Reference.Validity.EquationValue
import Reference.Validity.ProofBoundary
import Reference.Validity.ProofBlock
import Reference.Validity.ProofUse
import Reference.Validity.ProofExampleModel
import Reference.Validity.HoleEquation
import Reference.Validity.HoleArguments
import Reference.Validity.HoleValue
import Reference.Validity.ScopeReduction
import Reference.Validity.ScopeSearch
import Reference.Validity.ScopeLinear
import Reference.Validity.ScopeCases
import Reference.Validity.ScopeNames
import Reference.Validity.HoleEqualityCases
import Reference.Validity.HoleArm
import Reference.Validity.HolePolicy
import Reference.Validity.BodyContext
import Reference.Validity.BodyDirection
import Reference.Validity.BodyLookup
import Reference.Validity.BodySite
import Reference.Validity.BodyCases
import Reference.Validity.HelperCases
import Reference.Validity.SelfCases
import Reference.Validity.NamedDecision
import Reference.Validity.NamedCases
import Reference.Validity.DeriveDecisionCases
import Reference.Validity.ConstAlias
import Reference.Validity.ConstApplication
import Reference.Validity.ConstDispatch
import Reference.Validity.ConstIdentity
import Reference.Validity.ConstInference
import Reference.Validity.ConstOnce
import Reference.Validity.ConstParameter
import Reference.Validity.ConstPattern
import Reference.Validity.ConstRead
import Reference.Validity.ConstUses
import Reference.Validity.ConstForm
import Reference.Validity.ConstHead
import Reference.Validity.Copy
import Reference.Validity.CopyBound
import Reference.Validity.CopyDeclaration
import Reference.Validity.CopyDepth
import Reference.Validity.CopyDiscard
import Reference.Validity.CopyParameters
import Reference.Validity.CopyPlain
import Reference.Validity.CountEval
import Reference.Validity.CountSource
import Reference.Validity.DerivedRelation
import Reference.Validity.Equality
import Reference.Validity.EqualityCall
import Reference.Validity.EqualityCases
import Reference.Validity.EqualityEntry
import Reference.Validity.Equivalence
import Reference.Validity.EquivalenceCases
import Reference.Validity.EquivalenceLibrary
import Reference.Validity.EquivalenceModel
import Reference.Validity.EquivalenceOrder
import Reference.Validity.EquivalenceSource
import Reference.Validity.EquivalenceStage
import Reference.Validity.FieldArguments
import Reference.Validity.FieldMove
import Reference.Validity.Formula
import Reference.Validity.HeadAdmission
import Reference.Validity.HeadInstance
import Reference.Validity.HeadUnification
import Reference.Validity.IeeeClamp
import Reference.Validity.IeeeMethod
import Reference.Validity.IeeeOrder
import Reference.Validity.Index
import Reference.Validity.InferredArray
import Reference.Validity.Integer
import Reference.Validity.Literal
import Reference.Validity.LiteralClass
import Reference.Validity.LiteralImage
import Reference.Validity.LogicalCarrier
import Reference.Validity.LogicalCases
import Reference.Validity.LogicalComparison
import Reference.Validity.LogicalField
import Reference.Validity.LogicalIf
import Reference.Validity.LogicalIndex
import Reference.Validity.LogicalScalar
import Reference.Validity.ModelOrder
import Reference.Validity.NoSpecialization
import Reference.Validity.NominalOverlap
import Reference.Validity.NominalCopy
import Reference.Validity.NominalDepth
import Reference.Validity.Obligation
import Reference.Validity.Operands
import Reference.Validity.OrderCall
import Reference.Validity.OrderCases
import Reference.Validity.OrderEntry
import Reference.Validity.OrderMember
import Reference.Validity.OrderRelation
import Reference.Validity.OrderScan
import Reference.Validity.Orphan
import Reference.Validity.Override
import Reference.Validity.Parameter
import Reference.Validity.ParameterMove
import Reference.Validity.Place
import Reference.Validity.Primitive
import Reference.Validity.Projection
import Reference.Validity.RangeBound
import Reference.Validity.RangeCases
import Reference.Validity.RangePlan
import Reference.Validity.RangeRun
import Reference.Validity.ProofConstant
import Reference.Validity.ProjectionBinding
import Reference.Validity.ProjectionRead
import Reference.Validity.Read
import Reference.Validity.Resolution
import Reference.Validity.Retention
import Reference.Validity.Runtime
import Reference.Validity.Shift
import Reference.Validity.Signature
import Reference.Validity.SourceHead
import Reference.Validity.Stage
import Reference.Validity.Storage
import Reference.Validity.SequenceOrder
import Reference.Validity.Structural
import Reference.Validity.StructuralCases
import Reference.Validity.StructuralDerive
import Reference.Validity.StructuralLibrary
import Reference.Validity.StructuralRequest
import Reference.Validity.Subscript
import Reference.Validity.Symbolic
import Reference.Validity.Testing
import Reference.Validity.Transform
import Reference.Validity.Traversal
import Reference.Validity.TransportCases
import Reference.Validity.TransportOrder
import Reference.Validity.TransportPlan
import Reference.Validity.TransportStep
import Reference.Validity.TupleComparison
import Reference.Validity.TupleOrder
import Reference.Validity.VariantOrder
import Reference.Validity.Write

/-!
Building this module checks each imported validity judgment and the
transitive axioms of the named declarations. A successful proof can
still be too weak. Review its hypotheses and domain against the cited rules.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut proofs : Std.HashMap String Nat := {}
  for (name, info) in env.constants do
    let user := privateToUserName name
    if !(`Reference.Validity).isPrefixOf user || user.isInternal then continue
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
    if let .thmInfo _ := info then
      if let some idx := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[idx]!
        let key := mod.getString! ++ "." ++ user.getString!
        proofs := proofs.insert key (proofs.getD key 0 + 1)
  -- The source lint finds links. Check that each one really denotes a
  -- kernel theorem in the cited module, including private support lemmas.
  let .ok (.obj records) := Json.parse (include_str "Validity/clauses.json")
    | throwError "expected the validity clause index"
  let mut count := 0
  for (rule, entry) in records do
    let .ok (.arr parts) := entry.getObjVal? "parts" | throwError "missing clauses for {rule}"
    for part in parts do
      let .ok (.arr citations) := part.getObjVal? "proofs" | throwError "missing proofs for {rule}"
      for citation in citations do
        let .str key := citation | throwError "invalid proof for {rule}"
        unless proofs.getD key 0 == 1 do
          throwError "{rule} needs exactly one checked theorem {key}"
        count := count + 1
  if count == 0 then throwError "empty validity audit"

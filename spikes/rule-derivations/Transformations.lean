import Reference.TransformRegistry
import Tests
import BranchTests
import Conservation
import Correspondence
import Interfaces

/-! Independent bindings for the original experiment. Current validity modules
never import the spike. The original 55 scope statements remain authoritative
for this index. -/

def Ground.Stage.toReference (p : Ground.Stage I O E) : Reference.Validity.Stage I O E :=
  ⟨p.valid, p.rejects, p.check, p.accepts, p.errors⟩

/-- Gaps on the unfinished pipeline ports cannot emit a diagnostic. Callers
can still inspect the original Result to explain why a site is blocked. -/
def Ground.Ports.Result.change : Ground.Ports.Result A E → Reference.Validity.Change A E
  | .ok a => .advance a
  | .rejected e => .reject e
  | .gap _ => .blocked

namespace Ground.Ports
open Reference.Validity Proverb.CoreSpec

/-- A port lacking an input, a native adapter outside its supported domain,
or a port already filled has no enabled step. -/
def atInput (run : I → Result O E) (input : Option I) : Slot O → Change (Slot O) E
  | .filled _ => .blocked
  | .pending => match input with
    | none => .blocked
    | some i => (run i).change.map Slot.filled

theorem port_advances (run : I → Result O E) (i : I) (o : O) :
    atInput run (some i) .pending = .advance (.filled o) ↔ run i = .ok o := by
  cases h : run i <;> simp [atInput, h, Result.change, Change.map]

theorem port_rejects (run : I → Result O E) (i : I) (e : E) :
    atInput run (some i) .pending = .reject e ↔ run i = .rejected e := by
  cases h : run i <;> simp [atInput, h, Result.change, Change.map]

abbrev Port (I O E : Type) := Option I → Slot O → Change (Slot O) E

def checkedPort (run : I → Except E O) : Port I O E :=
  atInput (fun i => match run i with | .ok o => .ok o | .error e => .rejected e)

def reportPort (run : I → O) : Port I O Empty := atInput (fun i => .ok (run i))

-- These ports return the real output or diagnostic of an existing adapter.
-- port: Lexing | native adapter
def lexSite := atInput lex
-- port: Parsing | native adapter
def parseSite := atInput parse
-- port: Name resolution | report
def nameFactsSite := reportPort nameFacts
-- port: Source typing | report
def typeFactsSite := reportPort typeFacts
-- port: Proof checking | native adapter
def checkTermSite (g : Goal) := checkedPort (checkTerm g)
-- port: Core checking | native adapter
def checkCoreSite := checkedPort checkCore
-- port: Erasure | native adapter
def eraseSite (policy : Erase.Specialization) := checkedPort (fun input => erase input policy)
-- port: Execution | observed run
def coreSite (fuel : Nat) := atInput (fun p => observe (runCore p fuel))
-- port: IR execution | observed run
def irSite (fuel : Nat) := atInput (fun p => observe (runIR p fuel))

-- The original interfaces leave these functions as parameters. They become
-- operational only when a real implementation is supplied.
-- port: Build planning | requires provider
def planSite (f : FrontEnd) := atInput f.plan
-- port: Configuration | requires provider
def selectionSite (f : FrontEnd) := atInput f.select
-- port: Expansion | requires provider
def expansionSite (f : FrontEnd) := atInput f.expand
-- port: Name resolution | requires provider
def resolutionSite (f : FrontEnd) := atInput f.resolve
-- port: Coherence | requires provider
def solveSite (f : FrontEnd) := atInput f.solve
-- port: Source typing | requires provider
def typingSite (f : FrontEnd) := atInput (f.typecheck f.solve)
-- port: Proof search | requires provider
def proofSite (f : FrontEnd) := atInput f.prove
-- port: Elaboration | requires provider
def elaborationSite (f : FrontEnd) := atInput (f.elaborate f.prove)

variable {wf : Target → Erase.IProgram → Prop} {Image : Target → Type}
-- port: IR validation | requires provider
def validationSite (b : Backend wf Image) (t : Target) : Port Erase.IProgram {p // wf t p} String :=
  atInput (fun p => match b.validate t p with
    | .ok checked => .ok ⟨p, checked.down⟩
    | .rejected e => .rejected e
    | .gap why => .gap why)
-- port: Native build | requires provider
def buildSite (b : Backend wf Image) (t : Target) := atInput (b.build t)
-- port: Native execution | requires provider
def executeSite (b : Backend wf Image) (t : Target) (ret : Erase.IType) :=
  atInput (fun image => b.execute t image ret)

example : (observe Run.Outcome.outOfFuel).change = .blocked := rfl

end Ground.Ports

-- site: Configuration | cfg.predicate
bind_transform Ground.Transforms.Selection.strictOptions from Ground.strictOptions using "Reference.Organization.evaluate"
-- site: Configuration | cfg.placement
bind_transform Ground.Transforms.Selection.slot from Ground.slot using "Reference.Organization.selectSlot"
-- site: Configuration | cfg.helpers
bind_transform Ground.Transforms.Selection.nestedOption from Ground.nestedOption using "Reference.Organization.expand"
-- site: Configuration | cfg.selection
bind_transform Ground.Transforms.Selection.inactiveModule from Ground.inactiveModule using "Reference.Organization.chooseFile"
-- site: Build planning | pkg.optional-dependencies
bind_transform Ground.Transforms.Selection.activation from Ground.activation using "Reference.Organization.Declaration.active"
-- site: Build planning | pkg.dev-dependencies
bind_transform Ground.Transforms.Selection.development from Ground.development using "Reference.Organization.Declaration.active"
-- site: Build planning | pkg.target-dependencies
bind_transform Ground.Transforms.Selection.platform from Ground.platform using "Reference.Organization.Declaration.crateSelected"
-- site: Test harness | test.declaration
bind_transform Ground.Transforms.Selection.shape from Ground.shape using "Reference.Organization.discoverTest"
-- site: Test harness | test.inclusion
bind_transform Ground.Transforms.Selection.testFlag from Ground.testFlag using "Reference.Organization.selectAttributes"
-- site: Test harness | test.selection
bind_transform Ground.Transforms.Selection.filterExact from Ground.filterExact using "Reference.Organization.matchesTest"
-- site: Test harness | test.isolation
bind_transform Ground.Transforms.Selection.passed from Ground.passed using "Reference.Organization.childOutcome"
-- site: Elaboration | builtin.assert
bind_transform Ground.Transforms.Selection.equalityTrace from Ground.equalityTrace using "Reference.Organization.assertionEvents"
-- site: Name resolution | mod.names.lookup
bind_transform Ground.Transforms.Resolution.nearest from Ground.nearest using "Reference.Organization.lookupLexical"
-- site: Name resolution | mod.vis.default
bind_transform Ground.Transforms.Resolution.privateReach from Ground.privateReach using "Reference.Organization.Visibility.permits"
-- site: Name resolution | mod.vis
bind_transform Ground.Transforms.Resolution.restricted from Ground.restricted using "Reference.Organization.restrict"
-- site: Name resolution | mod.vis.local
bind_transform Ground.Transforms.Resolution.reexport from Ground.reexport using "Reference.Organization.namedReexport"
-- site: Name resolution | mod.use
bind_transform Ground.Transforms.Resolution.root from Ground.root using "Reference.Organization.importRoot"
-- site: Name resolution | mod.use.forms
bind_transform Ground.Transforms.Resolution.brace from Ground.brace using "Reference.Organization.flattenImports"
-- site: Name resolution | mod.use.glob
bind_transform Ground.Transforms.Resolution.glob from Ground.glob using "Reference.Organization.hasGlob"
-- site: Name resolution | mod.method.own
bind_transform Ground.Transforms.Resolution.inherent from Ground.inherent using "Reference.Organization.selectMethods"
-- site: Name resolution | mod.method.outside
bind_transform Ground.Transforms.Resolution.imported from Ground.imported using "Reference.Organization.selectMethods"
-- site: Name resolution | mod.method.clash
bind_transform Ground.Transforms.Resolution.precedes from Ground.precedes using "Reference.Organization.selectMethods"
-- site: Name resolution | values.modes.call-site
bind_transform Ground.Transforms.Resolution.receiver from Ground.receiver using "Reference.Organization.qualifiedReceiverMatches"
-- site: Name resolution | mod.coherence.orphan
bind_transform Ground.Transforms.Resolution.orphan from Ground.orphan using "Reference.Organization.orphanCheck"
-- site: Source typing | types.primitive
bind_transform Ground.Transforms.Numbers.widths from Ground.widths using "evidence"
-- site: Source typing | types.literal.range
bind_transform Ground.Transforms.Numbers.literal from Ground.literal using "Reference.Types.literalFits"
-- site: Core checking | core.check.literal
bind_transform Ground.Transforms.Numbers.constant from Ground.constant using "Proverb.CoreSpec.constTy"
-- site: Execution | ops.split
bind_transform Ground.Transforms.Numbers.addAbort from Ground.addAbort using "Proverb.CoreSpec.Prim.arith"
-- site: Execution | ops.checked.elide
bind_transform Ground.Transforms.Numbers.elide from Ground.elide using "Proverb.CoreSpec.Prim.arith"
-- site: Source typing | ops.int.neg
bind_transform Ground.Transforms.Numbers.negativeUnsigned from Ground.negativeUnsigned using "Reference.Types.literalFits"
-- site: Execution | ops.int.div
bind_transform Ground.Transforms.Numbers.divRem from Ground.divRem using "Proverb.CoreSpec.Prim.arith"
-- site: Execution | ops.int.variants
bind_transform Ground.Transforms.Numbers.flag from Ground.flag using "Proverb.CoreSpec.Prim.arith"
-- site: Execution | ops.int.convert
bind_transform Ground.Transforms.Numbers.convert from Ground.convert using "Proverb.CoreSpec.Prim.convert"
-- site: Execution | ops.result-facts
bind_transform Ground.Transforms.Numbers.remainder from Ground.remainder using "Proverb.CoreSpec.Prim.arith"
-- site: Execution | core.check.prim
bind_transform Ground.Transforms.Numbers.compare from Ground.compare using "Proverb.CoreSpec.Prim.cmp"
-- site: Ownership | types.class.copy
bind_transform Ground.Transforms.Ownership.copyDecl from Ground.Local.copyDecl using "Ground.Local.copyOK"
-- site: Ownership | types.class.discard.fields
bind_transform Ground.Transforms.Ownership.linearField from Ground.Local.linearField using "Ground.Local.fieldsOK"
-- site: Ownership | types.class.logical
bind_transform Ground.Transforms.Ownership.logicalFields from Ground.Local.logicalFields using "Ground.Local.logicOK"
-- site: Ownership | types.class.default
bind_transform Ground.Transforms.Ownership.unmarked from Ground.Local.unmarked using "Ground.Local.classify"
-- site: Ownership | values.local
bind_transform Ground.Transforms.Ownership.assignOnce from Ground.Local.assignOnce using "Ground.Local.lower"
-- site: Ownership | values.modes
bind_transform Ground.Transforms.Ownership.passing from Ground.Local.passing using "Ground.Local.lower"
-- site: Ownership | values.drop
bind_transform Ground.Transforms.Ownership.cleanup from Ground.Local.cleanup using "Ground.Local.finish"
-- site: Ownership | elab.table
bind_transform Ground.Transforms.Ownership.complete from Ground.Local.complete using "Ground.Local.check"
-- site: Ownership | elab.deterministic
bind_transform Ground.Transforms.Ownership.unique from Ground.Local.unique using "evidence"
-- site: Ownership | types.class.discard
bind_transform Ground.Transforms.Ownership.linearOnce from Ground.Local.linearOnce using "evidence"
-- site: Ownership | core.check.copy
bind_transform Ground.Transforms.Ownership.copy from Ground.Local.copy using "Ground.Local.update"
-- site: Ownership | core.check.move
bind_transform Ground.Transforms.Ownership.move from Ground.Local.move using "Ground.Local.update"
-- site: Ownership | core.check.assign
bind_transform Ground.Transforms.Ownership.assign from Ground.Local.assign using "Ground.Local.update"
-- site: Ownership | core.check.end
bind_transform Ground.Transforms.Ownership.close from Ground.Local.close using "Ground.Local.core"
-- site: Erasure | core.dyn.erasure
bind_transform Ground.Transforms.Ownership.erasure from Ground.Local.erasure using "Ground.Local.run"
-- site: Core checking | core.syntax.types
bind_transform Ground.Transforms.Widths.targetWidth from Ground.targetWidth using "Ground.admit"
-- site: Ownership | values.open.join
bind_transform Ground.Transforms.Branch.merge_iff from Ground.Branch.merge_iff using "Ground.Branch.merge"
-- site: Elaboration | elab.join
bind_transform Ground.Transforms.BranchSemantics.preserves from Ground.Branch.preserves using "Ground.Branch.verify"
-- site: Elaboration | elab.join.value
bind_transform Ground.Transforms.BranchSemantics.branchValue from Ground.Branch.branchValue using "Ground.Branch.run"
-- site: Erasure | types.class.discard
bind_transform Ground.Transforms.Conservation.linearCount from Ground.Branch.linearCount using "Ground.Branch.run"

-- site: Name resolution | mod.coherence.orphan
bind_stage Ground.Transforms.Existing.orphanStage from Ground.orphanStage via Ground.Stage.toReference

-- site: Source typing | types.class.copy types.class.default types.class.logical types.class.discard.fields
bind_stage Ground.Transforms.Contract.typing from Ground.Local.typing via Ground.Stage.toReference

-- site: Elaboration | values.local values.open.move core.check.end
bind_stage Ground.Transforms.Contract.elaboration from Ground.Local.elaboration via Ground.Stage.toReference

-- site: Elaboration | types.class.copy values.local core.check.end
bind_stage Ground.Transforms.Contract.compile from Ground.Local.compile via Ground.Stage.toReference

-- site: Ownership | values.open.join
bind_stage Ground.Transforms.Branch.stage from Ground.Branch.stage via Ground.Stage.toReference

-- site: Ownership | types.class.discard
bind_stage Ground.Transforms.Branch.close from Ground.Branch.close via Ground.Stage.toReference

-- site: Elaboration | values.open.join elab.join types.class.discard
bind_stage Ground.Transforms.Branch.compile from Ground.Branch.compile via Ground.Stage.toReference

open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    if (`Ground.Transforms).isPrefixOf name then
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unapproved axiom {ax}"

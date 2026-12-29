import Reference.Parse.Grammar
import Reference.Resolve
import Reference.Check
import Reference.Organization.Packages
import Proverb.CoreSpec.IRRun

/- Candidate stage boundaries. The concrete adapters below are typechecked,
   not certified. No opaque constants stand in for missing implementations. -/
namespace Ground.Ports
open Reference Proverb.CoreSpec

inductive Result (α ε : Type) where
  | ok (value : α)
  | rejected (diagnostics : ε)
  | gap (why : String)

structure Source where
  path : String
  bytes : ByteArray
  block : Option String := none

structure Tokens extends Source where
  items : Array Parse.Tok

def lex (src : Source) : Result Tokens (Array Parse.LexError) :=
  let (tokens, errors, covered) := Parse.lex src.bytes
  if !covered then .gap "identifier outside reference"
  else if errors.isEmpty then .ok ⟨src, tokens⟩ else .rejected errors

def parse (ts : Tokens) : Result SFile Parse.Grammar.PErr :=
  match Parse.Grammar.parse ts.bytes ts.items with
  | .error err => .rejected err
  | .ok tree =>
    let elems := tree.map fun e => (⟨e.kind, e.token, e.start, e.stop, e.next⟩ : Elem)
    .ok ⟨ts.path, ts.bytes, elems, lineStarts ts.bytes, ts.block⟩

-- The driver can call lex and parse on demand when selection discovers a file.
structure Crate where
  identity : String
  root : String
  options : Organization.Configuration
  dependencies : Array Organization.Edge

-- Start at a resolved manifest snapshot. Supply roots, configuration and
-- target facts from the build, never from this Lean process's environment.
structure CrateInput where
  identity : String
  root : String
  options : Organization.Configuration
  declarations : Array Organization.Declaration
  context : Organization.Context

structure BuildInput where
  crates : Array CrateInput
  pointerBits : Nat
  align : Kernel.ScalarAlign
  reserved : Array (String × String)

structure Plan where
  crates : Array Crate
  pointerBits : Nat
  align : Kernel.ScalarAlign
  reserved : Array (String × String)

structure Selected where
  plan : Plan
  packages : Array SPackage

structure Origin where
  packageId : String
  path : String
  element : Nat

structure Expanded extends Selected where
  -- One entry per synthetic element, back to the selected source.
  origins : Array (Origin × Origin)

structure Resolved extends Expanded where
  files : Array Types.TFile
  bindings : Array Resolve.FileResult

-- Keep type/index data here. Today's FileResult.uses contains printed facts
-- for comparison, not enough information to serve as the elaborator's input.
structure Application where
  trait : Types.TraitApplication
  indices : Array Kernel.KTm
  assumptions : Array Kernel.Ev

structure Decision where
  site : Origin
  type : Types.Ty
  mode : Types.Mode
  indices : Array Kernel.KTm
  callee : Option Types.RDef
  evidence : Array Kernel.Ev

structure Typed extends Resolved where
  decisions : Array Decision

structure Goal where
  site : Origin
  program : Kernel.Program
  locals : List (String × Kernel.KTy)
  expected : Kernel.KTy

structure Elaborated where
  program : Kernel.Program
  -- Function identity and statement path in the generated Core tree.
  origins : Array ((String × List Nat) × Origin)

abbrev Diagnostic := Origin × String
abbrev Query (I O : Type) := I → Result O (Array Diagnostic)

-- Unimplemented joins are explicitly functions to supply. Trait search
-- and hole filling are queries in context, not once-per-file batch passes.
structure FrontEnd where
  plan : Query BuildInput Plan
  select : Query (Plan × Array SFile) Selected
  expand : Query Selected Expanded
  resolve : Query Expanded Resolved
  solve : Query (Resolved × Application) Kernel.Ev
  typecheck : (Query (Resolved × Application) Kernel.Ev) → Query Resolved Typed
  prove : Query Goal Kernel.KTm
  elaborate : Query Goal Kernel.KTm → Query Typed Elaborated

-- These are the current APIs to bridge to the proposed ones above.
def nameFacts (x : Expanded) : Array Resolve.FileResult × Array String :=
  Resolve.resolveAll x.packages x.plan.reserved

def typeFacts (x : Resolved) : Array Types.FileResult × Array String :=
  Types.checkAll x.files false x.plan.pointerBits

def checkTerm (g : Goal) (t : Kernel.KTm) : Except String Unit :=
  Kernel.check g.program g.locals t g.expected

-- This refinement records what actually ran. It does not assert soundness
-- with respect to the independent Core judgments.
abbrev Checked := {p : Kernel.Program // p.check = .ok ()}

def checkCore (x : Elaborated) : Chk Checked :=
  match h : x.program.check with
  | .error e => .error e
  | .ok () => .ok ⟨x.program, h⟩

def erase (p : Checked) (policy : Erase.Specialization) : Except Erase.EraseError Erase.IProgram :=
  Erase.link p.val policy

def runCore (p : Checked) (fuel : Nat) : Run.Outcome := Run.run p.val "main" fuel
def runIR (p : Erase.IProgram) (fuel : Nat) : Run.Outcome := IRRun.run p fuel

-- The comparison domain here is main() returning a single integer. Supply
-- the result type from the entry signature. Neither raw addresses nor exit
-- codes can stand in for the mathematical value of an arbitrary result.
inductive Observation where
  | returned (value : Int)
  | aborted
  deriving BEq

abbrev Observed := Result Observation Empty

def observe : Run.Outcome → Observed
  | .returned [.int n] => .ok (.returned n)
  | .returned _ => .gap "unsupported entry result"
  | .aborted => .ok .aborted
  | .stuck why => .gap why
  | .outOfFuel => .gap "out of fuel"

def agrees : Observed → Observed → Bool
  | .ok a, .ok b => a == b
  | _, _ => false

structure Target where
  triple : String
  abi : String
  profile : String

-- Supply an independent IR judgment and an image type per backend
-- (e.g. linked bytes for AOT, a loaded entry handle for JIT). Execution
-- includes ABI decoding. Unsupported targets and tool failures are gaps.
structure Backend (wellFormed : Target → Erase.IProgram → Prop) (Image : Target → Type) where
  validate : (t : Target) → (p : Erase.IProgram) → Result (PLift (wellFormed t p)) String
  build : (t : Target) → {p : Erase.IProgram // wellFormed t p} → Result (Image t) String
  execute : (t : Target) → Image t → Erase.IType → Observed

end Ground.Ports

import Lean

/-! Source selection and test discovery for RFC 0006. Inputs represent parsed,
well-formed syntax. Nothing consults host state or elaborates excluded code. -/
namespace Reference.Organization

-- spec: cfg.predicate
inductive Atom where
  | flag (name : String)
  | value (key value : String)
  deriving BEq, Repr, Inhabited, Lean.FromJson, Lean.ToJson

-- spec: cfg.predicate
inductive Predicate where
  | literal (value : Bool)
  | atom (option : Atom)
  | all (children : List Predicate)
  | any (children : List Predicate)
  | not (child : Predicate)
  deriving BEq, Repr, Inhabited, Lean.FromJson, Lean.ToJson

structure Configuration where
  declared : List Atom
  enabled : List Atom
  deriving Repr, Lean.FromJson, Lean.ToJson

/-- Derive target family flags from the selected target's families. -/
-- spec: cfg.predicate
def targetFamilyOptions (families : List String) : List Atom :=
  families.flatMap fun name =>
    .value "target_family" name :: if name == "unix" || name == "windows" then [.flag name] else []

-- spec: cfg.predicate cfg.placement test.declaration
inductive SelectionError where
  | unknown (option : Atom)
  | badPlacement
  | invalidTest
  /-- `cfg.placement` (RFC 0050 C1′): a gate inside a signature -/
  | signatureGate
  deriving BEq, Repr, Lean.FromJson, Lean.ToJson

/-- Traverse every operand before evaluating the Boolean operation. In
particular a short-circuited operand still has to name a declared option. -/
-- spec: cfg.predicate
def evaluate (c : Configuration) : Predicate → Except SelectionError Bool
  | .literal b => .ok b
  | .atom a => if c.declared.contains a then .ok (c.enabled.contains a)
               else .error (.unknown a)
  | .not p => (! ·) <$> evaluate c p
  | .all ps => (·.all id) <$> ps.mapM (evaluate c)
  | .any ps => (·.any id) <$> ps.mapM (evaluate c)

/-- Whether a test is ignored: `#[test]`, `#[test(ignore)]` or
`#[test(ignore = "reason")]` (`test.selection`). -/
-- spec: test.selection
inductive Ignore where
  | no
  | yes (reason : Option String)
  deriving BEq, Repr, Inhabited

-- spec: cfg.predicate cfg.helpers test.inclusion
inductive Attribute where
  | cfg (condition : Predicate)
  | cfgAttr (condition : Predicate) (attrs : List Attribute)
  | test (ignore : Ignore)
  | path (file : String)
  deriving BEq, Repr, Inhabited

-- spec: cfg.placement
inductive Position where
  | module
  | function
  | localFunction
  | associatedFunction
  | logicalFunction
  | foreignFunction
  | item
  /-- a field of a declaration -/
  | field
  | variant
  | parameter
  | genericParameter
  | traitMember
  /-- an element of a tuple or function type outside a body -/
  | typeElement
  /-- a field of a struct literal, in a body -/
  | literalField
  | statement
  | expression
  | patternField
  | matchArm
  | contract
  deriving BEq, Repr

/-- The positions inside a signature, where configuration cannot gate:
a declaration that is selected is the one written. -/
-- spec: cfg.placement
def Position.inSignature : Position → Bool
  | .field | .variant | .parameter | .genericParameter | .traitMember | .typeElement => true
  | _ => false

/-- Whether an attribute is or supplies a `cfg`, whatever its condition. -/
-- spec: cfg.placement cfg.helpers
def Attribute.gates : Attribute → Bool
  | .cfg _ => true
  | .cfgAttr _ attrs => attrs.attach.any fun ⟨a, _⟩ => a.gates
  | _ => false

structure FunctionShape where
  genericParameters : Nat := 0
  ordinaryParameters : Nat := 0
  needsHarnessInput : Bool := false
  terminates : Bool := false
  deriving Repr

/-- Expand attributes in source order. Walk a nested `cfg_attr` even when it
contributes no attributes, so disabled forms cannot hide invalid predicates. -/
-- spec: cfg.helpers cfg.predicate
def expand (c : Configuration) : Attribute → Except SelectionError (List Attribute)
  | .cfg p => do
    let _ ← evaluate c p
    return [.cfg p]
  | .cfgAttr p attrs => do
    let enabled ← evaluate c p
    let attrs ← attrs.mapM (expand c)
    return if enabled then attrs.flatten else []
  | attr => .ok [attr]

structure Selection where
  attrs : List Attribute
  included : Bool
  deriving BEq, Repr

-- spec: cfg.helpers cfg.placement cfg.predicate test.inclusion
def selectAttributes (c : Configuration) (pos : Position) (attrs : List Attribute) :
    Except SelectionError Selection := do
  let written := attrs
  let attrs := (← attrs.mapM (expand c)).flatten
  if pos.inSignature && written.any (·.gates) then
    throw .signatureGate
  if pos == .contract && attrs.any (fun a => match a with | .cfg _ => true | _ => false) then
    throw .badPlacement
  let flags ← attrs.mapM fun a => match a with
    | .cfg p => evaluate c p
    | .test _ => evaluate c (.atom (.flag "test"))
    | _ => pure true
  return ⟨attrs, flags.all id⟩

/-- In a separated list the enclosing grammar owns its delimiters, not the
individual elements. A required slot cannot be left empty after selection. -/
-- spec: cfg.placement
def selectSlot (optional : Bool) (included : Bool) : Except SelectionError Bool :=
  if included || optional then .ok included else .error .badPlacement

/-- The nominal Termination check is an input from the type checker. The test
marker implies cfg(test) before this judgment; private tests are discoverable. -/
-- spec: test.declaration test.permissions test.inclusion
def discoverTest (pos : Position) (shape : FunctionShape) (selected : Selection) :
    Except SelectionError Bool :=
  if !selected.included || !selected.attrs.any (· matches .test _) then .ok false
  else if pos == .function && shape.genericParameters == 0 &&
      shape.ordinaryParameters == 0 && !shape.needsHarnessInput && shape.terminates then .ok true
  else .error .invalidTest

-- spec: cfg.selection cfg.helpers
inductive SourceForm where
  | form (pos : Position) (name : String) (attrs : List Attribute)
      (shape : FunctionShape) (children : List SourceForm)
  | cfgValue (condition : Predicate)
  deriving Repr

-- spec: cfg.selection test.inclusion
inductive SelectedForm where
  | form (pos : Position) (name : String) (attrs : List Attribute)
      (test : Bool) (children : List SelectedForm)
  | boolValue (value : Bool)
  deriving Repr

/-- Visit loaded children even when their parent is inactive. Semantic
registration uses the inherited selection, while predicate checks always run. -/
-- spec: cfg.selection cfg.helpers cfg.placement test.inclusion test.declaration
def selectForm (c : Configuration) (parentActive : Bool) :
    SourceForm → Except SelectionError (Option SelectedForm)
  | .cfgValue p => do
    let b ← evaluate c p
    return if parentActive then some (.boolValue b) else none
  | .form pos name attrs shape children => do
    let selected ← selectAttributes c pos attrs
    let selected := { selected with included := parentActive && selected.included }
    let children ← children.mapM (selectForm c selected.included)
    let test ← discoverTest pos shape selected
    return if selected.included then
      some (.form pos name selected.attrs test (children.filterMap id))
    else none

structure TestId where
  packageInstance : String
  targetKind : String
  target : String
  path : List String
  deriving BEq, Repr

-- spec: test.selection
inductive IgnoreMode where
  | ordinary | ignored | all
  deriving BEq, Repr

-- spec: test.selection
def matchesTest (id : TestId) (ignored : Bool) (mode : IgnoreMode)
    (filter : Option String) (exact : Bool) : Bool :=
  (mode == .all || (mode == .ignored) == ignored) &&
    filter.all (fun f => let name := String.intercalate "::" id.path
                         if exact then name == f else (name.splitOn f).length > 1 || f == "")

-- spec: test.termination
inductive TestReport where
  | passed
  | failed (diagnostic : String)
  deriving BEq, Repr

-- spec: test.isolation
inductive ChildExit where
  | success
  | failed
  | signaled
  | timedOut
  | spawnFailed
  deriving BEq, Repr

-- spec: test.isolation test.report
inductive OutcomeFrame where
  | absent
  | malformed
  | report (result : TestReport)
  deriving BEq, Repr

/-- The checked C bridge to the launcher carries an independent failure
tag. In particular, an error with code zero is still a failure. -/
-- spec: test.termination test.report
def numericReport : Option UInt32 → UInt32 × UInt32
  | none => (0, 0)
  | some code => (1, code)

/-- Numeric failures are encoded with one tag and four little-endian bytes. -/
-- spec: test.isolation test.report
def decodeTestFrame : List UInt8 → OutcomeFrame
  | [] => .absent
  | [80, 10] => .report .passed
  | [70, a, b, c, d] =>
    let code := a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))
    .report (.failed s!"error code {code}")
  | _ => .malformed

-- spec: test.isolation
inductive TestOutcome where
  | passed
  | failed (diagnostic : String)
  | infrastructureFailure
  deriving BEq, Repr

/-- A typed frame is emitted only after the report is consumed and cleanup has
finished. The transport parses bytes as absent, malformed or one exact report. -/
-- spec: test.isolation test.report
def childOutcome (exit : ChildExit) (frame : OutcomeFrame) : TestOutcome :=
  match exit, frame with
  | .success, .report .passed => .passed
  | .success, .report (.failed message) => .failed message
  | .success, _ => .failed "missing or malformed test outcome"
  | .timedOut, _ => .failed "timeout"
  | .spawnFailed, _ => .infrastructureFailure
  | _, _ => .failed "abnormal child exit"

/-- Each spooled stream independently keeps at most its displayed byte budget. -/
-- plumbing: bound bytes retained per stream for display without affecting the test verdict
def capturePrefix (limit : Nat) (bytes : List UInt8) : List UInt8 × Bool :=
  let retained := bytes.take limit
  (retained, retained.length < bytes.length)

/-- Given reported target outcomes, which target launches are permitted?
Individual children are finished by each target before reporting its outcome. -/
-- spec: test.isolation
def launchedTargets (noFailFast : Bool) : List (String × Bool) → List String
  | [] => []
  | (target, passed) :: rest =>
    target :: if passed || noFailFast then launchedTargets noFailFast rest else []

end Reference.Organization

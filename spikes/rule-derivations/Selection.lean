import Reference.Organization.Packages
import Reference.Organization.Builtins

/- Selection judgments about existing executable Lean reference functions.
   Configuration inputs are already parsed. No law assumes a host target. -/
namespace Ground
open Reference.Organization

-- A false left operand cannot hide an undeclared option on the right.
-- spec: cfg.predicate
theorem strictOptions (c : Configuration) (a : Atom) (h : c.declared.contains a = false) :
    evaluate c (.all [.literal false, .atom a]) = .error (.unknown a) := by
  simp [evaluate, List.mapM_cons, h]
  <;> rfl

-- Slot legality after removal, given the grammar's cardinality.
-- spec: cfg.placement
theorem slot (optional active : Bool) :
    selectSlot optional active = .ok active ↔ optional = true ∨ active = true := by
  cases optional <;> simp [selectSlot]

-- Even an inactive cfg_attr validates the predicate of a nested cfg.
-- spec: cfg.helpers
theorem nestedOption (c : Configuration) (p : Predicate) (e : SelectionError)
    (h : evaluate c p = .error e) :
    expand c (.cfgAttr (.literal false) [.cfg p]) = .error e := by
  rw [expand, evaluate, List.mapM_cons, expand, h]
  rfl

-- No file lookup error is observable for a disabled out-of-line module.
-- spec: cfg.selection
theorem inactiveModule (src child : List String) (name : String) (path : Option (List String))
    (files boundaries ancestors : List (List String)) :
    chooseFile false src child name path files boundaries ancestors = .ok none := by
  rfl

-- The optional switch can only remove an otherwise active edge.
-- spec: pkg.optional-dependencies
theorem activation (c : Context) (d : Declaration) :
    Declaration.active c {d with optional := true} = true ↔
    Declaration.active c {d with optional := false} = true ∧ d.activated = true := by
  simp [Declaration.active, and_assoc, and_left_comm, and_comm]

-- For a selected, unconditional development edge the test context is decisive.
-- spec: pkg.dev-dependencies
theorem development (r : Request) (testing : Bool) :
    Declaration.active ⟨.normal, testing⟩ {request := {r with kind := .development}} = testing := by
  cases testing <;> rfl

-- Matching an edge's platform never selects an omitted crate or vice versa.
-- spec: pkg.target-dependencies
theorem platform (c : Context) (d : Declaration) :
    Declaration.active c d = true →
    d.crateSelected = true ∧ d.platform = true := by
  simp [Declaration.active]
  grind

-- Single marker on a selected function. Termination is a nominal fact supplied by typing.
-- spec: test.declaration
theorem shape (p : Position) (f : FunctionShape) (i : Ignore) :
    discoverTest p f ⟨[.test i], true⟩ = .ok true ↔
    p = .function ∧ f.genericParameters = 0 ∧ f.ordinaryParameters = 0 ∧
    f.needsHarnessInput = false ∧ f.terminates = true := by
  have place : (p == .function) = true ↔ p = .function := by
    cases p <;> simp <;> decide
  simp [discoverTest, place, and_assoc]

-- Selection of a test, even with an ignore reason, follows the test flag.
-- spec: test.inclusion
theorem testFlag (c : Configuration) (i : Ignore)
    (h : c.declared.contains (.flag "test") = true) :
    selectAttributes c .function [.test i] =
      .ok ⟨[.test i], c.enabled.contains (.flag "test")⟩ := by
  have t : evaluate c (.atom (.flag "test")) = .ok (c.enabled.contains (.flag "test")) := by
    simp [evaluate, h]
  simp [selectAttributes, List.mapM_cons, expand, Position.inSignature, t,
    show (Position.function == Position.contract) = false from rfl, Bind.bind, Except.bind,
    pure, Except.pure]

-- Exact filtering and ignore modes inside an already selected target.
-- spec: test.selection
theorem filterExact (id : TestId) (ignored : Bool) (mode : IgnoreMode) (s : String) :
    matchesTest id ignored mode (some s) true = true ↔
      (mode = .all ∨ (mode = .ignored ↔ ignored = true)) ∧
      String.intercalate "::" id.path = s := by
  have m (x : IgnoreMode) : (mode == x) = true ↔ mode = x := by
    cases mode <;> cases x <;> simp <;> decide
  have eq : ((mode == .ignored) == ignored) = true ↔ (mode = .ignored ↔ ignored = true) := by
    rw [beq_iff_eq, Bool.eq_iff_iff, m]
  simp [matchesTest, eq, m]

-- A valid success frame and a successful process exit are both necessary.
-- spec: test.isolation
theorem passed (exit : ChildExit) (frame : OutcomeFrame) :
    childOutcome exit frame = .passed ↔ exit = .success ∧ frame = .report .passed := by
  cases frame with
  | report r => cases exit <;> cases r <;> simp [childOutcome]
  | _ => cases exit <;> simp [childOutcome]

-- Equality inputs occur exactly once, left to right. Messages are failure-only.
-- spec: builtin.assert
theorem equalityTrace (passed message : Bool) :
    assertionEvents true passed message =
      [.evaluateOperand 0, .evaluateOperand 1, .compare] ++
        (if passed then [] else
          if message then [.evaluateMessage, .formatFailure, .abort]
          else [.formatFailure, .abort]) := by
  cases passed <;> cases message <;> rfl

end Ground

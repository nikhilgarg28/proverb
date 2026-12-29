import Reference.Organization.Source
import Reference.Validity.Stage

/-! Selection over a supplied target and parsed syntax, filtering of discovered
tests, and decisions over completed child/target observations. The host supplies
the process observations, including whether startup succeeded. -/
namespace Reference.Validity.Testing
open Reference.Organization

-- spec: cfg.predicate
def Family (families : List String) : Atom → Prop
  | .value key v => key = "target_family" ∧ v ∈ families
  | .flag name => (name = "unix" ∨ name = "windows") ∧ name ∈ families

-- spec: cfg.predicate
theorem family_iff (families : List String) (a : Atom) :
    a ∈ targetFamilyOptions families ↔ Family families a := by
  rw [targetFamilyOptions, List.mem_flatMap]
  cases a <;> simp [Family, List.mem_ite_nil_right] <;> grind

/-- Given a grammar slot with a known minimum cardinality, the only illegal
result is an empty required slot. The operation cannot insert a missing form. -/
-- spec: cfg.placement
theorem slot_iff (optional present result : Bool) :
    selectSlot optional present = .ok result ↔
    result = present ∧ (optional = false → present = true) := by
  cases optional <;> cases present <;> cases result <;> simp [selectSlot]

-- spec: cfg.placement
theorem slot_error (optional present : Bool) :
    selectSlot optional present = .error .badPlacement ↔
    optional = false ∧ present = false := by
  cases optional <;> cases present <;> simp [selectSlot]

/-- Join the existing success and error claims into one diagnostic-producing
site. Other selection errors belong to different checks. -/
-- spec: cfg.placement
def slotStage : Stage (Bool × Bool) Bool SelectionError where
  check i := selectSlot i.1 i.2
  valid i output := output = i.2 ∧ (i.1 = false → i.2 = true)
  rejects i e := e = .badPlacement ∧ i.1 = false ∧ i.2 = false
  accepts i output := slot_iff i.1 i.2 output
  errors i e := by
    cases e with
    | badPlacement => simpa using slot_error i.1 i.2
    | _ => simp [selectSlot]; split <;> simp

-- spec: test.selection
def Included (ignored : Bool) : IgnoreMode → Prop
  | .ordinary => ignored = false
  | .ignored => ignored = true
  | .all => True

/-- Target selection and discovery are prior inputs. The path here uses
the module separator. Infix includes both endpoints and the empty string. -/
-- spec: test.selection
def Matches (id : TestId) (exact : Bool) : Option String → Prop
  | none => True
  | some f =>
    let path := String.intercalate "::" id.path
    if exact then path = f else f.toList <:+: path.toList

-- spec: test.selection
theorem matches_iff (id : TestId) (ignored : Bool) (mode : IgnoreMode)
    (filter : Option String) (exact : Bool) :
    matchesTest id ignored mode filter exact = true ↔
    Included ignored mode ∧ Matches id exact filter := by
  rw [matchesTest, Bool.and_eq_true]
  apply and_congr
  · cases mode <;> cases ignored <;> simp only [Included] <;> decide
  · cases filter <;> cases exact <;> simp [Matches, Option.all]

/-- The private transport may choose any failure tag distinct from success.
In particular the numeric payload alone cannot establish success. -/
-- spec: test.termination test.report
theorem numeric_iff (code : Option UInt32) :
    (numericReport code).1 = (numericReport none).1 ↔ code = none := by
  cases code <;> simp [numericReport]

-- spec: test.termination test.report
theorem numeric_payload (code : UInt32) : (numericReport (some code)).2 = code := by
  rfl

/-- Here a successful exit includes completion of conversion and cleanup.
Transport and process failures cannot be rescued by a good report. -/
-- spec: test.isolation test.report
theorem pass_iff (exit : ChildExit) (frame : OutcomeFrame) :
    childOutcome exit frame = .passed ↔ exit = .success ∧ frame = .report .passed := by
  cases exit <;> cases frame <;> simp [childOutcome] <;> split <;> simp_all

-- spec: test.isolation test.report
theorem failure_iff (exit : ChildExit) (frame : OutcomeFrame) :
    (∃ diagnostic, childOutcome exit frame = .failed diagnostic) ↔
    exit ≠ .spawnFailed ∧ (exit ≠ .success ∨ frame ≠ .report .passed) := by
  cases exit <;> cases frame <;> simp [childOutcome] <;> split <;> simp_all

-- spec: test.isolation test.report
theorem failure_detail (message : String) :
    childOutcome .success (.report (.failed message)) = .failed message := rfl

-- spec: test.isolation
theorem launch_error (exit : ChildExit) (frame : OutcomeFrame) :
    childOutcome exit frame = .infrastructureFailure ↔ exit = .spawnFailed := by
  cases exit <;> cases frame <;> simp [childOutcome] <;> split <;> simp_all

/-- The wire format is private. This theorem identifies the exact success
frame for the present decoder, including the absence of trailing data.
No particular choice of magic bytes is required by the language. -/
-- spec: test.isolation test.report
theorem transport_pass (exit : ChildExit) (bytes : List UInt8) :
    childOutcome exit (decodeTestFrame bytes) = .passed ↔
      exit = .success ∧ bytes = [80, 10] := by
  rw [pass_iff]
  apply and_congr_right
  intro _
  unfold decodeTestFrame
  split <;> simp_all <;> grind

/-- A left-to-right derivation over the potential target results. It stops at
the first failure under the default policy. The suffix need not be evaluated. -/
-- spec: test.isolation
inductive Launch (keepGoing : Bool) : List (String × Bool) → List String → Prop where
  | done : Launch keepGoing [] []
  | next : Launch keepGoing rest names →
      Launch keepGoing ((name, true) :: rest) (name :: names)
  | stop : keepGoing = false → Launch keepGoing ((name, false) :: rest) [name]
  | continueAfterFailure : keepGoing = true → Launch keepGoing rest names →
      Launch keepGoing ((name, false) :: rest) (name :: names)

-- spec: test.isolation
theorem launch_iff (keepGoing : Bool) (targets : List (String × Bool)) (names : List String) :
    launchedTargets keepGoing targets = names ↔ Launch keepGoing targets names := by
  constructor
  · rintro rfl
    induction targets with
    | nil => exact .done
    | cons target rest ih =>
      rcases target with ⟨name, passed⟩
      cases passed
      · cases keepGoing
        · exact .stop rfl
        · exact .continueAfterFailure rfl ih
      · exact .next ih
  · intro h
    induction h with
    | done => rfl
    | next _ ih => simp [launchedTargets, ih]
    | stop h => simp [launchedTargets, h]
    | continueAfterFailure h _ ih => subst keepGoing; simp [launchedTargets, ih]

#guard matchesTest ⟨"p", "bin", "t", ["a", "β"]⟩ false .ordinary (some ":β") false
#guard matchesTest ⟨"p", "bin", "t", ["a", "β"]⟩ true .all (some "") false
#guard !matchesTest ⟨"p", "bin", "t", ["a", "β"]⟩ false .ignored none false
#guard !matchesTest ⟨"p", "bin", "t", ["a", "β"]⟩ true .ignored (some "β") true
#guard matchesTest ⟨"p", "bin", "t", ["a", "β"]⟩ true .ignored (some "a::β") true

end Reference.Validity.Testing

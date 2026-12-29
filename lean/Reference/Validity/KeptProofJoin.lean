import Reference.Validity.KeptProofHistory

/-! Check every assignment, even on an edge which leaves. Check the
continuation at each arriving history. A query is the whole named
proposition or a projection through conjunctions that the ordinary
fact judgment has exposed. Conjunctions use LoopExitEarlier's key. -/
namespace Reference.Validity.KeptProofJoin
open KeptProofWalk KeptProofHistory VersionRead VersionPath JoinFactFresh

-- spec: logic.kept
inductive Part : Fact → Fact → Prop where
  | whole : Part p p
  | left : Part a q → Part (JoinFactExamples.both 43 a b) q
  | right : Part b q → Part (JoinFactExamples.both 43 a b) q

-- spec: logic.kept
structure Arm where
  actions : List Action
  arrives : Bool

variable (p : Fact)

-- spec: logic.kept
structure Request where
  after : List Action
  question : Fact
  allowed : Part p question

variable (s : Frame) (r : Request p)

-- spec: logic.kept
def Allowed (a : Arm) :=
  ∃ u, Trace p s a.actions u ∧
    (a.arrives = true → ∃ t, Trace p u r.after t ∧
      read t.saved r.question = read t.now r.question)

-- spec: logic.kept
def checkArm (a : Arm) : Bool :=
  match walk p s a.actions with
  | .error _ => false
  | .ok u =>
    if a.arrives then
      match walk p u r.after with
      | .error _ => false
      | .ok t => decide (read t.saved r.question = read t.now r.question)
    else true

-- spec: logic.kept
theorem checked (a : Arm) : checkArm p s r a = true ↔ Allowed p s r a := by
  simp only [checkArm,Allowed,← walked]
  cases walk p s a.actions with
  | error => simp
  | ok u => cases a.arrives <;> cases h : walk p u r.after <;> simp [h]

-- spec: logic.kept
def result (xs : List Arm) (q : Fact) : Option Fact :=
  if xs.any Arm.arrives then some q else none

-- spec: logic.kept
def join (xs : List Arm) : Except Unit (Option Fact) :=
  if xs.all (checkArm p s r) then .ok (result xs r.question) else .error ()

-- spec: logic.kept
def Valid (xs : List Arm) (out : Option Fact) :=
  (∀ a ∈ xs, Allowed p s r a) ∧
    ((∃ a ∈ xs, a.arrives = true) ∧ some r.question = out ∨
      (¬∃ a ∈ xs, a.arrives = true) ∧ none = out)

-- spec: logic.kept
theorem joined (xs : List Arm) (out : Option Fact) :
    join p s r xs = .ok out ↔ Valid p s r xs out := by
  simp only [join,guard_success,List.all_eq_true,checked,Except.ok.injEq,Valid,result]
  simp only [← List.any_eq_true]
  split <;> simp_all

-- spec: logic.kept
def stage := Stage.ofDecision (join p s r) (Valid p s r) (joined p s r)

-- spec: logic.kept
theorem order (xs ys : List Arm) (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    join p s r xs = join p s r ys := by
  have b : xs.all (checkArm p s r) = ys.all (checkArm p s r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,same]
  have c : xs.any Arm.arrives = ys.any Arm.arrives := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,same]
  rw [join,join,b,result,result,c]

-- spec: logic.kept logic.version
theorem history (ws : List Place) (start : s.now = run s.saved ws)
    (ok : join p s r xs = .ok out) (a : Arm) (m : a ∈ xs) (arrives : a.arrives = true) :
    Stable (pending (pending ws a.actions) r.after) r.question := by
  obtain ⟨_,first,h⟩ := ((joined ..).mp ok).1 a m
  obtain ⟨_,last,equal⟩ := h arrives
  exact (usable last _ (clock first ws start) _).mp equal

end Reference.Validity.KeptProofJoin

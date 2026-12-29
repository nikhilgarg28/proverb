import Reference.Validity.ProofBlock

/-! Interpret the checked judgments and quantify over arbitrary
sequences of successful bindings. Facts can discharge obligations
through ordinary proof rules. They confer no new opening permission
and cannot change how two terms compare for written unfolding. -/
namespace Reference.Validity.ProofUse
open EquationPattern EquationValue ProofBlock
open SignatureCall (Frame)
open WrittenConversion (Mode)

-- spec: logic.unfold.scope logic.eq.use
structure Model where
  equal : Expr → Expr → Prop
  laws : WrittenEvidence.Congruence equal
  holds : Expr → Prop
  identity : ∀ a b, holds (same a b) ↔ equal a b
  respects : ∀ a b, equal a b → holds a → holds b

-- spec: logic.unfold.scope
def requests : Term → List WrittenEquality.Pair
  | .take _ | .call .. => []
  | .equation p => [p]
  | .bind a b => requests a ++ requests b
  | .exit _ body => requests body

-- Only the instances checked in this program need a meaning.
-- spec: logic.unfold.scope
def Supplies (m : Model) (f : Frame) (ps : List WrittenEquality.Pair) :=
  ∀ p ∈ ps, ∀ out, WrittenCheck.Valid f p out →
    ∀ r ∈ WrittenEquation.receipts out, m.equal r.equation.left r.equation.right

-- spec: logic.unfold.scope logic.eq.use
theorem sound (m : Model) (f : Frame) (facts : List Expr) (t : Term)
    (checked : Supplies m f (requests t)) (q : Expr) (ok : Proves f facts t q)
    (prior : ∀ a ∈ facts, m.holds a) : m.holds q := by
  induction ok with
  | take h => exact prior _ (List.mem_of_getElem? h)
  | equation yes =>
    exact (m.identity ..).mpr (WrittenEvidence.sound m.equal m.laws _ _ _ _
      (WrittenEquation.connects _ _ _ yes) (checked _ (.head _) _ yes))
  | call args app =>
    exact EquationValue.sound m.equal m.laws m.holds m.identity m.respects _ _ _
      ((applied ..).mpr app) (fun a h => prior _ (from_stack _ _ _ args a h))
  | bind _ _ l r =>
    apply r (fun p mem => checked p (List.mem_append_right _ mem))
    intro a h
    rcases List.mem_cons.mp h with rfl|tail
    · exact l (fun p mem => checked p (List.mem_append_left _ mem)) prior
    · exact prior _ tail
  | exit _ _ ih => exact ih checked prior

-- spec: logic.unfold.scope
structure State where
  frame : Frame
  facts : List Expr

-- spec: logic.unfold.scope
def retain (mode : Mode) (t : Term) (s : State) : Except Unit State :=
  (run s.frame mode s.facts t).map fun q => {s with facts := q :: s.facts}

-- spec: logic.unfold.scope
def Adds (t : Term) (s u : State) :=
  u.frame = s.frame ∧ ∃ q, Proves s.frame s.facts t q ∧ u.facts = q :: s.facts

-- spec: logic.unfold.scope
theorem retained (mode : Mode) (t : Term) (s u : State) :
    retain mode t s = .ok u ↔ Adds t s u := by
  rcases u with ⟨f,xs⟩
  simp only [retain,Adds,← accepted _ mode]
  cases run s.frame mode s.facts t <;> simp [Except.map,eq_comm]

-- spec: logic.unfold.scope
theorem rejected (mode : Mode) (t : Term) (s : State) (e : Unit) :
    retain mode t s = .error e ↔ ¬ ∃ q, Proves s.frame s.facts t q := by
  rw [retain,← ProofBlock.rejected _ mode _ _ e]
  cases run s.frame mode s.facts t <;> simp [Except.map]

-- spec: logic.unfold.scope
def stage (mode : Mode) (t : Term) : Stage State State Unit :=
  ⟨Adds t,fun s _ => ¬ ∃ q, Proves s.frame s.facts t q,retain mode t,
    retained mode t,rejected mode t⟩

-- spec: logic.unfold.scope
inductive Sequence : State → List Term → State → Prop where
  | start : Sequence s [] s
  | next : Adds t s u → Sequence u ts v → Sequence s (t :: ts) v

-- spec: logic.unfold.scope
theorem stack (s u : State) (ts : List Term) (steps : Sequence s ts u) :
    u.frame = s.frame ∧ ∃ qs, qs.length = ts.length ∧ u.facts = qs ++ s.facts := by
  induction steps with
  | start => exact ⟨rfl,[],rfl,rfl⟩
  | next added _ ih =>
    obtain ⟨same,q,_,out⟩ := added
    obtain ⟨frame,qs,len,eq⟩ := ih
    exact ⟨frame.trans same,qs ++ [q],by simp [len],by rw [eq,out,List.append_assoc]; rfl⟩

-- spec: logic.unfold.scope logic.eq.use
theorem valid (m : Model) (s u : State) (ts : List Term) (steps : Sequence s ts u)
    (supplies : Supplies m s.frame (ts.flatMap requests)) (prior : ∀ a ∈ s.facts, m.holds a) :
    ∀ a ∈ u.facts, m.holds a := by
  induction steps with
  | start => exact prior
  | next added _ ih =>
    obtain ⟨same,q,ok,out⟩ := added
    apply ih (by rw [same]; exact fun p mem => supplies p (List.mem_append_right _ mem))
    rw [out]
    intro a h
    rcases List.mem_cons.mp h with rfl|tail
    · exact sound _ _ _ _ (fun p mem => supplies p (List.mem_append_left _ mem)) _ ok prior
    · exact prior _ tail

-- spec: logic.unfold.scope logic.unfold.privacy
theorem stable (s u : State) (ts : List Term) (steps : Sequence s ts u)
    (w : OpeningScope.Written) (p : NameGrant.Path) (a : OpeningAccess.Target) :
    let now := SignatureCall.scope u.frame
    let before := SignatureCall.scope s.frame
    OpeningScope.canWrite now w = OpeningScope.canWrite before w ∧
    OpeningScope.grant now p = OpeningScope.grant before p ∧
    OpeningAccess.permits now.caller a = OpeningAccess.permits before.caller a := by
  rw [(stack _ _ _ steps).1]
  exact ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open
theorem comparison (s u : State) (ts : List Term) (steps : Sequence s ts u)
    (p : WrittenEquality.Pair) :
    WrittenCheck.verify u.frame p = WrittenCheck.verify s.frame p := by
  rw [(stack _ _ _ steps).1]

-- spec: logic.unfold.scope
theorem escape (mode : Mode) (s u : State) (b : ProofBoundary.Boundary) (body : Term)
    (step : retain mode (.exit b body) s = .ok u) :
    u.facts = b.expected :: s.facts ∧ ProofBoundary.Allowed b b.expected := by
  obtain ⟨_,q,ok,eq⟩ := (retained ..).mp step
  cases ok with
  | exit _ allowed => rw [← allowed.1]; exact ⟨eq,allowed⟩

end Reference.Validity.ProofUse

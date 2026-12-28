import Reference.Validity.StrategyGoal

/-! RFC 0101 as amended by RFC 0120. The surrounding typing judgment
supplies the evaluated expected type and the facts available to a hole.
An explicit argument has already been classified as a proof or a
strategy. Elaboration of that argument is a later judgment. -/
namespace Reference.Validity.ProofDue
open StrategyTerm StrategyGoal
variable {A : Type}

-- spec: logic.prove.due
inductive Expected where
  | absent
  | other
  | proof (proposition : Source)

-- spec: logic.prove.due
inductive Slot (A : Type) where
  | omitted
  | blank
  | written (value : A)

-- spec: logic.prove.due
structure Request (A : Type) where
  expected : Expected
  facts : List Fact
  slot : Slot A

-- spec: logic.prove.due logic.prove.strategy
structure Obligation (A : Type) where
  goal : Goal
  value : A

-- spec: logic.prove.due
inductive Error where
  | noProofDue
  | writeHole

-- spec: logic.prove.due
inductive Priority where
  | slot | expected

-- spec: logic.prove.due logic.strategy.goal
def explicit (p : Source) (facts : List Fact) (a : A) : Obligation A :=
  ⟨present ⟨p,facts⟩,a⟩

-- spec: logic.prove.due
def expand (policy : Priority) (r : Request A) : Except Error (Obligation A) :=
  match r.expected, r.slot with
  | .proof p, .written a => .ok (explicit p r.facts a)
  | .proof _, _ => .error .writeHole
  | _, .written _ => .error .noProofDue
  | _, _ => .error (match policy with | .slot => .writeHole | .expected => .noProofDue)

-- spec: logic.prove.due logic.strategy.goal
def Valid (r : Request A) (out : Obligation A) :=
  r.expected = .proof out.goal.proposition ∧ Put r.facts out.goal.facts ∧
    r.slot = .written out.value

-- spec: logic.prove.due
def Missing (r : Request A) := r.expected = .absent ∨ r.expected = .other

-- spec: logic.prove.due
def Redundant (r : Request A) := r.slot = .omitted ∨ r.slot = .blank

-- spec: logic.prove.due
def Rejects (policy : Priority) (r : Request A) : Error → Prop
  | .noProofDue => Missing r ∧ (policy = .expected ∨ ¬ Redundant r)
  | .writeHole => Redundant r ∧ (policy = .slot ∨ ¬ Missing r)

-- spec: logic.prove.due logic.strategy.goal
theorem expanded (policy : Priority) (r : Request A) (out : Obligation A) :
    expand policy r = .ok out ↔ Valid r out := by
  rcases r with ⟨e,f,s⟩
  rcases out with ⟨⟨p,fs⟩,a⟩
  cases e <;> cases s <;>
    simp [expand,Valid,explicit,present,← StrategyGoal.order,and_assoc]

-- spec: logic.prove.due
theorem errors (policy : Priority) (r : Request A) (err : Error) :
    expand policy r = .error err ↔ Rejects policy r err := by
  rcases r with ⟨e,f,s⟩
  cases err <;> cases policy <;> cases e <;> cases s <;>
    simp [expand,Rejects,Missing,Redundant]

-- spec: logic.prove.due
def stage (A : Type) (policy : Priority) : Stage (Request A) (Obligation A) Error :=
  ⟨Valid,Rejects policy,expand policy,expanded policy,errors policy⟩

-- spec: logic.prove.due
theorem failure (policy : Priority) (r : Request A) :
    (∃ err, Rejects policy r err) ↔ Missing r ∨ Redundant r := by
  constructor
  · rintro ⟨_|_,bad⟩
    · exact .inl bad.1
    · exact .inr bad.1
  · intro h
    have disjoint : ¬ ∃ out, Valid r out := by
      rintro ⟨out,he,_,hs⟩
      simp [Missing,Redundant,he,hs] at h
    exact ((stage A policy).total r).resolve_left disjoint

-- spec: logic.prove.due logic.strategy.goal
theorem same (policy : Priority) (p : Source) (facts : List Fact) (a : A) :
    expand policy ⟨.proof p,facts,.written a⟩ = .ok (explicit p facts a) ∧
    (explicit p facts a).goal = present ⟨p,facts⟩ := ⟨rfl,rfl⟩

-- spec: logic.prove.due
theorem agree (first second : Priority) (r : Request A) (u v : Obligation A)
    (left : expand first r = .ok u) (right : expand second r = .ok v) : u = v :=
  (stage A first).unique ((expanded ..).mp left) ((expanded ..).mp right)

end Reference.Validity.ProofDue

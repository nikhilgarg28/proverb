import Reference.Validity.CaptureFacts

/-! A concrete instance of the hole interface for the RFC's scalar
index tests. A goal is available as a branch/parameter fact or by
evaluating a known natural against a constant. The missing-bound case
also has a counterexample independent of this particular solver. -/
namespace Reference.Validity.CaptureBounds
open CaptureEvidence CaptureFacts VersionPath VersionRead
open StoredProof (Term)

-- spec: fn.capture.fact
def below (p : Place) (n : Nat) : Tree Place := .app (.app (.rigid 0) (.ref p)) (.rigid n)

-- spec: fn.capture.fact
abbrev Models := Place × Nat → Option Nat

-- spec: fn.capture.fact
def compute (m : Models) : Statement → Bool
  | .app (.app (.rigid 0) (.ref i)) (.rigid n) => (m i).any (fun v => decide (v < n))
  | _ => false

-- spec: fn.capture.fact
def Evaluates (m : Models) (q : Statement) :=
  ∃ i n v, q = .app (.app (.rigid 0) (.ref i)) (.rigid n) ∧ m i = some v ∧ v < n

-- spec: fn.capture.fact
theorem computed (m : Models) (q : Statement) :
    compute m q = true ↔ Evaluates m q := by
  constructor
  · unfold compute; split
    · next i n =>
      cases h : m i with
      | none => intro e; cases e
      | some v => exact fun e => ⟨_,_,_,rfl,h,of_decide_eq_true e⟩
    · intro h; cases h
  · rintro ⟨i,n,v,rfl,g,h⟩
    rw [compute,g]; exact decide_eq_true h

-- spec: fn.capture.fact
def find (m : Models) (facts : List Statement) (q : Statement) : Except Unit Term :=
  if facts.any (fun a => decide (a = q)) then .ok (.ordinary 0)
  else if compute m q then .ok (.ordinary 1)
  else .error ()

-- spec: fn.capture.fact
inductive Found (m : Models) (facts : List Statement) (q : Statement) : Term → Prop where
  | known : q ∈ facts → Found m facts q (.ordinary 0)
  | value : q ∉ facts → Evaluates m q → Found m facts q (.ordinary 1)

-- spec: fn.capture.fact
theorem found (m : Models) (facts : List Statement) (q : Statement) (t : Term) :
    find m facts q = .ok t ↔ Found m facts q t := by
  have known : facts.any (fun a => decide (a = q)) = true ↔ q ∈ facts := by
    simp only [List.any_eq_true,decide_eq_true_eq]
    exact ⟨by rintro ⟨a,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩
  constructor
  · unfold find; split
    · next p => intro e; cases e; exact .known (known.mp p)
    · next p =>
      split
      · next v => intro e; cases e; exact .value (fun h => p (known.mpr h)) ((computed ..).mp v)
      · intro e; cases e
  · intro h; cases h with
    | known p => rw [find,ite_eq_left (known.mpr p)]
    | value p v => rw [find,ite_eq_right (fun h => p (known.mp h)),ite_eq_left ((computed ..).mpr v)]

-- spec: fn.capture.fact
def stage (m : Models) (fs : List Statement) :=
  Stage.ofDecision (find m fs) (Found m fs) (found m fs)

-- spec: fn.capture.fact
def trueAt (value : Place × Nat → Nat) (q : Statement) := Evaluates (some ∘ value) q

-- spec: fn.capture.fact
theorem bound (v : Versions) (p : Place) (n : Nat) (value : Place × Nat → Nat) :
    trueAt value (read v (below p n)) ↔ value (p,v p) < n := by
  constructor
  · rintro ⟨i,k,x,e,r,h⟩
    cases e; cases r; exact h
  · intro h; exact ⟨_,_,_,rfl,rfl,h⟩

-- spec: fn.capture.fact
theorem counterexample (v : Versions) (p : Place) (n : Nat) :
    ¬∀ value, trueAt value (read v (below p n)) := by
  intro h; exact (Nat.lt_irrefl n) ((bound ..).mp (h (fun _ => n)))

-- spec: fn.capture.fact
theorem sound_site (v : Versions) (m : Models) (fs : List Statement)
    (names : Nat → Option Statement) (value : Place × Nat → Nat)
    (model : ∀ i k, m i = some k → value i = k)
    (known : ∀ q ∈ fs, trueAt value q)
    (given : ∀ h q, names h = some q → trueAt value q) :
    Sound ⟨v,names,stage m fs⟩ (trueAt value) := by
  refine ⟨?_,given⟩
  intro q t ok
  change Found m fs q t at ok
  cases ok with
  | known p => exact known q p
  | value _ e =>
    obtain ⟨i,n,k,rfl,h,lt⟩ := e
    exact ⟨_,_,_,rfl,congrArg some (model i k h),lt⟩

end Reference.Validity.CaptureBounds

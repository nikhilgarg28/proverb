import Reference.Validity.LoopExitGuard

/-! Direct proof goals over projected Boolean facts. This fragment
treats opaque tests as atoms. It never infers a disjunction from the
denial of a conjunction. Extra hypotheses can discharge one of the
conjuncts separately. -/
namespace Reference.Validity.LoopExitGoal
open LoopExitGuard JoinFactFresh

-- spec: logic.facts.loop-exit logic.hole.fact
def Given (Γ : List Signed) (t : Signed) :=
  ∃ s ∈ Γ, Reads s.1 s.2 t

-- spec: logic.facts.loop-exit logic.hole.fact
def given (Γ : List Signed) (t : Signed) : Bool :=
  Γ.any fun s => (project s.1 s.2).any fun r => decide (r = t)

-- spec: logic.facts.loop-exit logic.hole.fact
theorem given_iff (Γ : List Signed) (t : Signed) : given Γ t = true ↔ Given Γ t := by
  simp only [given,List.any_eq_true,decide_eq_true_eq,exists_eq_right,projected,Given]

-- spec: logic.facts.loop-exit logic.hole.fact
inductive Goal (Γ : List Signed) : Guard → Prop where
  | direct : Given Γ (true,p) → Goal Γ p
  | denied : Given Γ (false,p) → Goal Γ (.neg p)
  | both : Goal Γ p → Goal Γ q → Goal Γ (.both p q)
  | eitherL : Goal Γ p → Goal Γ (.either p q)
  | eitherR : Goal Γ q → Goal Γ (.either p q)

-- spec: logic.facts.loop-exit logic.hole.fact
def search (Γ : List Signed) (p : Guard) : Bool :=
  given Γ (true,p) || match p with
  | .atom _ => false
  | .neg a => given Γ (false,a)
  | .both a b => search Γ a && search Γ b
  | .either a b => search Γ a || search Γ b

-- spec: logic.facts.loop-exit logic.hole.fact
theorem searched (Γ : List Signed) (p : Guard) : search Γ p = true ↔ Goal Γ p := by
  constructor
  · induction p with
    | atom => simp only [search,Bool.or_false,given_iff]; exact .direct
    | neg =>
      rw [search,Bool.or_eq_true,given_iff,given_iff]
      exact fun h => h.elim Goal.direct Goal.denied
    | both _ _ l r =>
      rw [search,Bool.or_eq_true,given_iff,Bool.and_eq_true]
      exact fun h => h.elim Goal.direct (fun g => .both (l g.1) (r g.2))
    | either _ _ l r =>
      rw [search,Bool.or_eq_true,given_iff,Bool.or_eq_true]
      exact fun h => h.elim Goal.direct
        (fun g => g.elim (fun z => .eitherL (l z)) (fun z => .eitherR (r z)))
  · intro h
    induction h with
    | direct m => rw [search.eq_def,(given_iff ..).mpr m,Bool.true_or]
    | denied m => rw [search,(given_iff ..).mpr m,Bool.or_true]
    | both _ _ l r => rw [search,l,r,Bool.and_true,Bool.or_true]
    | eitherL _ l => rw [search,l,Bool.true_or,Bool.or_true]
    | eitherR _ r => rw [search,r,Bool.or_true,Bool.or_true]

-- spec: logic.facts.loop-exit logic.hole.fact
theorem sound (ρ : Fact → Bool) (facts : ∀ s ∈ Γ, Holds ρ s)
    (h : Goal Γ p) : value ρ p = true := by
  induction h with
  | direct m =>
    obtain ⟨s,z,r⟩ := m
    exact LoopExitGuard.sound ρ r (facts s z)
  | denied m =>
    obtain ⟨s,z,r⟩ := m
    have h : value ρ _ = false := LoopExitGuard.sound ρ r (facts s z)
    rw [value,h]; rfl
  | both _ _ a b => simp only [value,a,b,Bool.and_true]
  | eitherL _ a => simp only [value,a,Bool.true_or]
  | eitherR _ b => simp only [value,b,Bool.or_true]

-- spec: logic.facts.loop-exit logic.hole.fact
theorem independent (p : Guard) (same : ∀ t, t ∈ Γ ↔ t ∈ Δ) :
    search Γ p = search Δ p := by
  have eq (t) : given Γ t = given Δ t := by
    apply Bool.eq_iff_iff.mpr
    simp only [given_iff,Given,same]
  induction p <;> simp only [search, *]

-- spec: logic.facts.loop-exit logic.hole.fact
def solve (Γ : List Signed) (p : Guard) : Except Unit Unit :=
  if search Γ p then .ok () else .error ()

-- spec: logic.facts.loop-exit logic.hole.fact
theorem solved (Γ : List Signed) (p : Guard) (u : Unit) :
    solve Γ p = .ok u ↔ Goal Γ p := by
  cases u; rw [solve,guard_success,and_iff_left rfl,searched]

-- spec: logic.facts.loop-exit logic.hole.fact
def stage (Γ : List Signed) :=
  Stage.ofDecision (solve Γ) (fun p _ => Goal Γ p) (solved Γ)

/-- A known left test permits reading a negative conjunction. This does
not infer either side of the disjunction when that test is missing. -/
-- spec: logic.facts.loop-exit logic.hole.fact
theorem remaining (ρ : Fact → Bool) (h : value ρ (.both p (.neg q)) = false)
    (left : value ρ p = true) : value ρ q = true := by
  simpa [value,left] using h

end Reference.Validity.LoopExitGoal

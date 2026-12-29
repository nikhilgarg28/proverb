import Reference.Validity.LoopExitGoal

/-! A request to use the false guard after a loop, with no other proof
source. The input supplies all edges, including any false exit. Unreachable
joins, stale guards and unsupported deductions are different failures. -/
namespace Reference.Validity.LoopExitUse
open LoopExitGuard LoopExitGoal JoinFactFresh JoinFactLoop JoinFactMerge JoinFactWhile

-- spec: logic.facts.loop-exit
inductive Failure where
  | unavailable | stale | unsupported

-- spec: logic.facts.loop-exit
structure Request where
  edges : List Edge
  later : List VersionPath.Place
  goal : Guard

variable (c : Context) (p : Guard)

-- spec: logic.facts.loop-exit logic.facts.exits logic.version
def Valid (r : Request) :=
  (∃ t, (JoinFactLoop.stage c).check r.edges = .ok (some t) ∧
    t (negated (tree p)) = true) ∧
  Stable r.later (negated (tree p)) ∧ Goal [(false,p)] r.goal

-- spec: logic.facts.loop-exit
def useAt (r : Request) : Except Failure Unit :=
  match lookup c (negated (tree p)) r.edges with
  | .error _ => .error .unavailable
  | .ok _ =>
    if untouched r.later (negated (tree p)) then
      if search [(false,p)] r.goal then .ok () else .error .unsupported
    else .error .stale

-- spec: logic.facts.loop-exit logic.facts.exits logic.version logic.hole.fact
theorem used (r : Request) (u : Unit) : useAt c p r = .ok u ↔ Valid c p r := by
  cases u
  have gate : lookup c (negated (tree p)) r.edges = .ok () ↔
      ∃ t, (JoinFactLoop.stage c).check r.edges = .ok (some t) ∧
        t (negated (tree p)) = true := by
    rw [found,← through,(JoinFactWhile.stage ..).accepts]
    rfl
  rw [Valid,← gate]
  unfold useAt
  cases lookup c (negated (tree p)) r.edges with
  | error => simp
  | ok u =>
    cases u
    simp only [true_and]
    rw [guard_success,guard_success,and_iff_left rfl,stable,searched]

-- spec: logic.facts.loop-exit logic.facts.exits logic.hole.fact
def stage := Stage.ofDecision (useAt c p) (fun r _ => Valid c p r) (used c p)

-- spec: logic.facts.loop-exit logic.hole.fact
theorem correct (r : Request) (h : useAt c p r = .ok ()) (ρ : Fact → Bool)
    (falseAtUse : value ρ p = false) : value ρ r.goal = true := by
  apply LoopExitGoal.sound ρ _ ((used ..).mp h).2.2
  intro s m
  obtain rfl := List.mem_singleton.mp m
  exact falseAtUse

-- spec: logic.facts.loop-exit logic.facts.exits
theorem order (xs ys : List Edge) (w : List VersionPath.Place) (q : Guard)
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) :
    useAt c p ⟨xs,w,q⟩ = useAt c p ⟨ys,w,q⟩ := by
  have j : merge (top c xs) c.scope xs = merge (top c ys) c.scope ys :=
    Except.ok.inj (show Except.ok (ε := Unit) _ = Except.ok _ from JoinFactLoop.independent c same)
  simp only [useAt,lookup,j]

-- spec: logic.facts.loop-exit logic.facts.exits logic.version
theorem current (r : Request) (h : useAt c p r = .ok ()) (v : VersionPath.Versions) :
    VersionRead.read (VersionPath.run v r.later) (tree p) = VersionRead.read v (tree p) := by
  have ok := ((used ..).mp h).2.1
  apply (JoinFactFresh.versions ..).mp
  rw [stable]
  simpa only [Stable,negated,VersionRead.refs,List.nil_append] using ok

end Reference.Validity.LoopExitUse

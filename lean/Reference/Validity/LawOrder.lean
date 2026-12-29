import Reference.Validity.LawTrace

/-! A well-formed finite plan records every use, including the
templates that no implementation selects. The acceptance criterion
quantifies over symbolic keys. Numeric indices are only a representation
for the previously verified finite graph traversal. -/
namespace Reference.Validity.LawOrder
open LawTarget LawGraph LawTrace
open StrategyCycle (Edge Kind)

-- spec: core.check.generic-logic
structure Prepared where
  plan : Plan
  edges : List Edge
  complete : Builds plan edges

-- spec: core.check.generic-logic
def Ordered (p : Plan) (r : Key → Nat) :=
  ∀ k t kind, Needs p k t kind → r t ≤ r k ∧ (kind ≠ .call → r t < r k)

-- spec: core.check.generic-logic
def encode (p : Plan) (r : Key → Nat) (i : Nat) :=
  match p.keys[i]? with | none => 0 | some k => r k

-- spec: core.check.generic-logic
theorem coded (p : Plan) (r : Key → Nat) (k : Key) (h : k ∈ p.keys) :
    encode p r (index p k) = r k := by rw [encode,recovered p k h]

-- spec: core.check.generic-logic
theorem equivalent (q : Prepared) :
    (∃ r, Ordered q.plan r) ↔ ∃ r, EvidenceOrder.Order q.edges r := by
  constructor
  · rintro ⟨r,ord⟩
    refine ⟨encode q.plan r,?_⟩
    intro e mem
    obtain ⟨k,t,kind,need,rfl⟩ := (generated _ _ q.complete e).mp mem
    have found := (included _ _ q.complete _ _ _ need).1
    simp only [link,coded q.plan r k need.1,coded q.plan r t found]
    exact ord _ _ _ need
  · rintro ⟨r,ord⟩
    exact ⟨fun k => r (index q.plan k),
      fun k t kind need => ord _ (included _ _ q.complete k t kind need).2⟩

-- spec: core.check.generic-logic
theorem feasible (q : Prepared) :
    EvidenceOrder.circular q.edges = false ↔ ∃ r, Ordered q.plan r := by
  rw [equivalent,EvidenceOrder.feasible,← EvidenceOrder.detected,Bool.not_eq_true]

-- spec: core.check.generic-logic
inductive Path (p : Plan) : Key → Key → Prop where
  | same : Path p k k
  | step : Needs p k t kind → Path p t u → Path p k u

-- spec: core.check.generic-logic
theorem earlier (p : Plan) (r : Key → Nat) (order : Ordered p r)
    (a b : Key) (path : Path p a b) : r b ≤ r a := by
  induction path with
  | same => exact Nat.le_refl _
  | step need _ ih => exact Nat.le_trans ih (order _ _ _ need).1

-- spec: core.check.generic-logic
theorem returns (q : Prepared) (a b : Key) (need : Needs q.plan a b .opening)
    (back : Path q.plan b a) : EvidenceOrder.circular q.edges = true := by
  cases h : EvidenceOrder.circular q.edges with
  | true => rfl
  | false =>
    obtain ⟨r,order⟩ := (feasible q).mp h
    exact (Nat.not_lt_of_ge (earlier _ _ order _ _ back)
      ((order _ _ _ need).2 (by intro e; cases e))).elim

-- spec: core.check.generic-logic
theorem reorder (q q' : Prepared) (keys : q.plan.keys.Perm q'.plan.keys)
    (refs : ∀ n, (q.plan.refs n).Perm (q'.plan.refs n))
    (env : q.plan.context = q'.plan.context) :
    EvidenceOrder.circular q.edges = EvidenceOrder.circular q'.edges := by
  have agree (a b : Key) (kind : Kind) :
      Needs q.plan a b kind ↔ Needs q'.plan a b kind := by
    simp only [Needs,keys.mem_iff,(refs _).mem_iff,env]
  have verdict : EvidenceOrder.circular q.edges = false ↔
      EvidenceOrder.circular q'.edges = false := by
    rw [feasible,feasible]
    simp only [Ordered,agree]
  generalize EvidenceOrder.circular q.edges = x at *
  generalize EvidenceOrder.circular q'.edges = y at *
  cases x <;> cases y <;> simp_all

end Reference.Validity.LawOrder

import Reference.Validity.EvidenceGraph

/-! Inputs are the dependency graph of the component being admitted
and an independent judgment for previously checked evidence. Edges
may pass through ordinary calls. A signature alone is insufficient
where a checked body, a proof or a strategy is required. -/
namespace Reference.Validity.EvidencePrior
open EvidenceOrder
open StrategyCycle (Edge)

-- spec: logic.unfold.checked core.check.generic-logic
def Requires (ds : List Edge) (k t : Nat) :=
  ∃ e ∈ ds, Path ds k e.source ∧ e.kind ≠ .call ∧ e.target = t

-- spec: logic.unfold.checked core.check.generic-logic
def required (ds : List Edge) (k : Nat) :=
  (ds.filter fun e => reaches ds k e.source && strict e.kind).map Edge.target

-- spec: logic.unfold.checked core.check.generic-logic
theorem membership (ds : List Edge) (k t : Nat) :
    t ∈ required ds k ↔ Requires ds k t := by
  simp only [required,Requires,List.mem_map,List.mem_filter,Bool.and_eq_true,
    reached,marked,and_assoc]

-- spec: logic.unfold.checked core.check.generic-logic
theorem precedes (ds : List Edge) (r : Nat → Nat) (ok : Order ds r) (k t : Nat)
    (needed : Requires ds k t) : r t < r k := by
  obtain ⟨e,h,via,need,rfl⟩ := needed
  exact Nat.lt_of_lt_of_le ((ok _ h).2 need) (earlier _ _ ok _ _ via)

-- spec: logic.unfold.checked core.check.generic-logic
def Ready (p : Stage Nat Unit Unit) (ds : List Edge) (k : Nat) :=
  (∃ r, Order ds r) ∧ ∀ t, Requires ds k t → p.valid t ()

-- spec: logic.unfold.checked core.check.generic-logic
def complete (p : Stage Nat Unit Unit) (ds : List Edge) (k : Nat) :=
  !circular ds && (required ds k).all fun t => (p.check t).toOption.isSome

-- spec: logic.unfold.checked core.check.generic-logic
theorem ready (p : Stage Nat Unit Unit) (ds : List Edge) (k : Nat) :
    complete p ds k = true ↔ Ready p ds k := by
  have one (t : Nat) : (p.check t).toOption.isSome = true ↔ p.valid t () := by
    rw [← p.accepts]
    cases p.check t with
    | error => simp [Except.toOption]
    | ok a => cases a; exact iff_of_true rfl rfl
  simp only [complete,Ready,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    membership,one,feasible,← detected,Bool.not_eq_true]

-- spec: logic.unfold.checked core.check.generic-logic
def stage (p : Stage Nat Unit Unit) (ds : List Edge) : Stage Nat Bool Empty :=
  ⟨fun k b => (b = true ↔ Ready p ds k),fun _ _ => False,fun k => .ok (complete p ds k),
    by intro k b; rw [← ready]; cases complete p ds k <;> cases b <;> simp,
    fun _ e => nomatch e⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem safe (p : Stage Nat Unit Unit) (ds : List Edge) (k : Nat)
    (ok : complete p ds k = true) :
    ¬ Requires ds k k ∧
    ∀ t, Requires ds k t → p.check t = .ok () ∧ ¬ Path ds t k := by
  obtain ⟨⟨r,order⟩,valid⟩ := (ready ..).mp ok
  exact ⟨fun need => Nat.lt_irrefl _ (precedes _ _ order _ _ need),
    fun t need => ⟨(p.accepts ..).mpr (valid t need),fun back =>
      Nat.not_lt_of_ge (earlier _ _ order _ _ back) (precedes _ _ order _ _ need)⟩⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem dependency (ds : List Edge) (k x : Nat) (path : Path ds k x)
    (t : Nat) (needed : Requires ds x t) : Requires ds k t := by
  obtain ⟨e,mem,h,need,rfl⟩ := needed
  refine ⟨e,mem,?_,need,rfl⟩
  induction path with
  | same => exact h
  | step u v _ ih => exact .step u v (ih h)

-- spec: logic.unfold.checked core.check.generic-logic
theorem closed (p : Stage Nat Unit Unit) (ds : List Edge) (k x : Nat) (path : Path ds k x)
    (ok : complete p ds k = true) : complete p ds x = true := by
  obtain ⟨order,yes⟩ := (ready ..).mp ok
  exact (ready ..).mpr ⟨order,fun t need => yes t (dependency ds k x path t need)⟩

end Reference.Validity.EvidencePrior

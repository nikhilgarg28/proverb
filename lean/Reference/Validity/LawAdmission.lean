import Reference.Validity.LawOrder

/-! Admission of a prepared symbolic plan. Every declaration must pass
the ordinary kernel and logical-totality stages on its own source,
before erasure. These judgments see the entire original declaration
and are indexed by its identity. They include ordinary groups where
permitted. No list of run-time instances enters either judgment. -/
namespace Reference.Validity.LawAdmission
open LawTarget LawOrder LawTrace

-- spec: core.check.generic-logic
structure Checks where
  kernel : Stage Nat Unit Unit
  totality : Stage Nat Unit Unit

-- spec: core.check.generic-logic
def Valid (p : Checks) (q : Prepared) :=
  (∃ r, Ordered q.plan r) ∧
    ∀ k ∈ q.plan.keys, p.kernel.valid k.decl () ∧ p.totality.valid k.decl ()

-- spec: core.check.generic-logic
def passed (s : Stage Nat Unit Unit) (k : Nat) := (s.check k).toOption.isSome

-- spec: core.check.generic-logic
theorem passes (s : Stage Nat Unit Unit) (k : Nat) : passed s k = true ↔ s.valid k () := by
  rw [passed,← s.accepts]
  cases s.check k with
  | error => simp [Except.toOption]
  | ok a => cases a; exact iff_of_true rfl rfl

-- spec: core.check.generic-logic
def ready (p : Checks) (q : Prepared) :=
  !EvidenceOrder.circular q.edges &&
    q.plan.keys.all fun k => passed p.kernel k.decl && passed p.totality k.decl

-- spec: core.check.generic-logic
theorem checked (p : Checks) (q : Prepared) : ready p q = true ↔ Valid p q := by
  simp only [ready,Bool.and_eq_true,Bool.not_eq_true',feasible,List.all_eq_true,passes,Valid]

-- spec: core.check.generic-logic
def admit (p : Checks) (q : Prepared) : Except Unit LawGraph.Plan :=
  if ready p q then .ok q.plan else .error ()

-- spec: core.check.generic-logic
theorem accepted (p : Checks) (q : Prepared) (out : LawGraph.Plan) :
    admit p q = .ok out ↔ Valid p q ∧ q.plan = out := by
  rw [admit,← checked]
  cases ready p q <;> simp

-- spec: core.check.generic-logic
theorem denied (p : Checks) (q : Prepared) (e : Unit) :
    admit p q = .error e ↔ ¬ Valid p q := by
  cases e
  rw [admit,← checked]
  cases ready p q <;> simp

-- spec: core.check.generic-logic
def stage (p : Checks) : Stage Prepared LawGraph.Plan Unit :=
  ⟨fun q out => Valid p q ∧ q.plan = out,fun q _ => ¬ Valid p q,admit p,accepted p,denied p⟩

-- spec: core.check.generic-logic
theorem all (p : Checks) (q : Prepared) (out : LawGraph.Plan) (ok : admit p q = .ok out)
    (k : Key) (h : k ∈ q.plan.keys) :
    p.kernel.check k.decl = .ok () ∧ p.totality.check k.decl = .ok () := by
  obtain ⟨a,b⟩ := ((accepted ..).mp ok).1.2 k h
  exact ⟨(p.kernel.accepts ..).mpr a,(p.totality.accepts ..).mpr b⟩

-- spec: core.check.generic-logic
theorem no_assumption (p : Checks) (q : Prepared) (a b : Key) (need : Needs q.plan a b .opening)
    (back : Path q.plan b a) : admit p q = .error () := by
  simp [admit,ready,returns q a b need back]

-- spec: core.check.generic-logic
theorem no_exemption (p : Checks) (q : Prepared) (k : Key) (h : k ∈ q.plan.keys)
    (no : p.totality.rejects k.decl ()) : admit p q = .error () := by
  apply (denied ..).mpr
  exact fun yes => p.totality.exclusive (yes.2 k h).2 no

-- spec: core.check.generic-logic
theorem order (p : Checks) (q q' : Prepared) (keys : q.plan.keys.Perm q'.plan.keys)
    (refs : ∀ n, (q.plan.refs n).Perm (q'.plan.refs n))
    (env : q.plan.context = q'.plan.context) :
    ready p q = ready p q' := by
  rw [ready,ready,reorder q q' keys refs env]
  have same (test : Key → Bool) : q.plan.keys.all test = q'.plan.keys.all test := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,keys.mem_iff]
  rw [same]

end Reference.Validity.LawAdmission

import Reference.Validity.LawAdmission

/-! A check may depend on a proof through any number of helpers.
Induct on the derived rank to discharge such assumptions for the
entire plan, including unused declarations. There is no induction
hypothesis for the witness being constructed. -/
namespace Reference.Validity.LawClosure
open LawTarget LawGraph LawOrder LawAdmission LawTrace

-- spec: core.check.generic-logic
def Prior (q : Prepared) (k t : Key) :=
  ∃ u, Path q.plan k u ∧ Needs q.plan u t .opening

-- spec: core.check.generic-logic
theorem before (q : Prepared) (k t : Key) (need : Prior q k t)
    (r : Key → Nat) (ord : Ordered q.plan r) :
    t ∈ q.plan.keys ∧ r t < r k := by
  obtain ⟨u,path,use⟩ := need
  exact ⟨(included _ _ q.complete _ _ _ use).1,
    Nat.lt_of_lt_of_le ((ord _ _ _ use).2 (by intro eq; cases eq)) (earlier _ _ ord _ _ path)⟩

-- spec: core.check.generic-logic
theorem founded (p : Checks) (q : Prepared) (ok : Valid p q) :
    WellFounded (fun a b => Prior q b a) := by
  obtain ⟨r,ord⟩ := ok.1
  constructor
  intro k
  suffices ∀ n, ∀ t, r t = n → Acc (fun a b => Prior q b a) t from this _ k rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t eq
    constructor
    intro a need
    exact ih (r a) (eq ▸ (before q t a need r ord).2) a rfl

-- spec: core.check.generic-logic
theorem discharge (p : Checks) (q : Prepared) (ok : Valid p q) (claim : Key → Prop)
    (step : ∀ k ∈ q.plan.keys, p.kernel.valid k.decl () → p.totality.valid k.decl () →
      (∀ t, Prior q k t → claim t) → claim k) :
    ∀ k ∈ q.plan.keys, claim k := by
  obtain ⟨r,ord⟩ := ok.1
  intro k
  induction k using (founded p q ok).induction with
  | h k ih =>
    intro here
    obtain ⟨kernel,total⟩ := ok.2 k here
    exact step k here kernel total fun t need => ih t need (before _ _ _ need r ord).1

-- spec: core.check.generic-logic logic.unfold.checked
theorem project (q : Prepared) (k t : Key) (h : Path q.plan k t) :
    EvidenceOrder.Path q.edges (index q.plan k) (index q.plan t) := by
  induction h with
  | same => exact .same
  | @step a b kind _ need _ ih =>
    have mem := (included _ _ q.complete a b kind need).2
    exact .step (e := link q.plan a b kind) mem (List.mem_map_of_mem mem) ih

-- spec: core.check.generic-logic logic.unfold.checked
theorem requires (q : Prepared) (k t : Key) (need : Prior q k t) :
    EvidencePrior.Requires q.edges (index q.plan k) (index q.plan t) := by
  obtain ⟨u,h,use⟩ := need
  exact ⟨_,(included _ _ q.complete _ _ _ use).2,project q k u h,(by intro eq; cases eq),rfl⟩

-- spec: core.check.generic-logic logic.unfold.checked
theorem withheld (q : Prepared) (k t : Key) (need : Prior q k t)
    (prev : Stage Nat Unit Unit) (no : prev.rejects (index q.plan t) ()) :
    EvidencePrior.complete prev q.edges (index q.plan k) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact prev.exclusive (((EvidencePrior.ready ..).mp ok).2 _ (requires q k t need)) no

end Reference.Validity.LawClosure

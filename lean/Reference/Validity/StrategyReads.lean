import Reference.Validity.StrategyReport

/-! The record belongs to the declaration being checked. An ordinary
signature-only use has no strategy reads. Other causes of invalidation,
such as explicit opening, are separate. -/
namespace Reference.Validity.StrategyReads
open StrategyBody StrategyEvent StrategyTrace StrategyDemand StrategyReport

-- spec: logic.strategy.crate
theorem fetched_key (c : Compiler) (x : Context) (e : Event) (y : Context)
    (ok : Effect c x e y) (k : Key) (v : Nat) :
    (k,v) ∈ y.reads ↔ (k,v) ∈ x.reads ∨
      (e = .call k ∧ c.catalog.body k = .defined v) := by
  cases e with
  | call key =>
    obtain ⟨a,yes,rfl⟩ := ok
    cases a with
    | body version =>
      obtain ⟨_,eq⟩ := yes
      by_cases h : k = key
      · subst k; simp [record,eq,eq_comm,or_comm]
      · simp [record,h,Ne.symm h]
    | primitive =>
      obtain ⟨_,eq,_⟩ := yes
      by_cases h : k = key
      · subst k; simp [record,eq]
      · simp [record,Ne.symm h]
  | demand => contradiction
  | _ =>
    have eq : x = y := ok
    simp [eq]

-- spec: logic.strategy.crate logic.strategy.run
theorem reads (c : Compiler) (s : State) (es : List Event) (out : State)
    (path : Path c s es out) (k : Key) (v : Nat) :
    (k,v) ∈ out.context.reads ↔ (k,v) ∈ s.context.reads ∨
      (.call k ∈ es ∧ c.catalog.body k = .defined v) := by
  induction path with
  | nil => simp
  | step ok _ ih =>
    rw [ih,fetched_key _ _ _ _ ok.2.2,List.mem_cons,or_and_right,or_assoc]
    simp only [eq_comm]

-- spec: logic.strategy.crate
def changed (now : Catalog) (reads : List (Key × Nat)) :=
  reads.any fun entry => decide (now.body entry.1 ≠ .defined entry.2)

-- spec: logic.strategy.crate
theorem changed_iff (now : Catalog) (reads : List (Key × Nat)) :
    changed now reads = true ↔ ∃ k v, (k,v) ∈ reads ∧ now.body k ≠ .defined v := by
  simp [changed,List.any_eq_true]

-- spec: logic.strategy.crate logic.strategy.run
theorem invalidates {P : Type} (c : Compiler) (g : StrategyGoal.Goal) (perms : Permissions)
    (p : Program P) (out : Output P) (ok : report c (start c g perms) p = .ok out)
    (now : Catalog) :
    changed now out.context.reads = true ↔
      ∃ k v, .call k ∈ events p ∧ c.catalog.body k = .defined v ∧ now.body k ≠ .defined v := by
  obtain ⟨u,path,_,eq⟩ := (reported ..).mp ok
  rw [changed_iff,← eq]
  simp only [reads _ _ _ _ path,start,List.not_mem_nil,false_or,and_assoc]

-- spec: logic.strategy.crate
theorem signature_only (now : Catalog) : changed now [] = false := rfl

-- spec: logic.strategy.crate
theorem primitive (c : Compiler) (s u : State) (k : Key)
    (ok : StrategyEvent.Valid c s (.call k) u) (none : c.catalog.body k = .absent) :
    k.owner = .std ∧ c.catalog.builtin k.fn = true ∧ u.context = s.context := by
  obtain ⟨a,yes,eq⟩ := ok.2.2
  cases a with
  | body => rw [StrategyBody.Valid,none] at yes; simp at yes
  | primitive => exact ⟨yes.1,yes.2.2,eq.symm⟩

-- spec: logic.strategy.crate logic.strategy.run
theorem stable (c d : Compiler) (s u : State) (es : List Event)
    (sameMeter : c.meter = d.meter) (path : Path c s es u)
    (sameCalls : ∀ k, .call k ∈ es → fetch c.catalog k = fetch d.catalog k) :
    Path d s es u := by
  induction path with
  | nil => exact .nil
  | @step s e t es u ok _ ih =>
    refine .step ?_ (ih fun k h => sameCalls k (.tail _ h))
    refine ⟨sameMeter ▸ ok.1,ok.2.1,?_⟩
    have old := ok.2.2
    cases e with
    | call k =>
      obtain ⟨a,yes,eq⟩ := old
      exact ⟨a,(fetched ..).mp ((sameCalls k (.head _)).symm.trans ((fetched ..).mpr yes)),eq⟩
    | _ => exact old

-- spec: logic.strategy.crate logic.strategy.run
theorem closed {P : Type} (c : Compiler) (g : StrategyGoal.Goal) (perms : Permissions)
    (p : Program P) (out : Output P) (ok : report c (start c g perms) p = .ok out) :
    out.context.permissions = perms := by
  obtain ⟨u,path,_,eq⟩ := (reported ..).mp ok
  rw [← eq]
  exact permissions _ _ _ _ path

end Reference.Validity.StrategyReads

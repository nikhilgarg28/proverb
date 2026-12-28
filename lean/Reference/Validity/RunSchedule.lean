import Reference.Validity.StrategyReads

/-! The contribution of strategy execution to checking dependencies.
Other reasons to wait or recheck (including explicit unfolding)
are outside this contribution. A version and its readiness are
independent inputs. Waiting and invalidation can coincide. -/
namespace Reference.Validity.RunSchedule
open StrategyBody StrategyEvent StrategyDemand StrategyReport

-- spec: logic.strategy.crate
structure Status where
  waitFor : List Key
  invalidate : Bool

-- spec: logic.strategy.crate
def pending (ready : Key → Bool) (reads : List (Key × Nat)) :=
  (reads.map Prod.fst).filter (fun k => !ready k)

-- spec: logic.strategy.crate
def requirements (now : Catalog) (ready : Key → Bool) (reads : List (Key × Nat)) : Status :=
  ⟨pending ready reads,StrategyReads.changed now reads⟩

-- spec: logic.strategy.crate
theorem waiting (now : Catalog) (ready : Key → Bool) (reads : List (Key × Nat)) (k : Key) :
    k ∈ (requirements now ready reads).waitFor ↔ (∃ v, (k,v) ∈ reads) ∧ ready k = false := by
  simp [requirements,pending]

-- spec: logic.strategy.crate
theorem ordinary (now : Catalog) (ready : Key → Bool) : requirements now ready [] = ⟨[],false⟩ :=
  rfl

-- spec: logic.strategy.crate logic.strategy.run
theorem exact {P : Type} (c : Compiler) (g : StrategyGoal.Goal) (perm : Permissions)
    (p : Program P) (out : Output P) (ok : report c (start c g perm) p = .ok out)
    (now : Catalog) (ready : Key → Bool) (k : Key) :
    k ∈ (requirements now ready out.context.reads).waitFor ↔
      .call k ∈ events p ∧ (∃ v, c.catalog.body k = .defined v) ∧ ready k = false := by
  obtain ⟨u,path,_,eq⟩ := (reported ..).mp ok
  rw [waiting,← eq]
  simp only [StrategyReads.reads _ _ _ _ path,start,List.not_mem_nil,false_or,
    exists_and_left,and_assoc]

-- spec: logic.strategy.crate
theorem change (now : Catalog) (ready : Key → Bool) (reads : List (Key × Nat)) :
    (requirements now ready reads).invalidate = true ↔
      ∃ k v, (k,v) ∈ reads ∧ now.body k ≠ .defined v :=
  StrategyReads.changed_iff now reads

end Reference.Validity.RunSchedule

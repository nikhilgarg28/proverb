import Reference.Validity.TailJoin

/-! Reordering the checks cannot choose the order of the bindings.
The permission and proof vectors have a shared index space per class.
Anonymous evidence travels separately in the ordinary fact table. -/
namespace Reference.Validity.TailColumns
open TailEntry TailBlock TailCompare TailJoin JoinFactFresh JoinFactMerge

-- spec: fn.contract.tail.branches
theorem supplied (p : Plan) (h : TailJoin.merge outer xs = some p)
    (m : rows ∈ p.arms) (k : Kind) : column k (exports rows) = column k p.output := by
  unfold TailJoin.merge at h
  split at h
  · cases h
  · rename_i a bs _
    cases h
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    change column k (pass _ _) = column k (pass _ _)
    rw [ordered,ordered]
    split
    · next ok =>
      rcases List.mem_cons.mp mem with rfl|mb
      · rfl
      · exact ((same ..).mp ok b mb).1
    · rfl

-- spec: fn.contract.tail.branches
theorem retained (a : Arm) (bs : List Arm) (h : live xs = a::bs) (p : Plan)
    (ok : TailJoin.merge outer xs = some p) (e : Entry) :
    e ∈ p.output ↔ e ∈ layout outer a ∧ Agree outer a bs e.key.1 := by
  rw [TailJoin.merge,h] at ok
  cases ok
  change e ∈ pass _ _ ↔ _
  rw [filtered,List.mem_filter,same]

-- spec: fn.contract.tail.branches
theorem rejected_column (h : live xs = a :: bs)
    (ok : TailJoin.merge outer xs = some p) (miss : ¬Agree outer a bs k) :
    column k p.output = [] := by
  rw [TailJoin.merge,h] at ok
  cases ok
  change column k (pass _ _) = []
  rw [ordered,ite_eq_right (fun m => miss ((same ..).mp m))]

-- spec: fn.contract.tail.branches
def planned (outer : Nat) (a : Arm) (bs checks : List Arm) : Plan :=
  build outer a bs (agree outer a checks)

-- spec: fn.contract.tail.branches
theorem independent (outer : Nat) (h : live xs = a :: bs)
    (all : ∀ b, b ∈ checks ↔ b ∈ bs) :
    some (planned outer a bs checks) = TailJoin.merge outer xs := by
  rw [planned,TailCompare.schedule outer a all,TailJoin.merge,h]

-- spec: fn.contract.tail.branches
def evaluate (outer : Nat) (i : Top) (scope : Scope) (xs : List Arm) :=
  (TailJoin.merge outer xs,JoinFactMerge.merge i scope (xs.map Arm.edge))

-- spec: fn.contract.tail.branches logic.facts.exits
theorem evaluated (outer : Nat) (i : Top) (scope : Scope) (xs : List Arm)
    (p : Option Plan) (facts : Option Table) :
    evaluate outer i scope xs = (p,facts) ↔
      TailJoin.Valid outer xs p ∧ JoinFactMerge.Valid i scope (xs.map Arm.edge) facts := by
  rw [evaluate,Prod.mk.injEq,TailJoin.merged,JoinFactMerge.merged]

-- spec: fn.contract.tail.branches logic.facts.exits
def stage (outer : Nat) (i : Top) (scope : Scope) :
    Stage (List Arm) (Option Plan × Option Table) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (evaluate outer i scope xs))
    (fun xs out => TailJoin.Valid outer xs out.1 ∧
      JoinFactMerge.Valid i scope (xs.map Arm.edge) out.2)
    (by rintro xs ⟨p,facts⟩; rw [Except.ok.injEq,evaluated])

-- spec: fn.contract.tail.branches logic.facts.exits
theorem together (outer : Nat) (i : Top) (scope : Scope) (xs : List Arm) :
    TailJoin.merge outer xs = none ↔ JoinFactMerge.merge i scope (xs.map Arm.edge) = none := by
  have dead : live xs = [] ↔ ¬ Live (xs.map Arm.edge) := by
    have empty (ys : List Arm) : ys = [] ↔ ∀ a, a ∉ ys := by
      cases ys with
      | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
      | cons a ys => exact ⟨fun h => (by cases h),fun g => (g a List.mem_cons_self).elim⟩
    rw [empty]
    constructor
    · rintro missing ⟨e,m,g⟩
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
      exact missing _ ((TailCompare.arrives ..).mpr ⟨mem,g⟩)
    · intro no a m
      obtain ⟨mem,g⟩ := (TailCompare.arrives ..).mp m
      exact no ⟨_,List.mem_map_of_mem mem,g⟩
  rw [JoinFactMerge.merged]
  change _ ↔ ¬Live _
  rw [← dead,TailJoin.merge]
  cases live xs <;> simp

end Reference.Validity.TailColumns

import Reference.Validity.DropFields

/-! Relate the ownership account at unpack/destruct to the cleanup
judgment over those same field occurrences, with their holdings.
The projection supplied by the type context sees the entire entry. -/
namespace Reference.Validity.OpenedHome
open ScopeEnd FieldCleanup LinearHome

variable {V F : Type}

-- spec: values.open.owned core.check.end
theorem possible (fs : List (Tree V)) (b : List V → V) (d : Duty) (p : Parent)
    (ordinary : d ≠ .own) :
    (∃ xs, Plan (.opened d p b fs) xs) ↔
      (∀ k, p ≠ some (.linear,k)) ∧ ∀ f ∈ fs, ∃ ys, Plan f ys := by
  simp only [← planned]
  rw [← no_ticket,← FieldVisits.total,plan]
  cases h : free p with
  | false => simp
  | true =>
    rw [ite_eq_left rfl,ite_eq_right ordinary]
    cases FieldVisits.gather (fs.map plan) <;> simp

variable (project : (F × List Token) → Tree V) (b : List V → V)

-- spec: values.open.owned core.check.end core.check.destruct
theorem untouched (a : Access) (bundle : Bundle F) (out : Place F)
    (ok : destruct a (.whole bundle) = .ok out) (d : Duty) (ordinary : d ≠ .own) :
    let fs := bundle.fields.map project
    out = .opened ⟨none,bundle.fields⟩ ∧
    ((∃ xs, Plan (.opened d (EmptyTicket.outstanding out) b fs) xs) ↔
      ∀ f ∈ bundle.fields, ∃ ys, Plan (project f) ys) ∧
    (Clean (.opened d (EmptyTicket.outstanding out) b fs) ↔
      ∀ f ∈ bundle.fields, Clean (project f)) := by
  obtain ⟨_,_,rfl,_⟩ := retains bundle a out ok
  refine ⟨rfl,?_,?_⟩
  · rw [possible _ _ _ _ ordinary]
    constructor
    · exact fun h f m => h.2 _ (List.mem_map_of_mem m)
    · intro h
      refine ⟨fun _ bad => (by cases bad),?_⟩
      intro t m
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
      exact h f hf
  · constructor
    · intro h
      cases h with
      | openFields _ _ h => exact fun f m => h _ (List.mem_map_of_mem m)
    · intro h
      refine .openFields ordinary (fun _ bad => by cases bad) ?_
      intro f m
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      exact h y hy

-- spec: core.check.end values.open.owned core.check.destruct
theorem retained (k : Nat) (fs : List (F × List Token)) :
    let ticket := some (Kind.linear,k)
    let parent := EmptyTicket.outstanding (unpack ⟨ticket,fs⟩)
    let t := Tree.opened .linear parent b (fs.map project)
    (¬ Clean t) ∧ (¬ ∃ xs, Plan t xs) ∧ move (.whole ⟨ticket,fs⟩) = .ok (.moved,⟨ticket,fs⟩) := by
  refine ⟨nested_ticket .here,fun ok => ?_,rfl⟩
  exact ((possible _ _ _ _ (by decide : Duty.linear ≠ .own)).mp ok).1 k rfl

-- spec: core.check.end values.open.owned
theorem changed (k v : Nat) :
    let t := Tree.opened .linear (some (.linear,k)) (fun _ => v) [.whole .plain v]
    (¬ Clean t) ∧ ¬ ∃ xs, Plan t xs := by
  exact ⟨nested_ticket .here,fun ok =>
    ((possible _ _ _ _ (by decide : Duty.linear ≠ .own)).mp ok).1 k rfl⟩

-- spec: values.open.owned
theorem emptied (k : Nat) (v : V) :
    let fs := [Tree.moved]
    let make := fun _ : List V => v
    (¬ ∃ xs, Plan (.opened .linear (some (.linear,k)) make fs) xs) ∧
      (∃ xs, Plan (.opened .linear none make fs) xs) := by
  refine ⟨fun ok => ((possible _ _ _ _ (by decide : Duty.linear ≠ .own)).mp ok).1 k rfl,
    (possible _ _ _ _ (by decide : Duty.linear ≠ .own)).mpr ⟨fun _ bad => (by cases bad),?_⟩⟩
  intro f m
  rw [List.mem_singleton.mp m]
  exact ⟨_,.moved⟩

end Reference.Validity.OpenedHome

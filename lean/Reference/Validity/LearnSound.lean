import Reference.Validity.StrategyLearn
import Reference.Validity.PartSound

/-! All newly added facts follow from the originals even if they are
visible while processing later inputs. The same result holds in each
world of a continuation proof, including under a universal. -/
namespace Reference.Validity.LearnSound
open StrategyGoal StrategySimplify StrategyLearn StrategySwap

-- spec: logic.strategy.steps logic.eq.replace
theorem justified (m : Meaning) (p : Policy) (engine : Engine) (law : Sound m engine)
    (base : List Fact) (n : Nat) (added pending out : List Fact)
    (scan : Scan p engine base n added pending out)
    (original : known m base) (prev : known m added) (more : known m pending) : known m out := by
  induction scan with
  | done => exact prev
  | @step added r n fs out f step _ ih =>
    have ctx : known m (context p base added) := by
      unfold context
      split
      · exact fun a h => (List.mem_append.mp h).elim (prev a) (original a)
      · exact original
    have newFact := (RewriteBudget.truth m _ (law _ ctx) _ _ _ step.1).mp (more f (.head _))
    apply ih _ (fun a h => more a (.tail _ h))
    unfold StrategyLearn.insert
    split
    · exact prev
    · split
      · intro a h
        rcases List.mem_append.mp h with old|new
        · exact prev a old
        · rw [List.mem_singleton.mp new]; exact newFact
      · intro a h
        rcases List.mem_cons.mp h with rfl|old
        · exact newFact
        · exact prev a old

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
theorem same_context (m : Meaning) (p : Policy) (engine : Engine) (law : Sound m engine)
    (id : Nat) (g out : Goal) (ok : StrategyLearn.Valid p engine id g out) :
    known m g.facts ↔ known m out.facts := by
  obtain ⟨_,added,scan,eq⟩ := ok
  rw [eq]
  constructor
  · intro base a h
    exact (List.mem_append.mp h).elim
      (justified m p engine law _ _ _ _ _ scan base (by simp [known]) base a) (base a)
  · exact fun after a h => after a (List.mem_append_right _ h)

-- spec: logic.strategy.steps logic.eq.replace
theorem sound (m : Meaning) (p : Policy) (engine : Engine) (law : Sound m engine)
    (id : Nat) (g out : Goal) (ok : StrategyLearn.Valid p engine id g out) :
    entails m g ↔ entails m out := by
  unfold entails
  rw [same_context m p engine law id g out ok,ok.1]

-- spec: logic.strategy.steps logic.eq.replace
theorem combined {s : BranchGoals.Site} {W : Type} (m : PartSound.Interpretation s W)
    (p : Policy) (engine : Engine) (law : ∀ w, Sound (m.model w).toMeaning engine)
    (id : Nat) (f : StrategyParts.Frame) (middle out : Goal)
    (first : StrategyLearn.Valid p engine id f.goal middle)
    (next : StrategySimplify.Valid engine middle out) :
    PartSound.Proves m f ↔ PartSound.Proves m {f with goal := out} := by
  have iff (w : W) := (sound _ p engine (law w) _ _ _ first).trans
    (StrategySimplify.sound _ engine (law w) _ _ next)
  exact ⟨fun before w h => (iff w).mp (before w h),fun after w h => (iff w).mpr (after w h)⟩

-- spec: logic.strategy.steps logic.strategy.goal
def Keys (base added : List Fact) (n : Nat) :=
  ((added ++ base).map Fact.id).Nodup ∧ ∀ f ∈ added ++ base, f.id < n

-- spec: logic.strategy.steps logic.strategy.goal
theorem allocated (p : Policy) (engine : Engine) (base : List Fact) (n : Nat)
    (added pending out : List Fact) (scan : Scan p engine base n added pending out)
    (keys : Keys base added n) : ((out ++ base).map Fact.id).Nodup := by
  induction scan with
  | done => exact keys.1
  | @step added r n fs out f step _ ih =>
    apply ih
    obtain ⟨old,lower⟩ := keys
    have fresh : n ∉ (added ++ base).map Fact.id := by
      intro bad
      obtain ⟨a,mem,eq⟩ := List.mem_map.mp bad
      exact (Nat.ne_of_lt (lower a mem)) eq
    have upper (a : Fact) (mem : a ∈ added ++ base) : a.id < n+1 :=
      Nat.lt_succ_of_lt (lower a mem)
    unfold StrategyLearn.insert
    split
    · exact ⟨old,upper⟩
    · split
      · rw [Keys,List.append_assoc,List.singleton_append]
        simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,
          List.mem_append,not_or] at old fresh ⊢
        refine ⟨⟨old.1,⟨fresh.2,old.2.1⟩,?_⟩,?_⟩
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl|mem
          · exact fun eq => fresh.1 (eq ▸ ha)
          · exact old.2.2 a ha b mem
        · intro a h
          rcases h with left|right
          · exact upper a (List.mem_append_left _ left)
          · rcases List.mem_cons.mp right with rfl|mem
            · exact Nat.lt_succ_self _
            · exact upper a (List.mem_append_right _ mem)
      · rw [Keys,List.cons_append,List.map_cons,List.nodup_cons]
        refine ⟨⟨fresh,old⟩,?_⟩
        intro a h
        rcases List.mem_cons.mp h with rfl|mem
        · exact Nat.lt_succ_self _
        · exact upper a mem

-- spec: logic.strategy.steps logic.strategy.goal
theorem fresh (p : Policy) (engine : Engine) (id : Nat) (g out : Goal)
    (ok : StrategyLearn.Valid p engine id g out) (unique : (g.facts.map Fact.id).Nodup)
    (unused : ∀ f ∈ g.facts, f.id < id) : (out.facts.map Fact.id).Nodup := by
  obtain ⟨_,added,scan,eq⟩ := ok
  rw [eq]
  exact allocated _ _ _ _ _ _ _ scan ⟨unique,unused⟩

end Reference.Validity.LearnSound

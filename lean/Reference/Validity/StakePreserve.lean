import Reference.Validity.StakeCheck
import Reference.Validity.ScopeTupleShares

/-! Interpret a checked action against the all-assets invariant.
The borrowed actions leave the store unchanged. Each owned action
refines a ledger step with the exact multiplicity of its inputs. -/
namespace Reference.Validity.StakePreserve
open Proverb Proverb.Charter StakeStore StakePlan StakeCheck
variable {R : Type} [Charter R] {s : State R} {op : Call R} {ev : Evidence R}
  {out : Outcome R} {req : Need R}

-- spec: perm.asset perm.rules perm.invariant
theorem world_step (fresh : Fresh s) (rule : Rule s op ⟨req,out⟩) (ok : Holds req) :
    WorldStep (world s) (world out.store) ∨ out.store = s := by
  cases rule with
  | create =>
    left
    rw [issue_world]
    exact .create _ _ _ (fun h => Nat.lt_irrefl _ ((known ..).mp h)) (fresh _ (Nat.le_refl _)) ok
  | split h =>
    change _ = join _ _ at ok
    subst_vars
    exact .inl (.split (world s) _ _ _ _ (StakeOccurrence.extract h))
  | join a b diff =>
    exact .inl (.merge (world s) _ _ _ _ (StakeOccurrence.pair a b diff))
  | update a =>
    exact .inl (.update (world s) _ _ _ _ (StakeOccurrence.extract a) ok)
  | validate | oneOrTwo => exact .inr rfl

-- spec: perm.rules perm.invariant
theorem refines (fresh : Fresh s) (rule : Rule s op ⟨req,out⟩) (ok : Holds req) :
    Fresh out.store ∧ (Step s.pool out.store.pool ∨ out.store = s) := by
  rcases world_step fresh rule ok with step | same
  · exact ⟨(accounted _).mp (step.accounted ((accounted _).mpr fresh)),.inl step.project⟩
  · exact ⟨same.symm ▸ fresh,.inr same⟩

-- spec: perm.rules perm.invariant
theorem safe (inv : Safe s) (call : Legal s ev op out) : Safe out.store := by
  obtain ⟨_,rule,paid⟩ := call
  obtain ⟨fresh,step|same⟩ := refines inv.1 rule (sound paid)
  · exact ⟨fresh,step_inv inv.2 step⟩
  · exact same.symm ▸ inv

-- spec: perm.rules perm.invariant
def Returned (s : State R) : StakePlan.Result R → Prop
  | .created k v => k + 1 = s.next ∧ s.pool k = [v]
  | .split k x y => ∃ tail, s.pool k = x :: y :: tail
  | .joined k x y v => v = join x y ∧ ∃ tail, s.pool k = v :: tail
  | .validated v => valid v
  | .updated k v => ∃ tail, s.pool k = v :: tail
  | .alternatives x y => x = y ∨ valid (join x y)

-- spec: perm.rules perm.invariant perm.rules.validate-two.borrowed
theorem receives (inv : Safe s) (rule : Rule s op ⟨req,out⟩) :
    Returned out.store out.value := by
  cases rule with
  | create => simp [Returned,issue,Ledger.set]
  | split => exact ⟨_,(local_change ..).1⟩
  | join => exact ⟨rfl,_,(local_change ..).1⟩
  | update => exact ⟨_,(local_change ..).1⟩
  | validate a => exact Charter.validate inv.2 (StakeOccurrence.extract a)
  | oneOrTwo a b =>
    exact ScopeTupleShares.alternatives inv.2
      (List.mem_of_getElem? a) (List.mem_of_getElem? b)

-- spec: perm.rules perm.invariant
theorem action (inv : Safe s) (h : (stage s ev).check op = .ok out) :
    Safe out.store ∧ Returned out.store out.value := by
  have ok : Legal s ev op out := (Stage.accepts ..).mp h
  refine ⟨safe inv ok,?_⟩
  obtain ⟨_,rule,_⟩ := ok
  exact receives inv rule

-- spec: perm.rules perm.invariant
theorem precise_join {k i j : Nat} (a : (s.pool k)[i]? = some x)
    (b : (s.pool k)[j]? = some y) (diff : i ≠ j) (ev : Evidence R) :
    (stage s ev).check (.join ⟨k,i⟩ ⟨k,j⟩) = .ok
      ⟨replace s k (join x y :: StakeOccurrence.rest (s.pool k) i j),.joined k x y (join x y)⟩ :=
  (Stage.accepts ..).mpr ⟨.free,.join a b diff,.trivial⟩

-- spec: perm.rules perm.invariant perm.rules.validate-two.borrowed
theorem alias (ev : Evidence R) {i : Nat} (present : (s.pool k)[i]? = some x) :
    (stage s ev).check (.join ⟨k,i⟩ ⟨k,i⟩) = .error () ∧
    (stage s ev).check (.oneOrTwo ⟨k,i⟩ ⟨k,i⟩) = .ok ⟨s,.alternatives x x⟩ := by
  refine ⟨?_,(Stage.accepts ..).mpr ⟨.free,.oneOrTwo present present,.trivial⟩⟩
  rw [Stage.errors]
  rintro ⟨_,_,h,_⟩
  cases h with
  | join _ _ d => exact d rfl

end Reference.Validity.StakePreserve

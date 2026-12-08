/-
A concrete charter for the lifetime capability. The death stake
is persistent and incompatible with a live stake at the same key.
This describes the ledger transitions used by End, independently of how
a source scope lowers or a mutable reference is represented.
-/
import Proverb.Identity

namespace Proverb.LifetimeCharter

inductive Piece where
  | empty | live | ended | conflict
  deriving DecidableEq

def combine : Piece → Piece → Piece
  | .empty, b => b
  | a, .empty => a
  | .ended, .ended => .ended
  | _, _ => .conflict

instance lifetimePiece : Charter Piece where
  join := combine
  valid := (· ≠ .conflict)
  empty := .empty
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b hv := by
    cases a <;> cases b <;> simp_all [combine]
  valid_empty := by decide

theorem end_frame (frame : Piece) :
    Charter.valid (combine .live frame) → Charter.valid (combine .ended frame) := by
  cases frame <;> simp [Charter.valid, combine]

/-- Keeping an ended stake is compatible with another copy of it. -/
theorem duplicate_end : combine .ended .ended = .ended := rfl

/-- The same key cannot have an Alive and an End stake together. -/
theorem no_live_ended
    {ledger : Charter.Ledger Piece} (valid : Charter.Inv ledger)
    {key : Nat} {rest : List Piece}
    (pair : (ledger key).Perm (.live :: .ended :: rest)) : False :=
  Charter.validate_two valid pair rfl

/-- One exclusive stake supports two shared aliases. Its repeated
value still cannot be validated as two stakes. -/
theorem aliased_live_cannot_be_validated_twice :
    ∃ ledger : Charter.Ledger Piece, Charter.Inv ledger ∧
      Piece.live ∈ ledger 0 ∧
      ¬ Charter.valid (combine .live .live) := by
  let empty : Charter.Ledger Piece := fun _ => []
  refine ⟨empty.set 0 [.live], ?_, ?_, ?_⟩
  · apply Charter.inv_set (led := empty) Charter.inv_initial 0 [Piece.live]
    change Piece.live ≠ .conflict
    decide
  · simp [empty, Charter.Ledger.set]
  · exact fun invalid => invalid rfl

/-- The deed update rule cannot undo End while respecting every frame. -/
theorem cannot_revive :
    ¬ ∀ frame, Charter.valid (combine .ended frame) →
      Charter.valid (combine .live frame) := by
  intro update
  exact update .ended (by simp [Charter.valid, combine]) rfl

/-- End uses an ordinary frame-preserving deed update. -/
theorem end_step
    {ledger : Charter.Ledger Piece} {key : Nat} {rest : List Piece}
    (live : (ledger key).Perm (.live :: rest)) :
    Charter.Step ledger (ledger.set key (.ended :: rest)) :=
  Charter.Step.update ledger key .live .ended rest live end_frame


/-- A ledger consequence of End. The source proof of death is obtained
by consuming Alive. Issuance and absence are properties of the model. -/
def DeadAt (world : Charter.World Piece) (key : Nat) : Prop :=
  key ∈ world.issued ∧ Piece.live ∉ world.ledger key

private theorem empty_sum_has_no_live {deeds : List Piece}
    (h : Charter.sum deeds = .empty) : Piece.live ∉ deeds := by
  induction deeds with
  | nil => simp
  | cons a rest ih =>
      cases a with
      | empty => exact fun hmem => ih h (by simpa using hmem)
      | live | ended | conflict =>
          change combine _ (Charter.sum rest) = .empty at h
          generalize Charter.sum rest = total at h
          cases total <;> simp [combine] at h

private theorem update_preserves_nonlive {a b : Piece}
    (old : a ≠ .live) (valid : Charter.valid a)
    (update : ∀ frame, Charter.valid (combine a frame) →
      Charter.valid (combine b frame)) : b ≠ .live := by
  intro revived
  subst b
  cases a with
  | empty => exact update .live (by simp [Charter.valid, combine]) rfl
  | live => exact old rfl
  | ended => exact cannot_revive update
  | conflict => exact valid rfl

private theorem live_frame_empty (frame : Piece)
    (valid : Charter.valid (combine .live frame)) : frame = .empty := by
  cases frame <;> simp_all [Charter.valid, combine]

private theorem split_nonlive {a b : Piece} (head : combine a b ≠ .live)
    (valid : Charter.valid (combine a b)) : a ≠ .live ∧ b ≠ .live := by
  cases a <;> cases b <;> simp_all [Charter.valid, combine]

private theorem merge_nonlive {a b : Piece} (left : a ≠ .live) (right : b ≠ .live) :
    combine a b ≠ .live := by
  cases a <;> cases b <;> simp_all [combine]

/-- Once End consumes the live stake, a duplicable ghost fact can
record that the issued key has no live stake. -/
theorem end_dead {world : Charter.World Piece} {key : Nat} {rest : List Piece}
    (inv : Charter.Inv world.ledger)
    (issued : key ∈ world.issued)
    (live : (world.ledger key).Perm (.live :: rest)) :
    DeadAt { world with ledger := world.ledger.set key (.ended :: rest) } key := by
  have valid := inv key
  rw [Charter.sum_perm live] at valid
  change Charter.valid (combine .live (Charter.sum rest)) at valid
  have empty := live_frame_empty (Charter.sum rest) valid
  exact ⟨issued, by simpa [Charter.Ledger.set] using empty_sum_has_no_live empty⟩

/-- An ended stake at an issued asset certifies the ledger fact
recorded by the standard lifetime End declaration. -/
theorem ended_dead {world : Charter.World Piece} {key : Nat}
    (inv : Charter.Inv world.ledger) (issued : key ∈ world.issued)
    (ended : Piece.ended ∈ world.ledger key) : DeadAt world key := by
  refine ⟨issued, ?_⟩
  intro live
  exact (Charter.validate_two_borrowed inv live ended (by decide)) rfl

/-- The public death fact survives further lawful deed operations. In the
Create case, historical freshness is needed even if the key has no deeds. -/
theorem dead_preserved {world next : Charter.World Piece} {key : Nat}
    (inv : Charter.Inv world.ledger) (dead : DeadAt world key)
    (step : Charter.WorldStep world next) : DeadAt next key := by
  refine ⟨step.remembers dead.1, ?_⟩
  have unchanged (l : Nat) (deeds : List Piece) (different : key ≠ l) :
      Piece.live ∉ world.ledger.set l deeds key := by
    simpa [Charter.Ledger.set, different] using dead.2
  cases step with
  | create l v fresh _ _ =>
      exact unchanged l [v] (fun same => fresh (same ▸ dead.1))
  | split l a b rest occupied =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ combine a b :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have parts := split_nonlive (Ne.symm no_live.1) (Charter.validate inv occupied)
        simp [Charter.Ledger.set, Ne.symm parts.1, Ne.symm parts.2, no_live.2]
      · exact unchanged l (a :: b :: rest) same
  | merge l a b rest occupied =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ a :: b :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have head := merge_nonlive (Ne.symm no_live.1) (Ne.symm no_live.2.1)
        change Piece.live ∉ world.ledger.set key (combine a b :: rest) key
        simp [Charter.Ledger.set, Ne.symm head, no_live.2.2]
      · exact unchanged l (combine a b :: rest) same
  | update l a b rest occupied preserves =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ a :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have head := update_preserves_nonlive (Ne.symm no_live.1)
          (Charter.validate inv occupied) preserves
        simp [Charter.Ledger.set, Ne.symm head, no_live.2]
      · exact unchanged l (b :: rest) same

/-- A death fact from End remains valid along any subsequent deed trace. -/
theorem dead_after_steps {world next : Charter.World Piece} {key : Nat}
    (inv : Charter.Inv world.ledger) (dead : DeadAt world key)
    (steps : Charter.WorldSteps world next) : DeadAt next key := by
  have preserved : Charter.Inv next.ledger ∧ DeadAt next key := by
    induction steps with
    | refl => exact ⟨inv, dead⟩
    | tail _ step ih => exact ⟨step.valid ih.1, dead_preserved ih.1 ih.2 step⟩
  exact preserved.2


/-- End writes the same ledger update as an ordinary permission step, but
records the semantic event that introduces the death witness. -/
inductive Action : Charter.World Piece → Charter.World Piece → Type
  | charter {world next} : Charter.WorldStep world next → Action world next
  | endAt (world : Charter.World Piece) (key : Nat) (rest : List Piece) :
      Charter.Inv world.ledger → key ∈ world.issued →
      (world.ledger key).Perm (.live :: rest) →
      Action world { world with ledger := world.ledger.set key (.ended :: rest) }

theorem Action.step {world next : Charter.World Piece} : Action world next → Charter.WorldStep world next
  | .charter step => step
  | .endAt _ key rest _ _ live => .update _ key .live .ended rest live end_frame

/-- Histories are data so witnesses are tied to the actual trace, even
when two different sequences leave equal ledger states. -/
inductive History : Charter.World Piece → Type
  | start (world) : History world
  | next {world after} : History world → Action world after → History after

inductive Death (key : Nat) : {world : Charter.World Piece} → History world → Prop
  | ended {world : Charter.World Piece} {past : History world} {rest : List Piece}
      (inv : Charter.Inv world.ledger) (issued : key ∈ world.issued)
      (live : (world.ledger key).Perm (.live :: rest)) :
      Death key (.next past (.endAt world key rest inv issued live))
  | later {world next : Charter.World Piece} {past : History world} :
      Death key past → (action : Action world next) → Death key (.next past action)

theorem Death.properties {key : Nat} {world : Charter.World Piece} {past : History world}
    (dead : Death key past) : Charter.Inv world.ledger ∧ DeadAt world key := by
  induction dead with
  | ended inv issued live => exact ⟨Charter.step_inv inv (end_step live), end_dead inv issued live⟩
  | later _ action ih => exact ⟨action.step.valid ih.1, dead_preserved ih.1 ih.2 action.step⟩

theorem initial_has_no_death {key : Nat} {world : Charter.World Piece} :
    ¬ Death key (.start world) := by
  intro impossible
  cases impossible

/-- A place's ownership is either with its owner or exchanged for one
loan. The latter retains the lifetime and the current contents. This is
ownership state, independent of which runtime representation carries it. -/
inductive OwnedPlace (B : Type) where
  | owned (content : B)
  | lent (key : Nat) (content : B)

/-- A reference can access the place only while it is lent under the
matching key and the ledger still carries the live stake. -/
def Access {B : Type} (world : Charter.World Piece) (key : Nat) (place : OwnedPlace B) : Prop :=
  ∃ value rest, place = .lent key value ∧ (world.ledger key).Perm (.live :: rest)

inductive PlaceStep {B : Type} {world : Charter.World Piece} (past : History world) :
    OwnedPlace B → OwnedPlace B → Prop
  | lend {key : Nat} {value : B} {rest : List Piece} :
      (world.ledger key).Perm (.live :: rest) →
      PlaceStep past (.owned value) (.lent key value)
  | write {key : Nat} {before after : B} :
      Access world key (.lent key before) →
      PlaceStep past (.lent key before) (.lent key after)
  | reclaim {key : Nat} {value : B} :
      Death key past →
      PlaceStep past (.lent key value) (.owned value)

theorem dead_blocks_access {B : Type} {world : Charter.World Piece} {past : History world} {key : Nat}
    {place : OwnedPlace B} (dead : Death key past) : ¬ Access world key place := by
  intro access
  obtain ⟨_, _, _, live⟩ := access
  exact dead.properties.2.2 (live.mem_iff.mpr (by simp))

theorem reclaim_preserves_contents {B : Type} {world : Charter.World Piece} {past : History world} {key : Nat}
    {before after : B} (step : PlaceStep past (.lent key before) (.owned after)) :
    Death key past ∧ after = before := by
  cases step with
  | reclaim dead => exact ⟨dead, rfl⟩

theorem dead_blocks_write {B : Type} {world : Charter.World Piece} {past : History world} {key : Nat}
    {before after : B} (dead : Death key past) : ¬ PlaceStep past (.lent key before) (.lent key after) := by
  intro step
  cases step with
  | write access => exact dead_blocks_access dead access

end Proverb.LifetimeCharter

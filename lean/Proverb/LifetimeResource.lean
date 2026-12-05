/-
A concrete resource for the lifetime capability. The death contribution
is persistent and incompatible with a live contribution at the same key.
This describes the ledger transitions used by End, independently of how
a source scope lowers or a mutable reference is represented.
-/
import Proverb.Identity

namespace Proverb.LifetimeResource

inductive Piece where
  | empty | live | ended | conflict
  deriving DecidableEq

def combine : Piece → Piece → Piece
  | .empty, b => b
  | a, .empty => a
  | .ended, .ended => .ended
  | _, _ => .conflict

instance lifetimePiece : Resource Piece where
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
    Resource.valid (combine .live frame) → Resource.valid (combine .ended frame) := by
  cases frame <;> simp [Resource.valid, combine]

/-- Keeping an ended contribution is compatible with another copy of it. -/
theorem duplicate_end : combine .ended .ended = .ended := rfl

/-- The same key cannot have an Alive and an End contribution together. -/
theorem no_live_ended
    {ledger : Resource.Ledger Piece} (valid : Resource.Inv ledger)
    {key : Nat} {rest : List Piece}
    (pair : (ledger key).Perm (.live :: .ended :: rest)) : False :=
  Resource.validate_two valid pair rfl

/-- The token update rule cannot undo End while respecting every frame. -/
theorem cannot_revive :
    ¬ ∀ frame, Resource.valid (combine .ended frame) →
      Resource.valid (combine .live frame) := by
  intro update
  exact update .ended (by simp [Resource.valid, combine]) rfl

/-- End uses an ordinary frame-preserving token update. -/
theorem end_step
    {ledger : Resource.Ledger Piece} {key : Nat} {rest : List Piece}
    (live : (ledger key).Perm (.live :: rest)) :
    Resource.Step ledger (ledger.set key (.ended :: rest)) :=
  Resource.Step.update ledger key .live .ended rest live end_frame


/-- A ledger consequence of End. The source proof of death is obtained
by consuming Alive. Issuance and absence are properties of the model. -/
def DeadAt (world : Resource.World Piece) (key : Nat) : Prop :=
  key ∈ world.issued ∧ Piece.live ∉ world.ledger key

private theorem empty_sum_has_no_live {tokens : List Piece}
    (h : Resource.sum tokens = .empty) : Piece.live ∉ tokens := by
  induction tokens with
  | nil => simp
  | cons a rest ih =>
      cases a with
      | empty => exact fun hmem => ih h (by simpa using hmem)
      | live | ended | conflict =>
          change combine _ (Resource.sum rest) = .empty at h
          generalize Resource.sum rest = total at h
          cases total <;> simp [combine] at h

private theorem update_preserves_nonlive {a b : Piece}
    (old : a ≠ .live) (valid : Resource.valid a)
    (update : ∀ frame, Resource.valid (combine a frame) →
      Resource.valid (combine b frame)) : b ≠ .live := by
  intro revived
  subst b
  cases a with
  | empty => exact update .live (by simp [Resource.valid, combine]) rfl
  | live => exact old rfl
  | ended => exact cannot_revive update
  | conflict => exact valid rfl

private theorem live_frame_empty (frame : Piece)
    (valid : Resource.valid (combine .live frame)) : frame = .empty := by
  cases frame <;> simp_all [Resource.valid, combine]

private theorem split_nonlive {a b : Piece} (head : combine a b ≠ .live)
    (valid : Resource.valid (combine a b)) : a ≠ .live ∧ b ≠ .live := by
  cases a <;> cases b <;> simp_all [Resource.valid, combine]

private theorem merge_nonlive {a b : Piece} (left : a ≠ .live) (right : b ≠ .live) :
    combine a b ≠ .live := by
  cases a <;> cases b <;> simp_all [combine]

/-- Once End consumes the live contribution, a duplicable ghost fact can
record that the issued key has no live contribution. -/
theorem end_dead {world : Resource.World Piece} {key : Nat} {rest : List Piece}
    (inv : Resource.Inv world.ledger)
    (issued : key ∈ world.issued)
    (live : (world.ledger key).Perm (.live :: rest)) :
    DeadAt { world with ledger := world.ledger.set key (.ended :: rest) } key := by
  have valid := inv key
  rw [Resource.sum_perm live] at valid
  change Resource.valid (combine .live (Resource.sum rest)) at valid
  have empty := live_frame_empty (Resource.sum rest) valid
  exact ⟨issued, by simpa [Resource.Ledger.set] using empty_sum_has_no_live empty⟩

/-- The public death fact survives further lawful token operations. In the
Create case, historical freshness is needed even if the key has no tokens. -/
theorem dead_preserved {world next : Resource.World Piece} {key : Nat}
    (inv : Resource.Inv world.ledger) (dead : DeadAt world key)
    (step : Resource.WorldStep world next) : DeadAt next key := by
  refine ⟨step.remembers dead.1, ?_⟩
  have unchanged (l : Nat) (tokens : List Piece) (different : key ≠ l) :
      Piece.live ∉ world.ledger.set l tokens key := by
    simpa [Resource.Ledger.set, different] using dead.2
  cases step with
  | create l v fresh _ _ =>
      exact unchanged l [v] (fun same => fresh (same ▸ dead.1))
  | split l a b rest occupied =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ combine a b :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have parts := split_nonlive (Ne.symm no_live.1) (Resource.validate inv occupied)
        simp [Resource.Ledger.set, Ne.symm parts.1, Ne.symm parts.2, no_live.2]
      · exact unchanged l (a :: b :: rest) same
  | merge l a b rest occupied =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ a :: b :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have head := merge_nonlive (Ne.symm no_live.1) (Ne.symm no_live.2.1)
        change Piece.live ∉ world.ledger.set key (combine a b :: rest) key
        simp [Resource.Ledger.set, Ne.symm head, no_live.2.2]
      · exact unchanged l (combine a b :: rest) same
  | update l a b rest occupied preserves =>
      by_cases same : key = l
      · subst l
        have no_live : Piece.live ∉ a :: rest :=
          fun h => dead.2 (occupied.mem_iff.mpr h)
        simp only [List.mem_cons, not_or] at no_live
        have head := update_preserves_nonlive (Ne.symm no_live.1)
          (Resource.validate inv occupied) preserves
        simp [Resource.Ledger.set, Ne.symm head, no_live.2]
      · exact unchanged l (b :: rest) same

/-- A death fact from End remains valid along any subsequent token trace. -/
theorem dead_after_steps {world next : Resource.World Piece} {key : Nat}
    (inv : Resource.Inv world.ledger) (dead : DeadAt world key)
    (steps : Resource.WorldSteps world next) : DeadAt next key := by
  have preserved : Resource.Inv next.ledger ∧ DeadAt next key := by
    induction steps with
    | refl => exact ⟨inv, dead⟩
    | tail _ step ih => exact ⟨step.valid ih.1, dead_preserved ih.1 ih.2 step⟩
  exact preserved.2

end Proverb.LifetimeResource

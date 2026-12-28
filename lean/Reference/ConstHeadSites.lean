import Reference.Validity.ConstHead
import Reference.Validity.Transform

/-! An incremental form of the existing const-head admission stage. Preserve
the successful list order as well as the freshness dependency between sites. -/
namespace Reference.ConstHeadSites
open Validity Validity.ConstHead

inductive State where
  | pending (seen : List Nat) (todo : List Argument)
  | done (seen : List Nat)

inductive Site where
  | parameter | literal | finish

-- schedule: Coherence | parameter, literal, finish
-- spec: gen.impl.const
def applySite : Site → State → Change State Unit
  -- site-case: parameter | gen.impl.const
  | .parameter, .pending seen (.parameter n :: rest) =>
    if n ∈ seen then .reject () else .advance (.pending (n :: seen) rest)
  -- site-case: literal | gen.impl.const
  | .literal, .pending _ (.literal _ :: _) => .reject ()
  -- site-case: finish | gen.impl.const
  | .finish, .pending seen [] => .advance (.done seen)
  | _, _ => .blocked

-- spec: gen.impl.const
private def answer : Except Unit State → Except Unit (List Nat)
  | .error _ => .error ()
  | .ok (.done seen) => .ok seen
  | .ok (.pending seen xs) => (stage seen).check xs

private theorem at_empty (seen : List Nat) : (stage seen).check [] = .ok seen := rfl

private theorem at_parameter (seen : List Nat) (n : Nat) (xs : List Argument) :
    (stage seen).check (.parameter n :: xs) =
      if n ∈ seen then .error () else (stage (n :: seen)).check xs := by
  by_cases h : n ∈ seen <;> simp [stage, Stage.ofDecision, typeOf, Types.scanConsts, h, Except.mapError]

-- plumbing: one fewer pending argument or a terminal answer
private def rank : Except Unit State → Nat
  | .ok (.pending _ xs) => xs.length + 1
  | _ => 0

-- spec: gen.impl.const
private def Final : Except Unit State → Except Unit (List Nat) → Prop
  | .error e, out => out = .error e
  | .ok (.done seen), out => out = .ok seen
  | _, _ => False

-- spec: gen.impl.const
def scheduled : Normalization (Fires applySite) Final where
  meaning := answer
  smaller t s := rank t < rank s
  wellFounded := (measure rank).wf
  preserves := by
    rintro (_ | (⟨seen, xs⟩ | done)) t edge
    · exact False.elim edge
    all_goals obtain ⟨site,h⟩ := edge
    · cases xs with
      | nil => cases site <;> cases h; exact at_empty _
      | cons x xs =>
        cases x with
        | literal _ => cases site <;> cases h; rfl
        | parameter n =>
          cases site <;> try cases h
          by_cases member : n ∈ seen <;> simp [applySite, member, Change.next] at h <;>
            subst t <;> simp [answer, at_parameter, member]
    · cases site <;> cases h
  decreases := by
    rintro (_ | (⟨seen, xs⟩ | done)) t edge
    · exact False.elim edge
    all_goals obtain ⟨site,h⟩ := edge
    · cases xs with
      | nil => cases site <;> cases h; exact Nat.zero_lt_one
      | cons x xs =>
        cases x with
        | literal _ => cases site <;> cases h; simp [rank]
        | parameter n =>
          cases site <;> try cases h
          by_cases member : n ∈ seen <;> simp [applySite, member, Change.next] at h <;>
            subst t <;> simp [rank]
    · cases site <;> cases h
  reads := by rintro (_ | (⟨_, _⟩ | _)) _ h <;> simp_all [Final, answer]
  stops := by
    rintro (_ | (⟨s,xs⟩ | _)) _ final t edge
    · exact edge
    · exact final
    · obtain ⟨site,h⟩ := edge; cases site <;> cases h
  progress := by
    rintro (_ | (⟨seen,xs⟩ | done))
    · exact .inl ⟨_,rfl⟩
    · right
      cases xs with
      | nil => exact ⟨_, .finish, rfl⟩
      | cons x xs =>
        cases x with
        | literal _ => exact ⟨_, .literal, rfl⟩
        | parameter n =>
          by_cases h : n ∈ seen
          · exact ⟨.error (), .parameter, by simp [applySite, h, Change.next]⟩
          · exact ⟨.ok (.pending (n::seen) xs), .parameter, by simp [applySite, h, Change.next]⟩
    · exact .inl ⟨_,rfl⟩

-- spec: gen.impl.const
theorem accepts_iff (seen final : List Nat) (xs : List Argument) :
    Steps (Fires applySite) (.ok (.pending seen xs)) (.ok (.done final)) ↔ Valid seen xs final := by
  change _ ↔ (stage seen).valid xs final
  rw [← (stage seen).accepts xs final]
  constructor
  · exact fun path => scheduled.preserves_steps path
  · intro good
    obtain ⟨state, path, term⟩ := scheduled.finishes (.ok (.pending seen xs))
    change Final state ((stage seen).check xs) at term
    rw [good] at term
    cases state with
    | error _ => cases term
    | ok w => cases w with
      | pending _ _ => exact False.elim term
      | done _ => cases term; exact path

end Reference.ConstHeadSites

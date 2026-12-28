import Reference.Validity.EquivalenceOrder
import Reference.Validity.Transform

namespace Reference.EquivalenceSites
open Validity Validity.EquivalenceOrder Validity.EquivalenceStage Validity.DerivedRelation

variable {ι : Type} {A : ι → Type} {schema : Schema ι} {r : ∀ i, A i → A i → Prop}

/-- Split by position, preserving the order and multiplicity of all other jobs. -/
-- plumbing: choose one pending obligation by its current position
private def pick : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, a :: xs => some (a, xs)
  | n+1, a :: xs => (pick n xs).map fun (b, tail) => (b, a :: tail)

private theorem pick_origin (h : pick n xs = some (b, rest)) :
    ∃ pre post, xs = pre ++ b :: post ∧ rest = pre ++ post := by
  induction n generalizing xs rest with
  | zero => cases xs <;> simp [pick] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], _, rfl, rfl⟩
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons a xs =>
      cases k : pick n xs with
      | none => simp [pick,k] at h
      | some pair =>
        rcases pair with ⟨v, tail⟩
        simp [pick,k] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨pre,post,rfl,rfl⟩ := ih k
        exact ⟨a::pre, post, rfl, rfl⟩

private theorem pick_at (pre post : List α) (job : α) :
    pick pre.length (pre ++ job :: post) = some (job, pre ++ post) := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [pick, ih]

inductive Site where
  | inspect (index : Nat)
  | finish | deriveFailure | helperFailure

-- plumbing: encode terminal success and native rejection in the common interface
private def finish : Outcome → Change (State ι) Outcome
  | .success => .advance (.done .success)
  | .deriveError => .reject .deriveError
  | .helperError => .reject .helperError

/-- The explicit diagnostic policy selects the original fixed-pipeline model
or the version permitting an early helper failure. -/
-- schedule: Trait evidence | inspect, finish, derive failure, helper failure
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def applySite (q : Query schema r) (allowHelper : Bool) : Site → State ι → Change (State ι) Outcome
  -- site-case: inspect | gen.derive.exact-equiv gen.std.exact-equiv.helper
  | .inspect i, .pending jobs seen =>
    match pick i jobs with
    | none => .blocked
    | some (job, rest) => .advance (.pending rest (merge seen (inspect q job)))
  -- site-case: finish | gen.derive.exact-equiv gen.std.exact-equiv.helper
  | .finish, .pending [] seen => finish seen
  -- site-case: deriveFailure | gen.derive.exact-equiv
  | .deriveFailure, .pending _ .deriveError => .reject .deriveError
  -- site-case: helperFailure | gen.std.exact-equiv.helper
  | .helperFailure, .pending _ .helperError => if allowHelper then .reject .helperError else .blocked
  | _, _ => .blocked

-- plumbing: the original machine stores the failure origin on its done node
def successor (change : Change (State ι) Outcome) : Option (State ι) :=
  change.next.map (fun | .ok s => s | .error e => .done e)

private theorem finish_next (o : Outcome) : successor (finish (ι := ι) o) = some (.done o) := by
  cases o <;> rfl

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem fires_iff (q : Query schema r) (allow : Bool) (s t : State ι) :
    (∃ site, successor (applySite q allow site s) = some t) ↔
      Step q s t ∨ (allow = true ∧ EarlyHelper s t) := by
  constructor
  · rintro ⟨site, h⟩
    cases s with
    | done _ => cases site <;> cases h
    | pending jobs seen =>
      cases site with
      | inspect n =>
        cases k : pick n jobs with
        | none => simp [applySite, k, successor, Change.next] at h
        | some pair =>
          rcases pair with ⟨j, tail⟩
          simp [applySite, k, successor, Change.next] at h; subst t
          obtain ⟨pre, post, rfl, rfl⟩ := pick_origin k
          exact .inl (.inl (.inspectOne pre post j seen))
      | finish =>
        cases jobs with
        | nil => rw [applySite, finish_next] at h; cases h; exact .inl (.inl (.finish seen))
        | cons _ _ => cases h
      | deriveFailure => cases seen <;> cases h; exact .inl (.inr (.deriveFailure jobs))
      | helperFailure => cases seen <;> cases allow <;> cases h; exact .inr ⟨rfl, .failed jobs⟩
  · rintro ((check | early) | ⟨rfl, helper⟩)
    · cases check with
      | inspectOne pre post j seen => exact ⟨.inspect pre.length, by simp [applySite, pick_at, successor, Change.next]⟩
      | finish seen => exact ⟨.finish, finish_next seen⟩
    · cases early; exact ⟨.deriveFailure, rfl⟩
    · cases helper; exact ⟨.helperFailure, rfl⟩

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def scheduled (q : Query schema r) := (normalization q).relabel
  (q := fun s t => ∃ site, successor (applySite q false site s) = some t)
  (fun s t => by simpa using fires_iff q false s t)

-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
def verdicts (q : Query schema r) := (verdictNormalization q).relabel
  (q := fun s t => ∃ site, successor (applySite q true site s) = some t)
  (fun s t => by simpa using fires_iff q true s t)
end Reference.EquivalenceSites

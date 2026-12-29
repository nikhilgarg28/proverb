import Reference.Validity.MatchPlan
import Reference.Validity.DropDischarge

/-! A committed decomposition cannot lose a linear component. This is
independent of which policy the language adopts for a bare fallback. -/
namespace Reference.Validity.MatchLinear
open MatchMove MatchPlan DropDischarge

variable (r : Reading) (o : Origin) (arms : List Pattern)

-- spec: values.match.move
theorem retained (a : Pattern) (f : Part) (m : f ∈ fields a) (lin : f.duty = .linear)
    (ok : commit r o arms a = .ok out) (taken : out.source = .moved) :
    f.bound = true ∧ f.key ∈ out.bound := by
  have h := (committed ..).mp ok
  have yes : f.bound = true := by
    rcases h.2 with ⟨_,_,plan⟩ | ⟨_,e,_⟩
    · cases b : f.bound
      · have live : Outstanding (leftovers a) := by
          apply Outstanding.exposed (f := .whole .linear f.key) (by decide) _ .linear
          exact List.mem_map.mpr ⟨f,(missed ..).mpr ⟨m,b⟩,by rw [lin]⟩
        exact False.elim (cannot_plan live _ plan)
      · rfl
    · rw [e] at taken; cases taken
  rw [h.1]
  exact ⟨yes,(named ..).mpr ⟨_,m,yes,rfl⟩⟩

-- spec: values.match.move
theorem cannot_omit (a : Pattern) (f : Part) (m : f ∈ fields a) (lin : f.duty = .linear)
    (skipped : f.bound = false) (yes : Moves r o arms a) :
    commit r o arms a = .error () := by
  cases ok : commit r o arms a with
  | error e => cases e; rfl
  | ok u =>
    obtain ⟨_,taken,_⟩ := ((committed ..).mp ok).2.resolve_right (fun h => h.1 yes)
    have b := (retained r o arms a f m lin ok taken).1
    rw [skipped] at b; cases b

-- spec: values.match.move
theorem no_double (a : Pattern) (unique : ((fields a).map Part.key).Nodup)
    (ok : commit r o arms a = .ok out) :
    out.bound.Nodup := by
  rw [((committed ..).mp ok).1,names]
  exact unique.sublist ((List.filter_sublist).map _)

end Reference.Validity.MatchLinear

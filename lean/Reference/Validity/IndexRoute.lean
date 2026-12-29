import Reference.Validity.IndexUse
import Reference.Validity.WitnessBinding

/-! Follow a supplied witness and read its actual index arguments. The
environment assigns an identity to the entire specialized dictionary.
An index obligation follows substitution of the caller's evidence. It
never changes the evidence route or the selected declaration. -/
namespace Reference.Validity.IndexRoute
open IndexUse WitnessRoute WitnessBinding

variable {I E : Type} (t : Table) (env : List Nat) (offers : Nat → List I)

-- spec: gen.trait.logical core.check.evidence
def read (q : Route) : Except Unit (Supply Nat I) :=
  match resolve t env q with
  | some k => .ok ⟨k,offers k⟩
  | none => .error ()

-- spec: gen.trait.logical core.check.evidence
theorem supplied (q : Route) (s : Supply Nat I) :
    read t env offers q = .ok s ↔
      Resolves t env q s.witness ∧ s.offered = offers s.witness := by
  cases s
  simp only [read,← resolved]
  cases resolve t env q <;> simp [eq_comm]
  rintro rfl; rfl

-- spec: gen.trait.logical core.check.evidence
def stage : Stage Route (Supply Nat I) Unit :=
  Stage.ofDecision (read t env offers)
    (fun q s => Resolves t env q s.witness ∧ s.offered = offers s.witness)
    (supplied t env offers)

variable (prove : Stage (I × I) Unit E)

-- spec: gen.trait.logical core.check.evidence
def useStage (target : List I) :=
  IndexUse.stage (stage t env offers) prove target

-- spec: gen.trait.logical core.check.evidence
theorem bound (q : Route) (target : List I) (u : Use Nat I) :
    (useStage t env offers prove target).check q = .ok u ↔
      Resolves t env q u.source.witness ∧ u.source.offered = offers u.source.witness ∧
      IndexProof.Matches prove (offers u.source.witness) target ∧ u.requested = target := by
  rw [useStage,IndexUse.accepted]
  change (_ ∧ _) ∧ _ ↔ _
  simp only [and_assoc]
  exact and_congr_right fun _ => and_congr_right fun eq => by rw [eq]

-- spec: gen.trait.logical core.check.evidence
theorem substitute_call (rs : List Route) (bs : List Nat) (ok : Instantiates t env rs bs)
    (q r : Route) (written : substitute rs q = some r) (target : List I) :
    (useStage t env offers prove target).check r =
      (useStage t bs offers prove target).check q := by
  have same := substitution t env rs bs ok q
  rw [written,Option.bind_some] at same
  simp only [useStage,IndexUse.stage,Stage.thenDo,stage,Stage.ofDecision,read,same]

-- spec: gen.trait.logical core.check.evidence
theorem absent (rs : List Route) (bs : List Nat) (ok : Instantiates t env rs bs)
    (q : Route) (missing : substitute rs q = none) (target : List I) :
    (useStage t bs offers prove target).check q = .error (.inl ()) := by
  have same := substitution t env rs bs ok q
  rw [missing,Option.bind_none] at same
  simp only [useStage,IndexUse.stage,Stage.thenDo,stage,Stage.ofDecision,read,← same]
  rfl

end Reference.Validity.IndexRoute

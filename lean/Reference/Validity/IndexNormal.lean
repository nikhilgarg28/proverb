import Reference.Validity.IndexRequest

/-! One instance of the proof judgment compares the normal forms of
the two terms under the given evidence. It does not assume decidability
of equality on arbitrary logical values. For Core use, input evidence
has already fixed the normalization, including associated types. -/
namespace Reference.Validity.IndexNormal
open IndexProof

variable {I K : Type} [DecidableEq K] (key : I → K)

-- spec: gen.trait.logical core.check.evidence
def check (ab : I × I) : Except Unit Unit :=
  if key ab.1 = key ab.2 then .ok () else .error ()

-- spec: gen.trait.logical core.check.evidence
theorem checked (ab : I × I) (u : Unit) :
    check key ab = .ok u ↔ key ab.1 = key ab.2 := by
  cases u; simp [check]

-- spec: gen.trait.logical core.check.evidence
def stage : Stage (I × I) Unit Unit :=
  Stage.ofDecision (check key) (fun ab _ => key ab.1 = key ab.2) (checked key)

-- spec: gen.trait.logical core.check.evidence
theorem normalized (xs ys : List I) :
    Matches (stage key) xs ys ↔ xs.map key = ys.map key := by
  constructor
  · exact meaning (stage key) key (fun _ _ h => h) xs ys
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact fun _ => .nil
      | cons => intro h; contradiction
    | cons x xs ih =>
      cases ys with
      | nil => intro h; contradiction
      | cons y ys =>
        intro h
        obtain ⟨a,b⟩ := List.cons.inj h
        exact .cons a (ih ys b)

-- spec: gen.trait.logical core.check.evidence
theorem exact_terms [DecidableEq I] (xs ys : List I) :
    IndexProof.check (stage (id : I → I)) xs ys = .ok ys ↔ xs = ys := by
  simp [IndexProof.checked,normalized]

-- spec: gen.trait.logical core.check.evidence
theorem explicit_evidence (t : WitnessRoute.Table) (env : List Nat)
    (offers : Nat → List I) (q : WitnessRoute.Route) (target : List I) (u : IndexUse.Use Nat I) :
    (IndexRoute.useStage t env offers (stage key) target).check q = .ok u ↔
      WitnessRoute.Resolves t env q u.source.witness ∧
      u.source.offered = offers u.source.witness ∧
      (offers u.source.witness).map key = target.map key ∧ u.requested = target := by
  rw [IndexRoute.bound,normalized]

end Reference.Validity.IndexNormal

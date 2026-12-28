import Reference.Validity.DecisionCall
import Reference.Validity.Equivalence

/-! Admission of a stated decision requires both the correct statement
and an inhabitant of it. A discharged signature can be used without
access to the statement or helper bodies. -/
namespace Reference.Validity.NamedDecision
open DecisionHeader DecisionCall DecisionFact Reference.Validity.Equivalence

variable {X : Type} {n : Nat} (m : Meaning X) (g : DeciderReach.Graph n) (f : Owner)

-- spec: logic.decide.fn.proof
structure Request where
  named : Named n
  proof : Body (Proof m f named)

-- spec: logic.decide.fn.proof logic.decide.decider
structure Export (m : Meaning X) where
  signature : Signature
  correct : Correct m signature

-- spec: logic.decide.fn.proof logic.decide.computes
def submit (req : Request (n := n) m f) : Except Unit (Export m) :=
  match checkedHeader : register f req.named (DeciderSignature.summarize g req.named.test) with
  | .error _ => .error ()
  | .ok s =>
    match req.proof with
    | .proved law =>
      have accepted := (registered g ..).mp checkedHeader
      have attachedProof := (attached ..).mpr accepted.2
      .ok ⟨s,(certified m f req.named s attachedProof).mpr law⟩
    | _ => .error ()

-- spec: logic.decide.fn.proof logic.decide.computes
def Admissible (req : Request (n := n) m f) :=
  (¬ DeciderReach.Reaches g .classical req.named.test ∧
   ¬ DeciderReach.Reaches g .choose req.named.test) ∧
  Eligible f ∧ Matches f req.named ∧ Supplies req.proof

-- spec: logic.decide.fn.proof logic.decide.computes
theorem submitted (req : Request (n := n) m f) (out : Export m) :
    submit m g f req = .ok out ↔ Admissible m g f req ∧ out.signature = stated f req.named := by
  unfold submit
  split
  · rename_i failed
    have no : ¬ Admissible m g f req := by
      rintro ⟨safe,eligible,matchesP,_⟩
      have yes := (registered g f req.named _).mpr ⟨safe,eligible,matchesP,rfl⟩
      rw [failed] at yes; contradiction
    simp [no]
  · rename_i s ok
    obtain ⟨safe,eligible,shape,rfl⟩ := (registered ..).mp ok
    split
    · rename_i law valid
      have yes : Admissible m g f req :=
        ⟨safe,eligible,shape,valid.symm ▸ Supplies.proved law⟩
      cases out
      simp [yes,eq_comm]
    · rename_i bad
      have no : ¬ Admissible m g f req := by
        rintro ⟨_,_,_,supplied⟩
        rcases req with ⟨p,body⟩
        cases body <;> simp_all <;> cases supplied
      simp [no]

-- spec: logic.decide.fn.proof
def stage : Stage (Request (n := n) m f) (Export m) Unit :=
  Stage.ofDecision (submit m g f)
    (fun req out => Admissible m g f req ∧ out.signature = stated f req.named) (submitted m g f)

-- spec: logic.decide.fn.proof logic.decide.decider
theorem usable (req : Request (n := n) m f) (out : Export m)
    (ok : submit m g f req = .ok out) (x : X) (code : Code) :
    select (m.facts x) (some out.signature) = .ok code ↔
      CanCall f (m.facts x) ∧ Has (m.facts x).bound req.named.proofBounds ∧
      Has (m.facts x).bound req.named.testBounds ∧ code = .stated req.named.test.val := by
  obtain ⟨⟨_,eligible,shape,_⟩,eq⟩ := (submitted ..).mp ok
  exact stated_call f req.named _ ((attached ..).mpr ⟨eligible,shape,eq⟩) _ _

-- spec: logic.decide.fn.proof logic.decide.facts
theorem reading (req : Request (n := n) m f) (out : Export m)
    (ok : submit m g f req = .ok out) (x : X) (code : Code)
    (selected : select (m.facts x) (some out.signature) = .ok code) :
    (m.value code x = true ↔ m.claim f.name x) ∧
    (m.value code x = false ↔ ¬ m.claim f.name x) := by
  have owner : out.signature.owner = f.name := by
    rw [((submitted ..).mp ok).2]; rfl
  rw [← owner]
  exact ⟨facts m _ out.correct x _ selected true, facts m _ out.correct x _ selected false⟩

-- spec: logic.decide.fn.proof logic.decide.fn
theorem sealed (x : X) (s : Signature) (other : Meaning X) (same : m.facts x = other.facts x) :
    select (m.facts x) (some s) = select (other.facts x) (some s) := by rw [same]

-- spec: logic.decide.fn.proof logic.decide.known
theorem opening (m : Meaning X) (out : Export m) (x : X) (code : Code)
    (selected : select (m.facts x) (some out.signature) = .ok code)
    (body : Prop) (opened : m.claim out.signature.owner x ↔ body) (d : Decision body) :
    m.value code x = d.result :=
  Bool.eq_iff_iff.mpr (((invoke m _ out.correct x _ selected).correct.trans opened).trans d.correct.symm)

end Reference.Validity.NamedDecision

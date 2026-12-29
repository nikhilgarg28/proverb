import Reference.Validity.CarryLayout

/-! Distinguish validation order from source order. The visits may
repeat any edge, but they must cover exactly the input edges. Output
positions belong to the original source, including repeated sites. -/
namespace Reference.Validity.CarrySchedule
open CarryParameter CarryLayout CarryGate JoinFactFresh VersionRead LoopExitBindings

variable {K V : Type} (p : K → Fact) (t : CarryParameter.Top) (i : Input K V)

-- spec: elab.kept
structure Visits (i : Input K V) where
  visits : List (Arm K (Site K V))
  same : ∀ a, a ∈ i.edges ↔ a ∈ visits

-- spec: elab.kept
def inspect (v : Visits i) : Except Error (List (Column K V)) := do
  let ks ← select p {i with edges := v.visits}
  return ks.map (issue p t i)

-- spec: elab.kept
theorem original (v : Visits i) : inspect p t i v = emit p t i := by
  rw [inspect,← CarryLayout.order p i _ v.same]
  rfl

-- spec: elab.kept
theorem independent (a b : Visits i) : inspect p t i a = inspect p t i b := by
  rw [original,original]

-- spec: elab.kept
theorem success (v : Visits i) (cs : List (Column K V)) :
    inspect p t i v = .ok cs ↔ CarryLayout.Valid p t i cs := by
  rw [original,emitted]

-- spec: elab.kept
theorem failure (v : Visits i) (e : Error) :
    inspect p t i v = .error e ↔ Rejected p i e := by
  rw [original,failed]

-- spec: elab.kept
def stage : Stage (Visits i) (List (Column K V)) Error :=
  ⟨fun _ => CarryLayout.Valid p t i,fun _ => Rejected p i,inspect p t i,
   success p t i,failure p t i⟩

-- spec: elab.kept logic.version
theorem instantiated (ok : emit p t i = .ok cs) (c : Column K V)
    (m : c ∈ cs) (s : Site K V) (arg : Fits p c.key s) :
    read s.now (KeptProofInit.skeleton c.parameter) = (s.locals c.key).type := by
  rw [(at_key p t i ok c m).1,KeptProofInit.recover]
  exact arg.symm

end Reference.Validity.CarrySchedule

import Reference.Validity.AliasCell
import Reference.Validity.BundleReaders

/-! Independent uses are compared with every live reservation. The comparison list is internal to the source judgment. No order for serializing the resulting evidence in Core is assumed. Old observations and addresses are not reads of current contents. -/
namespace Reference.Validity.AliasGuard
open SepPair SepPairs SepFootprint YieldBase

-- spec: values.alias.exclusive
inductive Time where
  | runtime | logical
  deriving DecidableEq

-- spec: values.alias.exclusive
inductive Query where
  | current (phase : Time) (use : Use)
  | snapshot (key : Nat)
  | model (key : Nat)
  | pointer (p : SepPath.Place)

variable (s : SepHoles.Solver) (env : List Use)

-- spec: values.alias.exclusive core.check.hold values.exclusive
def Clear (u : Use) :=
  ∃ gs ts, SepPlan.Demands (against u env) gs ∧ Each s.valid gs ts

-- spec: values.alias.exclusive core.check.hold values.exclusive
def test (u : Use) : Except Unit Unit :=
  match (SepHoles.stage s).check (against u env) with
  | .ok _ => .ok ()
  | .error _ => .error ()

-- spec: values.alias.exclusive core.check.hold values.exclusive
theorem tested (u : Use) : test s env u = .ok () ↔ Clear s env u := by
  unfold test
  constructor
  · split
    · rename_i ts h
      obtain ⟨_,a,b⟩ := (SepHoles.accepted ..).mp h
      exact fun _ => ⟨_,ts,a,b⟩
    · intro h; cases h
  · rintro ⟨_,_,a,b⟩
    rw [(SepHoles.accepted ..).mpr ⟨_,a,b⟩]

-- spec: values.alias.exclusive
inductive Available : Query → Prop where
  | current : Clear s env u → Available (.current phase u)
  | snapshot : Available (.snapshot i)
  | model : Available (.model i)
  | pointer : Available (.pointer p)

-- spec: values.alias.exclusive
def check : Query → Except Unit Unit
  | .current _ u => test s env u
  | _ => .ok ()

-- spec: values.alias.exclusive
theorem checked (q : Query) (v : Unit) : check s env q = .ok v ↔ Available s env q := by
  cases v
  constructor
  · cases q with
    | current => exact fun h => .current ((tested ..).mp h)
    | _ => intro; constructor
  · intro h
    cases h with
    | current h => exact (tested ..).mpr h
    | _ => rfl

-- spec: values.alias.exclusive
def stage := Stage.ofDecision (check s env) (fun q _ => Available s env q) (checked s env)

-- spec: values.alias.exclusive
theorem timeless (i : Nat) (p : SepPath.Place) :
    (stage s env).check (.model i) = .ok () ∧
    (stage s env).check (.snapshot i) = .ok () ∧
    (stage s env).check (.pointer p) = .ok () := ⟨rfl,rfl,rfl⟩

-- spec: values.alias.exclusive
theorem same (u : Use) :
    (stage s env).check (.current .runtime u) = (stage s env).check (.current .logical u) := rfl

variable (k : SepProof.Kernel) (recheck : SepHoles.Rechecks s k) (sound : SepProof.Correct k v)
include recheck sound

-- spec: values.alias.exclusive core.check.hold values.exclusive
theorem permits (h : Clear s env u) : RestAccess.CanUse v env u := by
  obtain ⟨_,ts,a,b⟩ := h
  have ok := (SepHoles.accepted ..).mpr ⟨_,a,b⟩
  exact (holds ..).mp fun _ m => SepHoles.safe s k recheck sound ok m

-- spec: values.alias.exclusive core.check.hold values.exclusive
theorem blocked (phase : Time) (mem : y ∈ env) (meet : Share v x.place y.place)
    (bad : y.mode = .write ∨ x.mode ≠ .read) :
    (stage s env).check (.current phase x) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  change Available _ _ _ at h
  cases h with
  | current h =>
    have a := permits s env k recheck sound h _ mem meet
    rcases bad with w|w
    · cases w.symm.trans a.2
    · exact w a.1

end Reference.Validity.AliasGuard

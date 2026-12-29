import Reference.Validity.AliasBind

/-! The store here is the portion of the program accessible through the received parameter. Other code has its own store. Its independent queries are checked against the whole live context. A use through this name checks its own projections against all younger loans as well. -/
namespace Reference.Validity.AliasStep
open AliasGuard AliasFocus AliasCell YieldBase SepPair

variable {S V : Type}

-- spec: values.alias values.alias.meaning core.check.hold
abbrev Layout (S V : Type) := SepPath.Path → Lens S (Option V)

-- spec: values.alias values.alias.meaning core.check.hold
inductive Event (V : Type) where
  | through (p : SepPath.Path) (a : Act V)
  | outside (q : Query)

-- spec: values.alias values.alias.meaning core.check.hold
structure Result (S V : Type) where
  state : S
  observed : Option V

-- spec: values.alias values.alias.meaning core.check.hold
def request (key : Nat) (p : SepPath.Path) (a : Act V) : Use := ⟨⟨key,p⟩,demand a⟩

-- spec: values.alias values.alias.meaning core.check.hold
def record (l : Lens S (Option V)) (s : S) (r : Out V) : Result S V :=
  ⟨l.put s r.after,r.observed⟩

variable (solver : SepHoles.Solver) (env : List Use) (key : Nat) (m : Loan)
  (layout : Layout S V) (s : S)

-- spec: values.alias values.alias.meaning core.check.hold
inductive UseAt : Event V → Result S V → Prop where
  | outside : Available solver env q → UseAt (.outside q) ⟨s,none⟩
  | through : Clear solver env (request key p a) →
      Effect m ((layout p).get s) a o → UseAt (.through p a) (record (layout p) s o)

-- spec: values.alias values.alias.meaning core.check.hold
def step : Event V → Except Unit (Result S V)
  | .outside q => (fun _ => ⟨s,none⟩) <$> AliasGuard.check solver env q
  | .through p a => do
    let _ ← test solver env (request key p a)
    record (layout p) s <$> run m ((layout p).get s) a

-- spec: values.alias values.alias.meaning core.check.hold
theorem stepped (e : Event V) (out : Result S V) :
    step solver env key m layout s e = .ok out ↔ UseAt solver env key m layout s e out := by
  constructor
  · cases e with
    | outside q =>
      rw [step,map_ok]
      rintro ⟨_,h,rfl⟩
      exact .outside ((checked ..).mp h)
    | through p a =>
      rw [step,bind_ok]
      rintro ⟨⟨⟩,h,r⟩
      obtain ⟨_,o,rfl⟩ := (map_ok ..).mp r
      exact .through ((tested ..).mp h) ((performed ..).mp o)
  · intro h
    cases h with
    | outside h => rw [step,map_ok]; exact ⟨(),(checked ..).mpr h,rfl⟩
    | through h o =>
      rw [step,bind_ok]
      exact ⟨(),(tested ..).mpr h,(map_ok ..).mpr ⟨_,(performed ..).mpr o,rfl⟩⟩

-- spec: values.alias values.alias.meaning core.check.hold
def stage := Stage.ofDecision (step solver env key m layout s)
  (UseAt solver env key m layout s) (stepped solver env key m layout s)

variable {solver env key m layout s}

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem unchanged (h : UseAt solver env key .shared layout s e out) : out.state = s := by
  cases h with
  | outside => rfl
  | through _ a => simp only [record,(AliasCell.shared a).2.1,Lens.same]

-- spec: values.alias values.alias.fixed core.check.hold
theorem assigns (p : SepPath.Path) (v : V)
    (h : UseAt solver env key m layout s (.through p (.assign v)) out) :
    m = .exclusive ∧ out.state = (layout p).put s (some v) ∧ (layout p).get out.state = some v := by
  cases h with
  | through _ a =>
    generalize (layout p).get s = x at a
    cases a; exact ⟨rfl,rfl,Lens.written ..⟩

-- spec: values.alias values.alias.fixed core.check.hold
theorem other (p : SepPath.Path) (a : Act V) (q : Lens S T)
    (indep : Independent (layout p) q)
    (h : UseAt solver env key m layout s (.through p a) out) : q.get out.state = q.get s := by
  cases h; exact indep ..

-- spec: values.alias core.check.hold values.alias.exclusive
theorem no_bypass (k : SepProof.Kernel) (recheck : SepHoles.Rechecks solver k)
    (sound : SepProof.Correct k v) (mem : y ∈ env)
    (h : UseAt solver env key m layout s (.through p a) out)
    (meet : SepFootprint.Share v ⟨key,p⟩ y.place) :
    demand a = .read ∧ y.mode = .read := by
  cases h with
  | through r _ => exact permits _ _ k recheck sound r _ mem meet

end Reference.Validity.AliasStep

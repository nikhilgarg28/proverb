import Reference.Validity.ContractCheck

/-! Every supplied definition goes to the ordinary body judgment,
without an adapter. Body checking receives the actual submission
and the authorized goal, with no fallback or extra assumption. -/
namespace Reference.Validity.ContractBody
open ContractPair ContractCheck SignatureView

variable {B O E : Type}

-- spec: gen.trait.contract gen.trait.default.override
def job (k : LawTarget.Key) (b : B) (out : Output) : OverrideMember.Job B :=
  ⟨k,out.goal.header,view out.goal.fields,b⟩

-- spec: gen.trait.contract gen.trait.default.override
def body (p : Stage (OverrideMember.Job B) O E) (k : LawTarget.Key) (b : B) :
    Stage Output (Output × O) E where
  check out := Prod.mk out <$> p.check (job k b out)
  valid out y := y.1 = out ∧ p.valid (job k b out) y.2
  rejects out err := p.rejects (job k b out) err
  accepts out y := by
    cases y
    simp [map_ok,p.accepts]
    exact ⟨fun ⟨h,v⟩ => ⟨v.symm,h⟩,fun ⟨v,h⟩ => ⟨h,v.symm⟩⟩
  errors out err := by
    rw [← p.errors]
    cases p.check (job k b out) <;> simp [Functor.map,Except.map]

-- spec: gen.trait.contract gen.trait.contract.restate gen.trait.default.override
def stage (e : Environment) (p : Stage (OverrideMember.Job B) O E) (k : LawTarget.Key) (b : B) :=
  (ContractCheck.stage e).thenDo (body p k b)

-- spec: gen.trait.contract gen.trait.contract.restate gen.trait.default.override
theorem checked (e : Environment) (p : Stage (OverrideMember.Job B) O E)
    (k : LawTarget.Key) (b : B) (q : Input) (y : Output) (o : O) :
    (stage e p k b).check q = .ok (y,o) ↔
      ContractCheck.Valid e q y ∧ p.valid (job k b y) o := by
  rw [Stage.accepts]
  change (∃ z, ContractCheck.Valid e q z ∧ y = z ∧ p.valid (job k b z) o) ↔ _
  constructor
  · rintro ⟨_,a,rfl,bh⟩; exact ⟨a,bh⟩
  · rintro ⟨a,bh⟩; exact ⟨_,a,rfl,bh⟩

-- spec: gen.trait.contract gen.trait.default.override
theorem no_adapter (e : Environment) (p : Stage (OverrideMember.Job B) O E)
    (k : LawTarget.Key) (b : B) (q : Input) (err : Fault) :
    (stage e p k b).check q = .error (.inl err) ↔ Rejects e q err :=
  (stage e p k b).errors ..

-- spec: gen.trait.contract gen.trait.default.override
theorem body_error (e : Environment) (p : Stage (OverrideMember.Job B) O E)
    (k : LawTarget.Key) (b : B) (q : Input) (err : E) :
    (stage e p k b).check q = .error (.inr err) ↔
      ∃ y, ContractCheck.Valid e q y ∧ p.rejects (job k b y) err :=
  (stage e p k b).errors ..

-- spec: gen.trait.contract gen.trait.default.override gen.trait.contract.restate
theorem regular (e : Environment) (p : Stage (OverrideMember.Job B) O E)
    (k : LawTarget.Key) (b : B) (q : Input) (y : Output) (o : O)
    (ok : (stage e p k b).check q = .ok (y,o)) (prior : Option LawTarget.Key) :
    OverrideMember.check p y.goal prior (some ⟨k,y.pair.written,b⟩) = .ok (.defined k o) ∧
    select y.pair.declared.fields y.pair.written.fields .concrete = (job k b y).contract ∧
    select y.pair.declared.fields y.pair.written.fields .throughBound = view y.pair.declared.fields := by
  obtain ⟨⟨_,_,pairOk⟩,valid⟩ := (checked ..).mp ok
  obtain ⟨a,views⟩ := agreement e y.pair y.goal ((ContractPair.matched ..).mpr pairOk)
  obtain ⟨same,h,_⟩ := (OverrideContract.matched ..).mp a
  exact ⟨(OverrideMember.accepted ..).mpr ⟨rfl,⟨same,h⟩,valid⟩,views⟩

-- spec: gen.trait.contract
theorem invariant (e : Environment) (p : Stage (OverrideMember.Job B) O E)
    (k : LawTarget.Key) (b : B) (q : Input) (f g : Nat → Nat)
    (hf : ContractNames.Faithful f) (hg : ContractNames.Faithful g) :
    (stage e p k b).check ⟨ContractRename.change f q.declared,ContractRename.change g q.written⟩ =
      (stage e p k b).check q := by
  simp only [stage,Stage.thenDo,ContractCheck.stage,ContractCheck.renamed e q f g hf hg]

end Reference.Validity.ContractBody

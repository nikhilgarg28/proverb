import Reference.Validity.RestateFields

/-! First align an ordinary resolved signature. Then expand written
openings and check visibility in declaration order. The resulting
records belong to the declaration. Clients receive only the bindings. -/
namespace Reference.Validity.ContractPublish
open ContractSyntax ContractAlign SignatureCall SignatureFields OverrideContract

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
structure Scope where
  frame : Frame
  audience : OpeningAudience.Audience

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
def publish (s : Scope) (p : Prepared) : Except SignatureEntry.Fault Contract :=
  Contract.mk p.header <$> scan s.audience s.frame p.fields

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
def Published (s : Scope) (p : Prepared) (d : Contract) :=
  d.header = p.header ∧ Scoped s.audience s.frame p.fields d.fields

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
theorem published (s : Scope) (p : Prepared) (d : Contract) :
    publish s p = .ok d ↔ Published s p d := by
  cases d
  simp [publish,map_ok,accepted,Published]
  exact ⟨fun ⟨a,b⟩ => ⟨b.symm,a⟩,fun ⟨a,b⟩ => ⟨b,a.symm⟩⟩

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
theorem failure (s : Scope) (p : Prepared) (e : SignatureEntry.Fault) :
    publish s p = .error e ↔ Failed s.audience s.frame p.fields e := by
  rw [publish,← rejected]
  cases scan s.audience s.frame p.fields <;> simp [Functor.map,Except.map]

-- spec: gen.trait.contract gen.trait.contract.restate logic.unfold.signature
def emission (s : Scope) : Stage Prepared Contract SignatureEntry.Fault :=
  ⟨Published s,fun p => Failed s.audience s.frame p.fields,publish s,published s,failure s⟩

-- spec: gen.trait.contract gen.trait.contract.restate
def stage (c : Context) (s : Scope) : Stage Schema Contract (Sum Unit SignatureEntry.Fault) :=
  (ContractSyntax.stage c).thenDo (emission s)

-- spec: gen.trait.contract gen.trait.contract.restate
theorem ready (c : Context) (s : Scope) (t : Schema) (d : Contract) :
    (stage c s).check t = .ok d ↔ ∃ p, ContractSyntax.Valid c t p ∧ Published s p d :=
  (stage c s).accepts t d

-- spec: gen.trait.contract
theorem consistent (c : Context) (s : Scope) (t : Schema) (f : Nat → Nat)
    (ok : ContractNames.Faithful f) :
    (stage c s).check (ContractRename.change f t) = (stage c s).check t := by
  simp only [stage,Stage.thenDo,ContractSyntax.stage,Stage.ofDecision,ContractRename.unchanged c t f ok]

-- spec: gen.trait.contract.restate logic.unfold.privacy
theorem visible (c : Context) (s : Scope) (t : Schema) (d : Contract)
    (ok : (stage c s).check t = .ok d) :
    ∀ b ∈ SignatureView.view d.fields,
      VisibleOpening.VisibleTo s.frame.policy s.audience b.type := by
  obtain ⟨p,_,_,fields⟩ := (ready ..).mp ok
  suffices ∀ f xs ys, Scoped s.audience f xs ys →
      ∀ b ∈ SignatureView.view ys, VisibleOpening.VisibleTo f.policy s.audience b.type from
    this _ _ _ fields
  intro f xs ys h
  induction h with
  | nil => simp [SignatureView.view]
  | cons one _ ih =>
    intro b mem
    simp only [SignatureView.view,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact (SignatureEntry.imported _ _ _ _ one s.frame).2.2
    · exact ih b tail

-- spec: gen.trait.contract.restate logic.unfold.signature
theorem client (c : Context) (s : Scope) (t : Schema) (d : Contract)
    (ok : (stage c s).check t = .ok d) (caller : Frame) :
    scan s.audience {caller with policy := s.frame.policy}
        (SignatureView.imported (SignatureView.view d.fields)) =
      .ok ((SignatureView.view d.fields).map fun b => ⟨b,[]⟩) := by
  obtain ⟨p,_,_,fields⟩ := (ready ..).mp ok
  exact SignatureView.reuse _ _ _ _ fields caller

end Reference.Validity.ContractPublish

import Reference.Validity.EntrySignature

/-! The exact assumptions and goals at the body boundary. The body judgment is a parameter so ordinary local proofs, charter introductions and contract calls use the same rules inside an extern. A foreign invocation has no way to insert proofs. -/
namespace Reference.Validity.EntryBody
open EntrySignature EntryRequirements

-- spec: trust.abi.definition
structure Context where
  thread : Option Nat
  permissions : List Item
  parameters : List Shape
  result : Shape
  assumptions : List Nat
  goals : List Nat

-- spec: trust.abi.definition
def initial (d : Decl) (o : Interface) : Context :=
  ⟨d.header.thread,d.header.needs,d.inputs.map Parameter.shape,d.result,[],o.facts⟩

variable {O E : Type} (body : Stage Context O E)

-- spec: trust.abi.definition
def verify (d : Decl) : Except Unit O := do
  let o ← EntrySignature.stage.check d
  (body.check (initial d o)).mapError fun _ => ()

-- spec: trust.abi.definition
def ValidBody (d : Decl) (v : O) :=
  ∃ o, EntrySignature.Valid d o ∧ body.valid
    ⟨d.header.thread,d.header.needs,d.inputs.map Parameter.shape,d.result,[],o.facts⟩ v

-- spec: trust.abi.definition
theorem verified (d : Decl) (v : O) : verify body d = .ok v ↔ ValidBody body d v := by
  simp only [verify,bind_ok,Stage.accepts,ValidBody,initial]
  refine exists_congr fun o => and_congr_right fun _ => ?_
  rw [← body.accepts]
  cases body.check _ <;> simp [Except.mapError]

-- spec: trust.abi.definition
def stage := Stage.ofDecision (verify body) (ValidBody body) (verified body)

-- spec: trust.abi.definition
theorem ordinary (ok : EntrySignature.Valid d o) (v : O) :
    (stage body).check d = .ok v ↔ body.valid (initial d o) v := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨m,h,b⟩
    cases EntrySignature.stage.unique h ok
    exact b
  · exact fun b => ⟨_,ok,b⟩

-- spec: trust.abi.definition
theorem no_proof (ok : ValidBody body d v) :
    ∃ o, EntrySignature.Valid d o ∧ (initial d o).assumptions = [] ∧
      Item.other ∉ (initial d o).permissions ∧ body.valid (initial d o) v := by
  obtain ⟨o,g,b⟩ := ok
  exact ⟨o,g,rfl,(fun h => by cases g.2.2.2.2.1 _ h),b⟩

-- spec: trust.abi.definition
inductive Audience where
  | proverb | foreign

-- spec: trust.abi.definition
def returning (o : Interface) : Audience → List Nat
  | .proverb => o.facts
  | .foreign => []

-- spec: trust.abi.definition
def prototype (d : Decl) := (d.inputs.map Parameter.shape,d.result)

-- spec: trust.abi.definition
theorem projected (ok : EntrySignature.Valid d o) :
    (∀ s ∈ (prototype d).1, Plain s) ∧ Plain (prototype d).2 ∧
      (returning o .proverb).map Give.proposition = d.gives ∧
      returning o .foreign = [] := by
  refine ⟨?_,ok.2.2.1,ok.2.2.2.1.symm,rfl⟩
  intro s h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  exact (ok.2.1 _ m).2

-- spec: trust.abi.definition
theorem erased (d : Decl) (h : Header) (gs : List Give) :
    prototype {d with header := h, gives := gs} = prototype d := rfl

/-- The guard establishes the proof at the internal call site. The zero arm
never needs a proof. The value and its evidence are local to the other arm. -/
-- spec: trust.abi.definition
def guarded {A : Type} (b : UInt32) (zero : A) (divide : b ≠ 0 → A) :=
  if nz : b ≠ 0 then divide nz else zero

-- spec: trust.abi.definition
theorem local_proof {A : Type} (b : UInt32) (zero : A) (divide : b ≠ 0 → A) :
    (b = 0 ∧ guarded b zero divide = zero) ∨
    ∃ nz : b ≠ 0, guarded b zero divide = divide nz := by
  unfold guarded
  split
  · exact .inr ⟨‹_›,rfl⟩
  · exact .inl ⟨Decidable.of_not_not ‹_›,rfl⟩

end Reference.Validity.EntryBody

import Reference.Validity.StakeTrace

/-! A single pending goal can carry a proof directly. Supplying the
witness needs no equality decision on the charter and no solver for
an arbitrary predicate. This also characterizes possible successes
independently of how a particular proof search resolves the goal. -/
namespace Reference.Validity.StakeCertificate
open Proverb Proverb.Charter StakePlan StakeCheck StakeStore

variable {R : Type} [Charter R] (p : Plan R)

-- spec: perm.rules
abbrev Report := Option (PLift (Holds p.need))

-- spec: perm.rules
inductive Accept : Report p → Outcome R → Prop where
  | free : p.need = .free → Accept none p.out
  | witnessed : Accept (some h) p.out

-- spec: perm.rules
def finish : Report p → Except Unit (Outcome R)
  | some _ => .ok p.out
  | none => match p.need with
    | .free => .ok p.out
    | _ => .error ()

-- spec: perm.rules
theorem finished (proof : Report p) (out : Outcome R) :
    finish p proof = .ok out ↔ Accept p proof out := by
  constructor
  · cases proof with
    | some w => intro h; cases h; exact .witnessed
    | none =>
      rw [finish]; split
      · intro h; cases h; exact .free (by assumption)
      · intro h; cases h
  · intro h; cases h with
    | witnessed => rfl
    | free eq => simp [finish,eq]

-- spec: perm.rules
def stage := Stage.ofDecision (finish p) (Accept p) (finished p)

-- spec: perm.rules
theorem possible (out : Outcome R) :
    (∃ proof, (stage p).check proof = .ok out) ↔ Holds p.need ∧ p.out = out := by
  constructor
  · rintro ⟨_,h⟩
    have ok : Accept p _ _ := (Stage.accepts ..).mp h
    cases ok with
    | witnessed => exact ⟨PLift.down (by assumption),rfl⟩
    | free eq => exact ⟨by rw [eq]; trivial,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨some ⟨h⟩,(Stage.accepts ..).mpr .witnessed⟩

variable {s : State R} {op : Call R}

-- spec: perm.rules
def Permitted (s : State R) (op : Call R) (out : Outcome R) :=
  ∃ req, Rule s op ⟨req,out⟩ ∧ Holds req

-- spec: perm.rules
theorem composition (s : State R) (op : Call R) (out : Outcome R) :
    (∃ q, (planStage s).check op = .ok q ∧ ∃ proof, (stage q).check proof = .ok out) ↔
      Permitted s op out := by
  simp only [possible]
  simp only [Stage.accepts]
  constructor
  · rintro ⟨⟨n,o⟩,rule,ok,rfl⟩
    exact ⟨n,rule,ok⟩
  · rintro ⟨n,rule,ok⟩
    exact ⟨⟨n,out⟩,rule,ok,rfl⟩

-- spec: perm.rules
theorem supplied (call : Legal s ev op out) : Permitted s op out := by
  obtain ⟨n,rule,pay⟩ := call
  exact ⟨n,rule,sound pay⟩

-- spec: perm.rules
theorem unique (a : Permitted s op out) (b : Permitted s op other) : out = other := by
  obtain ⟨n,first,_⟩ := a
  obtain ⟨m,second,_⟩ := b
  exact congrArg Plan.out ((planStage s).unique first second)

-- spec: perm.invariant perm.rules
theorem safe (inv : Safe s) (call : Permitted s op out) :
    Safe out.store ∧ StakePreserve.Returned out.store out.value := by
  obtain ⟨n,rule,pay⟩ := call
  obtain ⟨fresh,step|same⟩ := StakePreserve.refines inv.1 rule pay
  · exact ⟨⟨fresh,step_inv inv.2 step⟩,StakePreserve.receives inv rule⟩
  · exact ⟨same.symm ▸ inv,StakePreserve.receives inv rule⟩

-- spec: perm.asset perm.charter.empty perm.invariant perm.rules
theorem create (s : State R) (v : R) :
    (∃ out, Permitted s (.create v) out) ↔ valid v := by
  constructor
  · rintro ⟨_,_,rule,proof⟩; cases rule; exact proof
  · exact fun h => ⟨_,.valid v,.create,h⟩

end Reference.Validity.StakeCertificate

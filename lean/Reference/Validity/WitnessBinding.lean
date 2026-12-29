import Reference.Validity.WitnessRoute

/-! Compose a helper's formal evidence uses with the caller's actual
arguments. Paths concatenate after substitution, including a projected
bound followed by arbitrarily many supertrait steps. -/
namespace Reference.Validity.WitnessBinding
open WitnessRoute

-- spec: core.check.generic-logic core.check.evidence
inductive Instantiates (t : Table) (env : List Nat) : List Route → List Nat → Prop where
  | empty : Instantiates t env [] []
  | next : Resolves t env r b → Instantiates t env rs bs →
      Instantiates t env (r :: rs) (b :: bs)

-- spec: core.check.generic-logic core.check.evidence
def instantiate (t : Table) (env : List Nat) : List Route → Option (List Nat)
  | [] => some []
  | r :: rs => (resolve t env r).bind fun b =>
      (instantiate t env rs).map (b :: ·)

-- spec: core.check.generic-logic core.check.evidence
theorem instantiated (t : Table) (env : List Nat) (rs : List Route) (bs : List Nat) :
    instantiate t env rs = some bs ↔ Instantiates t env rs bs := by
  induction rs generalizing bs with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .empty
    · intro h; cases h; rfl
  | cons r rs ih =>
    simp only [instantiate,Option.bind_eq_some_iff,Option.map_eq_some_iff,resolved,ih]
    constructor
    · rintro ⟨_,h,_,rest,rfl⟩
      exact .next h rest
    · intro h
      cases h with
      | next first rest => exact ⟨_,first,_,rest,rfl⟩

-- spec: core.check.generic-logic core.check.evidence
def stage (t : Table) (env : List Nat) : Stage (List Route) (List Nat) Unit :=
  Stage.ofDecision (fun rs => match instantiate t env rs with
    | some bs => .ok bs
    | none => .error ()) (Instantiates t env)
    (by intro rs bs; rw [← instantiated]; cases instantiate t env rs <;> simp)

-- spec: core.check.generic-logic core.check.evidence
theorem position (t : Table) (env : List Nat) (rs : List Route) (bs : List Nat)
    (ok : Instantiates t env rs bs) (i : Nat) :
    rs[i]?.bind (resolve t env) = bs[i]? := by
  induction ok generalizing i with
  | empty => simp
  | next first _ ih =>
    cases i with
    | zero => exact (resolved ..).mpr first
    | succ n => exact ih n

-- spec: core.check.generic-logic core.check.evidence
def substitute (rs : List Route) (q : Route) : Option Route :=
  match q.source with
  | .supplied _ => some q
  | .argument i => rs[i]?.map fun r => {r with steps := r.steps ++ q.steps}

-- spec: core.check.generic-logic core.check.evidence
theorem substitution (t : Table) (env : List Nat) (rs : List Route) (bs : List Nat)
    (ok : Instantiates t env rs bs) (q : Route) :
    (substitute rs q).bind (resolve t env) = resolve t bs q := by
  cases q with
  | mk src steps =>
    cases src with
    | supplied => rfl
    | argument i =>
      simp only [substitute,resolve,start,← position t env rs bs ok i]
      cases rs[i]? with
      | none => rfl
      | some r =>
        simp only [Option.map_some,Option.bind_some,resolve,composed]
        cases start env r.source <;> rfl

-- spec: core.check.generic-logic core.check.evidence
theorem distinct (t : Table) (env : List Nat) (rs : List Route) (bs : List Nat)
    (ok : Instantiates t env rs bs) (i j : Nat) (ne : bs[i]? ≠ bs[j]?) :
    rs[i]? ≠ rs[j]? := by
  rw [← position t env rs bs ok i,← position t env rs bs ok j] at ne
  exact fun same => ne (by rw [same])

end Reference.Validity.WitnessBinding

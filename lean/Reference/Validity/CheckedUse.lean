import Reference.Validity.CheckedReplay

/-! Between lookup of a visible, unambiguous source and delivery of
the equation, require both definition and use-site judgments. The
resolved arguments and application facts are indexed by arity. -/
namespace Reference.Validity.CheckedUse
open CheckedBody EquationPattern OpeningAccess
open OpeningRecord (Request Receipt)

-- spec: logic.unfold.checked
structure Input where
  declaration : Declaration
  origin : Target
  args : (n : Nat) → Args n
  context : (n : Nat) → StrategyEquation.Context n

-- spec: logic.unfold.checked
def request (q : Input) (b : NameGrant.Body) : Request :=
  ⟨q.declaration.key,q.origin,b,q.context b.arity,q.args b.arity⟩

-- spec: logic.unfold.checked
def openAt (p : Rules) (c : Caller) (q : Input) : Except Unit Receipt :=
  match release p q.declaration with
  | .error e => .error e
  | .ok b => OpeningRecord.issue c (request q b)

-- spec: logic.unfold.checked
def Valid (p : Rules) (c : Caller) (q : Input) (o : Receipt) :=
  ∃ b, CheckedBody.Valid p q.declaration b ∧ OpeningRecord.Valid c (request q b) o

-- spec: logic.unfold.checked
theorem opened (p : Rules) (c : Caller) (q : Input) (o : Receipt) :
    openAt p c q = .ok o ↔ Valid p c q o := by
  simp only [openAt,Valid,← CheckedBody.accepted,← OpeningRecord.recorded]
  cases release p q.declaration <;> simp

-- spec: logic.unfold.checked
theorem rejected (p : Rules) (c : Caller) (q : Input) (e : Unit) :
    openAt p c q = .error e ↔ ¬ ∃ o, Valid p c q o := by
  cases e
  simp only [← opened]
  cases openAt p c q <;> simp

-- spec: logic.unfold.checked
def stage (p : Rules) (c : Caller) : Stage Input Receipt Unit :=
  ⟨Valid p c,fun q _ => ¬ ∃ o, Valid p c q o,openAt p c,opened p c,rejected p c⟩

-- spec: logic.unfold.checked
theorem generated (p : Rules) (c : Caller) (q : Input) (o : Receipt)
    (ok : openAt p c q = .ok o) :
    CheckedReplay.replay p q.declaration o = true ∧ Allowed c q.origin ∧
    ∃ b, q.declaration.form = .logical b ∧ Checks p q.declaration ∧
      (q.context b.arity).application (q.args b.arity) = true ∧
      o.equation.left = fill (q.args b.arity) (head b.arity q.declaration.key) ∧
      o.equation.right = fill (q.args b.arity) b.rhs := by
  obtain ⟨b,body,app,allowed,id,v,l,r⟩ := (opened ..).mp ok
  exact ⟨(CheckedReplay.replayed ..).mpr
    ⟨b,body,id,v,q.args b.arity,l.symm,r.symm⟩,allowed,b,body.1,body.2,app,l,r⟩

-- spec: logic.unfold.checked
theorem unavailable (p : Rules) (c : Caller) (q : Input)
    (missing : release p q.declaration = .error ()) : openAt p c q = .error () := by
  rw [openAt,missing]

-- spec: logic.unfold.checked logic.unfold.application
theorem obligation (p : Rules) (c : Caller) (q : Input) (b : NameGrant.Body)
    (body : q.declaration.form = .logical b)
    (failed : (q.context b.arity).application (q.args b.arity) = false) :
    openAt p c q = .error () := by
  apply (rejected ..).mpr
  rintro ⟨_,b',⟨form,_⟩,yes,_⟩
  cases Form.logical.inj (form.symm.trans body)
  exact Bool.noConfusion (failed.symm.trans yes)

end Reference.Validity.CheckedUse

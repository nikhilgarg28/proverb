import Reference.Validity.EntryOpen

/-! At a pinned call the proof field contains the argument of the checked proposition Period.over. Its absence differs from a proof at a different key. The permission operand has been located by ordinary call rules. Its type is checked independently of the callee's logical argument. -/
namespace Reference.Validity.EntryClose
open EntryMethod EntryValue

-- spec: core.check.enter.key core.check.enter.pinned
structure Call where
  fn : Member
  self : Receiver
  key : Key
  payment : Operand
  over : Option Key
  extras : List AuxPins.Operand

variable (e : Env) (p : Pin)

-- spec: core.check.enter.key core.check.enter.pinned
def Matches (a : Call) :=
  a.fn = EntryMethod.exit p ∧ a.self = p.self ∧ a.key = p.key ∧ a.extras = p.args

instance (a : Call) : Decidable (Matches p a) := by unfold Matches; infer_instance

-- spec: core.check.enter.key core.check.enter.pinned
def Valid (a : Call) (out : Option Token) :=
  Matches p a ∧ ((given p = false ∧ a.over = none) ∨
    (given p = true ∧ a.over = some p.key)) ∧
  Pass (due e p) (e.copyable (due e p)) a.payment out

-- spec: core.check.enter.key core.check.enter.pinned
def check (a : Call) : Except Unit (Option Token) :=
  if Matches p a ∧ a.over = (if given p then some p.key else none) then
    take (due e p) (e.copyable (due e p)) a.payment
  else .error ()

-- spec: core.check.enter.key core.check.enter.pinned
theorem checked (a : Call) (out : Option Token) :
    check e p a = .ok out ↔ Valid e p a out := by
  cases h : given p <;> simp [check,guard_success,taken,Valid,h,and_assoc]

-- spec: core.check.enter.key core.check.enter.pinned
def stage := Stage.ofDecision (check e p) (Valid e p) (checked e p)

variable {e p}

-- spec: core.check.enter.key core.check.enter.pinned
theorem wrong (bad : a.key ≠ p.key ∨ a.fn ≠ EntryMethod.exit p ∨ a.self ≠ p.self) :
    (stage e p).check a = .error () := by
  rw [Stage.errors]
  rintro ⟨_,⟨f,x,k,_⟩,_⟩
  exact bad.elim (· k) fun h => h.elim (· f) (· x)

-- spec: core.check.enter.key core.check.enter.pinned
theorem replaceable (ok : Valid e p a out) (nonce : Nat) :
    let t : Token := ⟨due e p,nonce⟩
    Valid e p {a with payment := ⟨some t,a.payment.mode⟩} (out.map fun _ => t) :=
  ⟨ok.1,ok.2.1,substitute ok.2.2 nonce⟩

-- spec: core.check.enter.key
def finish (e : Env) (k : Key) (o : Operand) : Except Unit (Key × Option Token) :=
  Prod.mk k <$> take (e.periodHeld k) (e.copyable (e.periodHeld k)) o

-- spec: core.check.enter.key
def Ended (e : Env) (k : Key) (o : Operand) (r : Key × Option Token) :=
  r.1 = k ∧ Pass (e.periodHeld k) (e.copyable (e.periodHeld k)) o r.2

-- spec: core.check.enter.key
theorem finished (e : Env) (k : Key) (o : Operand) (r : Key × Option Token) :
    finish e k o = .ok r ↔ Ended e k o r := by
  rcases r with ⟨y,t⟩
  simp [finish,map_ok,taken,Ended,eq_comm (a := y)]
  exact and_comm

-- spec: core.check.enter.key
def ending (e : Env) (k : Key) := Stage.ofDecision (finish e k) (Ended e k) (finished e k)

-- spec: core.check.enter.key
theorem both (h : Ended e k operand r) (c : Valid e p a out)
    (during : given p = true) (fromEnd : a.over = some r.1) :
    p.key = k ∧ Pass (e.body p.instanceId k) (e.copyable (e.body p.instanceId k)) a.payment out := by
  have fact : a.over = some p.key := by simpa [during] using c.2.1
  have eq := (Option.some.inj (fact.symm.trans fromEnd)).trans h.1
  exact ⟨eq,by simpa [due,during,eq] using c.2.2⟩

end Reference.Validity.EntryClose

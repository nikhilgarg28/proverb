import Reference.Validity.LoanAgreement
import Reference.Validity.LoanTime

/-! Example proof provider. Keys identify already typed terms,
and facts give their propositions. In the litmus programs a binding
comes from the branch premise or a named proof. A hole can use the
selected binding only if its proposition matches the entire goal.
Place observations are symbolic identities, not sampled integers. -/
namespace Reference.Validity.LoanFacts
open LoanRead LoanShape TupleValues TupleOperand
open VersionRead (Tree)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
abbrev Proposition := Tree (Option Nat)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
structure Facts where
  typeOf : Nat → Option Proposition
  candidate : Nat

variable (f : Facts)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def HasType (t : Proposition) : Value → Prop
  | .runtime .. => t = .rigid 0
  | .permission .. => t = .rigid 1
  | .proof h => f.typeOf h = some t
  | .logical _ => False

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def check (q : Goal × Value) : Except Unit Unit :=
  match q.2 with
  | .runtime .. => if q.1.type.type = .rigid 0 then .ok () else .error ()
  | .permission .. => if q.1.type.type = .rigid 1 then .ok () else .error ()
  | .proof h => if f.typeOf h = some q.1.type.type then .ok () else .error ()
  | .logical _ => .error ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem checked (q : Goal × Value) (u : Unit) :
    check f q = .ok u ↔ HasType f q.1.type.type q.2 := by
  cases u
  rcases q with ⟨g,v⟩; cases v <;> simp [check,HasType]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def prove (g : Goal) : Except Unit Nat :=
  if f.typeOf f.candidate = some g.type.type then .ok f.candidate else .error ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem proved (g : Goal) (h : Nat) :
    prove f g = .ok h ↔ f.typeOf h = some g.type.type ∧ f.candidate = h := by
  rw [prove,guard_success,Except.ok.injEq]
  constructor <;> rintro ⟨p,rfl⟩ <;> exact ⟨p,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def rules : Rules where
  term := Stage.ofDecision (check f) (fun q _ => HasType f q.1.type.type q.2) (checked f)
  prove := Stage.ofDecision (prove f)
    (fun g h => f.typeOf h = some g.type.type ∧ f.candidate = h) (proved f)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def datum (i : Nat) := Value.runtime i i

-- In the examples there is at most one assembled inner tuple, which
-- is never compared with another. Its identity is supplied separately.
-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def context (innerId : Nat) (store : LoanTime.Store) : Context :=
  ⟨rules f,⟨id,id,id⟩,store,fun _ => innerId,fun _ => innerId⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem rechecks (innerId : Nat) (store : LoanTime.Store) :
    Rechecks (context f innerId store) := by
  intro g h _ p
  exact p.1

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def bound {A : Type} (array index : A) : Tree A :=
  .app (.app (.rigid 2) (.ref index)) (.app (.rigid 3) (.ref array))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem exact_bound (a i b j : Nat) :
    bound (some a) (some i) = bound (some b) (some j) ↔ a = b ∧ i = j := by
  simp [bound,and_comm]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def known (a i h : Nat) : Facts :=
  ⟨fun n => if n = h then some (bound (some a) (some i)) else none,h⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem specific (a i b j h term : Nat) :
    (known a i h).typeOf term = some (bound (some b) (some j)) ↔
      term = h ∧ a = b ∧ i = j := by
  by_cases eq : term = h <;> simp [known,eq,exact_bound]

end Reference.Validity.LoanFacts

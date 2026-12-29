import Reference.Validity.LoanShape
import Reference.Validity.TupleModel

/-! The ordinary loan judgment resolves the place identities and
reads them at the call. Reads here are immutable observations of that
state. Goal construction and checking reuse the by-value rules. The
ordinary tuple value representation supplies identities for the two
projections of a completed inner tuple. -/
namespace Reference.Validity.LoanRead
open LoanShape TupleReads TupleValues TupleOperand

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
structure Context where
  rules : Rules
  world : World
  atCall : Nat → Value
  snapshot : TupleFields.Record Nat → Nat
  structural : TupleFields.Record Nat → Nat

variable (e : Context)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def tuple (vs : List Value) : Value :=
  let view := TupleModel.project vs
  .runtime (e.snapshot view.frozen) (e.structural view.structural)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
def goal (pre : List Value) (x : Field) : Goal := ⟨pre,expected e.world pre x⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def input : Option Nat → Input
  | none => .hole
  | some h => .term (.proof h)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
def Typed (pre : List Value) (x : Field) (v : Value) :=
  Accepts e.rules (goal e pre x) (.term v) v

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def verify (pre : List Value) (x : Field) (v : Value) : Except Unit Unit :=
  (TupleOperand.check e.rules (goal e pre x) (.term v)).map (fun _ => ())

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem verified (pre : List Value) (x : Field) (v : Value) :
    verify e pre x v = .ok () ↔ Typed e pre x v := by
  change ((fun _ => ()) <$> TupleOperand.check e.rules (goal e pre x) (.term v)) =
    .ok () ↔ _
  simp only [map_ok,TupleOperand.checked,Typed]
  constructor
  · rintro ⟨_,h,_⟩; cases h with | term k t => exact .term k t
  · exact fun h => ⟨v,h,trivial⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
def Witness (pre : List Value) (t : Ty) (a : Option Nat) (h : Nat) :=
  Accepts e.rules (goal e pre (field .proof t)) (input a) (.proof h)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def solve (pre : List Value) (t : Ty) (a : Option Nat) : Except Unit Nat := do
  let v ← TupleOperand.check e.rules (goal e pre (field .proof t)) (input a)
  match v with
  | .proof h => .ok h
  | _ => .error ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
theorem solved (pre : List Value) (t : Ty) (a : Option Nat) (h : Nat) :
    solve e pre t a = .ok h ↔ Witness e pre t a h := by
  rw [solve,bind_ok,Witness]
  constructor
  · rintro ⟨v,g,q⟩
    cases v <;> cases q
    exact (TupleOperand.checked ..).mp g
  · exact fun p => ⟨.proof h,(TupleOperand.checked ..).mpr p,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem supplied : Witness e pre t (some u) h ↔
    u = h ∧ Typed e pre (field .proof t) (.proof h) := by
  unfold Witness; rw [input]
  constructor
  · intro w; cases w with | term k f => exact ⟨rfl,.term k f⟩
  · rintro ⟨rfl,g⟩; exact g

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem inferred : Witness e pre t none h ↔
    e.rules.prove.valid (goal e pre (field .proof t)) h := by
  unfold Witness; rw [input]
  constructor
  · intro w; cases w with | hole _ f => exact f
  · exact fun g => .hole rfl g

-- A producer of proof terms must justify each result to the
-- ordinary term judgment before its output can cross into Core.
-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def Rechecks := ∀ g h, g.type.kind = .proof → e.rules.prove.valid g h →
  e.rules.term.valid (g,.proof h) ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem reified (ok : Rechecks e) (w : Witness e pre t a h) :
    Witness e pre t (some h) h := by
  cases a with
  | some u => obtain ⟨rfl,g⟩ := (supplied e).mp w; exact (supplied e).mpr ⟨rfl,g⟩
  | none =>
    have g := (inferred e).mp w
    exact (supplied e).mpr ⟨rfl,.term rfl (ok _ h rfl g)⟩

end Reference.Validity.LoanRead

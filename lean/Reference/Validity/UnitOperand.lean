import Reference.Validity.PermissionPlan

/-! One well-formed permission entry after type specialization. The
operand checker supplies the type and identity of an evaluated expression
or a resolved place. The empty group denotes a written group of zero
parts. Place rights and overlap with other operands are checked on the
whole call. A temporary identity is local to this call frame, disjoint
from all caller places, even the caller's own temporaries. -/
namespace Reference.Validity.UnitOperand
open PermissionPlan PermissionType PermissionParts

-- spec: fn.contract.unit
inductive Borrow where
  | shared | exclusive
  deriving DecidableEq

-- spec: fn.contract.unit fn.contract.modes
def mode : Borrow → Mode
  | .shared => .read
  | .exclusive => .write

-- spec: fn.contract.unit
structure Need where
  type : Ty
  mode : Mode

-- spec: fn.contract.unit
inductive Argument where
  | value (type : Ty) (expression : Nat)
  | place (type : Ty) (kind : Borrow) (id : Nat)
  | group

-- spec: fn.contract.unit
inductive Place where
  | caller (id : Nat)
  | localSlot (position : Nat) (initial : Unit)
  deriving DecidableEq

-- spec: fn.contract.unit
inductive Operand where
  | unit (type : Ty)
  | supplied (type : Ty) (expression : Nat)
  | borrow (type : Ty) (kind : Borrow) (place : Place)

-- spec: fn.contract.unit
def provide (i : Nat) (t : Ty) : Mode → Operand
  | .take => .unit t
  | .read => .borrow t .shared (.localSlot i ())
  | .write => .borrow t .exclusive (.localSlot i ())

-- spec: fn.contract.unit
inductive Provides (i : Nat) : Need → Operand → Prop where
  | value : Provides i ⟨t,.take⟩ (.unit t)
  | shared : Provides i ⟨t,.read⟩ (.borrow t .shared (.localSlot i ()))
  | exclusive : Provides i ⟨t,.write⟩ (.borrow t .exclusive (.localSlot i ()))

-- spec: fn.contract.unit
theorem provided (i : Nat) (q : Need) (o : Operand) :
    provide i q.type q.mode = o ↔ Provides i q o := by
  constructor
  · rintro rfl; cases q with | mk t m => cases m <;> constructor
  · intro h; cases h <;> rfl

-- spec: fn.contract.unit fn.contract.modes
inductive Checks (i : Nat) : Need → Option Argument → Operand → Prop where
  | omitted : Provides i q o → Checks i q none o
  | group : Provides i q o → Checks i q (some .group) o
  | value : Checks i ⟨t,.take⟩ (some (.value t e)) (.supplied t e)
  | place : Checks i ⟨t,mode k⟩ (some (.place t k p)) (.borrow t k (.caller p))

-- spec: fn.contract.unit fn.contract.modes
def prepare (i : Nat) (q : Need) : Option Argument → Except Unit Operand
  | none | some .group => .ok (provide i q.type q.mode)
  | some (.value t e) =>
    if PermissionNotation.code t = PermissionNotation.code q.type ∧ q.mode = .take then
      .ok (.supplied t e)
    else .error ()
  | some (.place t k p) =>
    if PermissionNotation.code t = PermissionNotation.code q.type ∧ q.mode = mode k then
      .ok (.borrow t k (.caller p))
    else .error ()

-- spec: fn.contract.unit fn.contract.modes
theorem prepared (i : Nat) (q : Need) (a : Option Argument) (o : Operand) :
    prepare i q a = .ok o ↔ Checks i q a o := by
  constructor
  · rcases a with _|(_|_|_)
    · exact fun h => .omitted ((provided ..).mp (Except.ok.inj h))
    · cases q
      rw [prepare]; split
      · rename_i h
        have eq := PermissionNotation.faithful _ _ h.1
        cases eq; cases h.2; intro e; cases e; exact .value
      · intro e; cases e
    · cases q
      rw [prepare]; split
      · rename_i h
        have eq := PermissionNotation.faithful _ _ h.1
        cases eq; cases h.2; intro e; cases e; exact .place
      · intro e; cases e
    · exact fun h => .group ((provided ..).mp (Except.ok.inj h))
  · intro h
    cases h with
    | omitted a | group a => rw [prepare,(provided ..).mpr a]
    | value | place => simp [prepare]

-- spec: perm.tuple.parts fn.contract.unit
def check (i : Nat) (q : Need) (a : Option Argument) : Except Unit Operand :=
  if (parts q.type).isEmpty then prepare i q a else .error ()

-- spec: perm.tuple.parts fn.contract.unit
theorem checked (i : Nat) (q : Need) (a : Option Argument) (o : Operand) :
    check i q a = .ok o ↔ Empty q.type ∧ Checks i q a o := by
  rw [check,← empty,← prepared]
  cases parts q.type <;> simp

-- spec: perm.tuple.parts fn.contract.unit
def stage (i : Nat) (q : Need) : Stage (Option Argument) Operand Unit :=
  Stage.ofDecision (check i q) (fun a o => Empty q.type ∧ Checks i q a o) (checked i q)

-- spec: fn.contract.unit
def localIndex : Operand → Option Nat
  | .borrow _ _ (.localSlot i _) => some i
  | _ => none

-- spec: fn.contract.unit
theorem fresh (ok : Checks i q a o) (idx : localIndex o = some j) :
    j = i ∧ (a = none ∨ a = some .group) := by
  cases ok with
  | omitted h | group h => cases h <;> simp_all [localIndex]
  | value | place => cases idx

-- spec: fn.contract.unit
theorem automatic (h : Empty t) (i : Nat) (k : Borrow) :
    check i ⟨t,mode k⟩ none = .ok (.borrow t k (.localSlot i ())) := by
  rw [checked]
  exact ⟨h,.omitted (by cases k <;> constructor)⟩

end Reference.Validity.UnitOperand

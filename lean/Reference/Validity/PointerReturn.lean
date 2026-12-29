import Reference.Validity.AddressWitness

/-! Register-to-pointer results at the boundary of a checked copy and
a checked logical term. A failed lookup, wrong type or missing proof
cannot be repaired by inspecting the numerical contents of a register. -/
namespace Reference.Validity.PointerReturn
open PointerSpace AddressWitness

-- spec: core.rval.ptr
structure Ty where
  pointee : Nat
  optional : Bool
  deriving DecidableEq

-- spec: core.rval.ptr
inductive Operation where
  | ptr | read | cast
  deriving DecidableEq

-- spec: core.rval.ptr
inductive Position where
  | exit | operand | logical
  deriving DecidableEq

-- spec: core.rval.ptr
structure Context where
  op : Operation
  position : Position
  expected : Ty
  snapshot : Option Ty
  general : Bool
  copyable : Bool

-- spec: core.rval.ptr
def Eligible (c : Context) : Prop :=
  c.op = .ptr ∧ c.position = .exit ∧ c.snapshot = some c.expected ∧
    c.general = true ∧ c.copyable = true

-- spec: core.rval.ptr
def allowed (c : Context) :=
  decide (c.op = .ptr) && decide (c.position = .exit) &&
    decide (c.snapshot = some c.expected) && c.general && c.copyable

-- spec: core.rval.ptr
theorem eligible (c : Context) : allowed c = true ↔ Eligible c := by
  simp [allowed,Eligible,and_assoc]

variable {w : Placement} {t : Word} {S : Type}

-- spec: core.rval.ptr
def admit (c : Context) (e : Evidence w t) : Except Unit (Option (Ptr w)) :=
  if allowed c then
    match recover e with
    | .error _ => .error ()
    | .ok q => if c.expected.optional || q.isSome then .ok q else .error ()
  else .error ()

-- spec: core.rval.ptr
def Valid (c : Context) (e : Evidence w t) (q : Option (Ptr w)) :=
  Eligible c ∧ (c.expected.optional = true ∨ q ≠ none) ∧
    ∃ h : t = bits q, e = .named q h

-- spec: core.rval.ptr
theorem admitted (c : Context) (e : Evidence w t) (q : Option (Ptr w)) :
    admit c e = .ok q ↔ Valid c e q := by
  simp only [admit,Valid,← eligible,← recovered]
  cases allowed c with
  | false => simp
  | true =>
    cases recover e with
    | error => simp
    | ok r =>
      simp only [ite_true,true_and,Except.ok.injEq]
      cases c.expected.optional <;> cases r <;> simp [eq_comm]
      all_goals rintro rfl; simp

-- spec: core.rval.ptr
def stage (w : Placement) (t : Word) (c : Context) :
    Stage (Evidence w t) (Option (Ptr w)) Unit :=
  Stage.ofDecision (admit c) (Valid c) (admitted c)

-- spec: core.rval.ptr
def after (c : Context) (s : S) (e : Evidence w t) :=
  (fun q => (q,s)) <$> admit c e

-- spec: core.rval.ptr
theorem result (c : Context) (s : S) (e : Evidence w t) (out : Option (Ptr w) × S) :
    after c s e = .ok out ↔ Valid c e out.1 ∧ out.2 = s := by
  rcases out with ⟨q,r⟩
  simp only [after,← admitted]
  cases admit c e <;> simp [Functor.map,Except.map,eq_comm]

-- spec: core.rval.ptr
def execution (w : Placement) (t : Word) (c : Context) (s : S) :
    Stage (Evidence w t) (Option (Ptr w) × S) Unit :=
  Stage.ofDecision (after c s) (fun e out => Valid c e out.1 ∧ out.2 = s) (result c s)

-- spec: core.rval.ptr mem.cell.identity
theorem unchanged (c : Context) (s : S) (e : Evidence w t) (out : Option (Ptr w) × S)
    (h : after c s e = .ok out) (rights : S → List Loc) :
    rights out.2 = rights s ∧ bits out.1 = t := by
  obtain ⟨⟨_,_,eq,_⟩,same⟩ := (result ..).mp h
  exact ⟨congrArg rights same,eq.symm⟩

-- spec: core.rval.ptr mem.model
theorem only_named (c : Context) (e : Evidence w t) (q : Option (Ptr w))
    (h : admit c e = .ok q) :
    c.op = .ptr ∧ c.position = .exit ∧ ∃ proof, e = .named q proof := by
  obtain ⟨⟨op,pos,_⟩,_,eq⟩ := (admitted ..).mp h
  exact ⟨op,pos,eq⟩

end Reference.Validity.PointerReturn

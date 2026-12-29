import Reference.Validity.PointerSpace

/-! Address operations after resolving methods. The only runtime
context admitted here is a permitted input of an asm block outside
a closure. A logical location is never a runtime expression. -/
namespace Reference.Validity.AddressUse
open PointerSpace

-- spec: mem.addr
inductive Phase where
  | logic | input | closureInput | runtime
  deriving DecidableEq

-- spec: mem.addr
inductive Query (w : Placement) where
  | pointer (p : Ptr w)
  | nullable (p : Option (Ptr w))
  | location (l : Loc)
  | pointerBlock (p : Ptr w)
  | locationBlock (l : Loc)

-- spec: mem.addr
abbrev Output := Sum Word BlockAddr

variable {w : Placement}

-- spec: mem.addr
def resolve (phase : Phase) : Query w → Except Unit Output
  | .pointer p =>
    if phase = .logic ∨ phase = .input then .ok (.inl (addr w p.val)) else .error ()
  | .nullable q =>
    if phase = .logic ∨ phase = .input then .ok (.inl (bits q)) else .error ()
  | .location l => if phase = .logic then .ok (.inl (addr w l)) else .error ()
  | .pointerBlock p => if phase = .logic then .ok (.inr p.val.block) else .error ()
  | .locationBlock l => if phase = .logic then .ok (.inr l.block) else .error ()

-- spec: mem.addr
def Valid (phase : Phase) (q : Query w) (out : Output) : Prop :=
  match q with
  | .pointer p => (phase = .logic ∨ phase = .input) ∧ out = .inl (place w p.val.block)
  | .nullable none => (phase = .logic ∨ phase = .input) ∧ out = .inl 0
  | .nullable (some p) => (phase = .logic ∨ phase = .input) ∧ out = .inl (place w p.val.block)
  | .location l => phase = .logic ∧ out = .inl (place w l.block)
  | .pointerBlock p => phase = .logic ∧ out = .inr p.val.block
  | .locationBlock l => phase = .logic ∧ out = .inr l.block

-- spec: mem.addr
theorem resolved (phase : Phase) (q : Query w) (out : Output) :
    resolve phase q = .ok out ↔ Valid phase q out := by
  cases q with
  | nullable p => cases p <;> cases phase <;> simp [resolve,Valid,bits,addr,eq_comm]
  | _ => cases phase <;> simp [resolve,Valid,addr,eq_comm]

-- spec: mem.addr
def stage (w : Placement) (phase : Phase) : Stage (Query w) Output Unit :=
  Stage.ofDecision (resolve phase) (Valid phase) (resolved phase)

-- spec: mem.addr
theorem in_logic (q : Query w) : ∃ out, resolve .logic q = .ok out := by
  cases q <;> exact ⟨_,rfl⟩

-- spec: mem.addr
theorem inputs (q : Query w) (out : Output) :
    resolve .input q = .ok out ↔ resolve .logic q = .ok out ∧
      ((∃ p, q = .pointer p) ∨ ∃ p, q = .nullable p) := by
  cases q <;> simp [resolve]

-- spec: mem.addr mem.model
theorem no_cast (q : Query w) :
    resolve .runtime q = .error () ∧ resolve .closureInput q = .error () := by
  cases q <;> exact ⟨rfl,rfl⟩

/- Only the unconditional facts contributed by these rules. A separate
   equality or arithmetic proof may carry them to other expressions. -/
-- spec: mem.addr
def positive (held : List Loc) : Query w → Bool
  | .pointer _ | .nullable (some _) => true
  | .location l => decide (l ∈ held)
  | _ => false

-- spec: mem.addr
theorem grant (held : List Loc) (l : Loc) :
    positive (w := w) held (.location l) = true ↔ l ∈ held :=
  decide_eq_true_iff

-- spec: mem.addr
theorem sound (held : List Loc) (valid : ∀ l ∈ held, 0 < (addr w l).val)
    (q : Query w) (known : positive held q = true) :
    ∃ a : Word, resolve .logic q = .ok (.inl a) ∧ 0 < a.val := by
  cases q with
  | pointer p => exact ⟨_,rfl,p.property⟩
  | nullable p =>
    cases p with
    | none => contradiction
    | some p => exact ⟨_,rfl,p.property⟩
  | location l => exact ⟨_,rfl,valid l ((grant ..).mp known)⟩
  | pointerBlock | locationBlock => contradiction

-- spec: mem.addr
theorem unbacked :
    ∃ w l, addr w l = 0 ∧ positive (w := w) [] (.location l) = false :=
  ⟨fun _ => 0,⟨⟨0,0⟩,⟨0,[]⟩,0⟩,rfl,rfl⟩

end Reference.Validity.AddressUse

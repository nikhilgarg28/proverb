import Reference.Validity.AuxPins
import Reference.Validity.PeriodCalls

/-! Type numbers denote exact normalized permission types under the proofs at the call. An operand is the result of ordinary place checking. Moving removes the value and copying preserves it. The identity of a token is kept only to state independence from the entry value. -/
namespace Reference.Validity.EntryValue
-- spec: core.check.enter.key core.check.enter.pinned
structure Token where
  type : Nat
  identity : Nat
  deriving DecidableEq

-- spec: core.check.enter.key core.check.enter.pinned
inductive Mode where
  | move | copy | borrow
  deriving DecidableEq

-- spec: core.check.enter.key core.check.enter.pinned
structure Operand where
  value : Option Token
  mode : Mode
  deriving DecidableEq

-- spec: core.check.enter.key core.check.enter.pinned
inductive Pass (required : Nat) (copyable : Bool) : Operand → Option Token → Prop where
  | moved : Pass required copyable ⟨some ⟨required,nonce⟩,.move⟩ none
  | copied : copyable = true →
      Pass required copyable ⟨some ⟨required,nonce⟩,.copy⟩ (some ⟨required,nonce⟩)

variable (required : Nat) (copyable : Bool)

-- spec: core.check.enter.key core.check.enter.pinned
def take : Operand → Except Unit (Option Token)
  | ⟨some t,.move⟩ => if t.type = required then .ok none else .error ()
  | ⟨some t,.copy⟩ => if t.type = required ∧ copyable then .ok (some t) else .error ()
  | _ => .error ()

-- spec: core.check.enter.key core.check.enter.pinned
theorem taken (o : Operand) (out : Option Token) :
    take required copyable o = .ok out ↔ Pass required copyable o out := by
  constructor
  · rcases o with ⟨_|⟨n,nonce⟩, _|_|_⟩ <;> simp only [take,guard_success,Except.ok.injEq]
    all_goals try solve | intro e; cases e
    · rintro ⟨rfl,rfl⟩; exact .moved
    · rintro ⟨⟨rfl,h⟩,rfl⟩; exact .copied h
  · intro h
    cases h with
    | moved => simp [take]
    | copied ok => simp [take,ok]

-- spec: core.check.enter.key core.check.enter.pinned
def stage := Stage.ofDecision (take required copyable) (Pass required copyable) (taken required copyable)

variable {required copyable}

-- spec: core.check.enter.key core.check.enter.pinned
theorem substitute (h : Pass required copyable o out) (another : Nat) :
    Pass required copyable
      ⟨some ⟨required,another⟩,o.mode⟩ (out.map fun _ => ⟨required,another⟩) := by
  cases h with
  | moved => exact .moved
  | copied ok => exact .copied ok

-- spec: core.check.enter.key core.check.enter.pinned
theorem ordinary (h : Pass required copyable o out) :
    ∃ nonce, o.value = some ⟨required,nonce⟩ ∧
      (o.mode = .move ∧ out = none ∨ o.mode = .copy ∧ copyable ∧ out = o.value) := by
  cases h with
  | moved => exact ⟨_,rfl,.inl ⟨rfl,rfl⟩⟩
  | copied ok => exact ⟨_,rfl,.inr ⟨rfl,ok,rfl⟩⟩

-- spec: core.check.enter.pinned
theorem contract {V : Type} (snap : Nat → V)
    (together : Nat → Nat → Prop)
    (fungible : ∀ i j, together i j → snap i = snap j) (observes : V → Prop)
    (h : Pass required copyable o out) :
    ∃ paid, o.value = some ⟨required,paid⟩ ∧
      ∀ other, together other paid → (observes (snap other) ↔ observes (snap paid)) := by
  obtain ⟨nonce,eq,_⟩ := ordinary h
  exact ⟨nonce,eq,fun other live => by rw [fungible other nonce live]⟩

end Reference.Validity.EntryValue

import Reference.Validity.StakePreserve

/-! Embed the six operations in complete traces. An ordinary affine drop
can surrender a live share. It provides no new trusted operation or
proof. A checked action may occur in ordinary or erased code. Its result
can subsequently name a logical value, but the action is never a term. -/
namespace Reference.Validity.StakeEvent
open Proverb StakePlan StakeCheck StakeStore StakePreserve
variable {R : Type} [Charter R]

-- spec: perm.invariant perm.rules
inductive Context where
  | ordinary | erased | term
  deriving DecidableEq

-- spec: perm.invariant perm.rules
inductive Event (R : Type) [Charter R] where
  | invoke (mode : Context) (ev : Evidence R) (op : Call R)
  | discard (p : Ref)

-- spec: perm.invariant perm.rules
structure Record (R : Type) where
  store : State R
  returned : Option (StakePlan.Result R)

variable (s : State R)

-- spec: perm.invariant perm.rules
inductive Step : Event R → Record R → Prop where
  | execute : ctx ≠ .term → Legal s ev op out →
      Step (.invoke ctx ev op) ⟨out.store,some out.value⟩
  | surrender : (s.pool k)[i]? = some x →
      Step (.discard ⟨k,i⟩) ⟨delete s k i,none⟩

-- spec: perm.invariant perm.rules
def applyEvent : Event R → Except Unit (Record R)
  | .invoke ctx ev op =>
    if ctx = .term then .error () else do
      let out ← run s ev op
      .ok ⟨out.store,some out.value⟩
  | .discard p => do
    let _ ← read s p
    .ok ⟨delete s p.key p.slot,none⟩

-- spec: perm.invariant perm.rules
theorem applied (cmd : Event R) (out : Record R) :
    applyEvent s cmd = .ok out ↔ Step s cmd out := by
  constructor
  · rcases cmd with ⟨ctx,ev,op⟩|⟨k,i⟩ <;>
      simp only [applyEvent,exclude_success,bind_ok,ran,found,Except.ok.injEq]
    · rintro ⟨mode,o,h,rfl⟩; exact .execute mode h
    · rintro ⟨v,a,rfl⟩; exact .surrender a
  · intro st
    cases st with
    | execute mode h =>
      rw [applyEvent,exclude_success]
      exact ⟨mode,(bind_ok ..).mpr ⟨_,(ran ..).mpr h,rfl⟩⟩
    | surrender h =>
      rw [applyEvent,bind_ok]
      exact ⟨_,(found ..).mpr h,rfl⟩

-- spec: perm.invariant perm.rules
def stage := Stage.ofDecision (applyEvent s) (Step s) (applied s)

-- spec: perm.rules
theorem no_term (ev : Evidence R) (op : Call R) :
    (stage s).check (.invoke .term ev op) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩
  cases h with
  | execute bad _ => exact bad rfl

variable {s} {cmd : Event R} {r : Record R}

-- spec: perm.invariant perm.rules
theorem preserves (h : Safe s) (event : Step s cmd r) : Safe r.store ∧
    ∀ value, r.returned = some value → Returned r.store value := by
  cases event with
  | execute _ legal =>
    refine ⟨safe h legal,?_⟩
    obtain ⟨_,rule,_⟩ := legal
    intro v eq; cases eq; exact receives h rule
  | surrender a => exact ⟨StakeStore.drop h a,by intro v eq; cases eq⟩

-- spec: perm.asset perm.invariant perm.rules
def newKey (r : Record R) : Option Nat :=
  match r.returned with
  | some (.created k _) => some k
  | _ => none

-- spec: perm.asset perm.invariant perm.rules
theorem clock (h : Step s cmd r) :
    (newKey r = none ∧ r.store.next = s.next) ∨
    (newKey r = some s.next ∧ r.store.next = s.next + 1) := by
  cases h with
  | surrender _ => exact .inl ⟨rfl,rfl⟩
  | execute _ legal =>
    obtain ⟨_,rule,_⟩ := legal
    cases rule <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

end Reference.Validity.StakeEvent

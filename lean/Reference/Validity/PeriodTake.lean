import Reference.Validity.PeriodSchedule

/-! Permission timing for a resolved key. A token denotes an available permission of exactly the required type. Matching supplies the selected local from this block when the slot is empty. The separate drop judgment can borrow, consume or replenish the slot. It receives the list of locals taken early. -/
namespace Reference.Validity.PeriodTake
open AliasKeys

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
structure Entry where
  slot : Option Nat
  candidate : Option Nat

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
inductive Source where
  | localBefore (token : Nat)
  | slotAfter (token : Nat)
  deriving DecidableEq

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
def early : Entry → Option Nat
  | ⟨none,candidate⟩ => candidate
  | ⟨some _,_⟩ => none

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
inductive Due : Entry → Option Nat → Source → Prop where
  | named : Due ⟨none,some token⟩ post (.localBefore token)
  | available : Due ⟨some old,other⟩ (some token) (.slotAfter token)
  | restored : Due ⟨none,none⟩ (some token) (.slotAfter token)

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
def take (e : Entry) (post : Option Nat) : Except Unit Source :=
  match early e,post with
  | some token,_ => .ok (.localBefore token)
  | none,some token => .ok (.slotAfter token)
  | none,none => .error ()

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem taken (e : Entry) (post : Option Nat) (out : Source) :
    take e post = .ok out ↔ Due e post out := by
  constructor
  · rcases e with ⟨_|_,_|_⟩ <;> cases post <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
def stage (e : Entry) := Stage.ofDecision (take e) (Due e) (taken e)

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem missing (e : Entry) (post : Option Nat) :
    (stage e).check post = .error () ↔ early e = none ∧ post = none := by
  rcases e with ⟨_|_,_|_⟩ <;> cases post <;>
    simp [stage,Stage.ofDecision,take,early,Except.mapError]

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem borrowed (x : Nat) (other : Option Nat) (y : Nat) :
    early ⟨some x,other⟩ = none ∧
      (stage ⟨some x,other⟩).check (some y) = .ok (.slotAfter y) := ⟨rfl,rfl⟩

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem fallback (n : Nat) (post : Option Nat) :
    (stage ⟨none,some n⟩).check post = .ok (.localBefore n) := rfl

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem refill (n : Nat) :
    (stage ⟨none,none⟩).check (some n) = .ok (.slotAfter n) := rfl

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
abbrev Before := Owner → Entry
-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
abbrev After := Owner → Option Nat

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
def reserve (b : Before) (ks : List Owner) :=
  ks.filterMap fun k => (early (b k)).map (fun token => (k,token))

-- spec: values.drop.order ops.using.deed ops.using.period.one elab.hold
theorem reserved (b : Before) (ks : List Owner) (k : Owner) (n : Nat) :
    (k,n) ∈ reserve b ks ↔ k ∈ ks ∧ (b k).slot = none ∧ (b k).candidate = some n := by
  simp only [reserve,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq]
  have iff : early (b k) = some n ↔ (b k).slot = none ∧ (b k).candidate = some n := by
    rcases b k with ⟨_|_,_⟩ <;> simp [early]
  constructor
  · rintro ⟨_,m,_,e,rfl,rfl⟩
    exact ⟨m,iff.mp e⟩
  · exact fun h => ⟨k,h.1,n,iff.mpr h.2,rfl,rfl⟩

end Reference.Validity.PeriodTake

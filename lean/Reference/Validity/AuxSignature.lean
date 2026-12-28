import Reference.Validity.PeriodContract
import Reference.Validity.MergedKind

/-! Associated type identities have already been resolved in the implementation. A missing declaration differs from declaring the unit type. The old entries retain their roles, with the check of their own types supplied by the original trait contract. -/
namespace Reference.Validity.AuxSignature
open AliasKeys PeriodContract PermissionType MergedKind

-- spec: ops.using.needs
structure Types where
  needs : Nat
  needsMut : Nat
  holds : Nat
  body : Option Nat

-- spec: ops.using.needs
structure Decl where
  needs : Option Nat
  needsMut : Option Nat
  holds : Option Nat
  body : Option Nat

-- spec: ops.using.needs
def stated (t : Types) : Decl := ⟨some t.needs,some t.needsMut,some t.holds,t.body⟩

-- spec: ops.using.needs
def associated (t : Types) : Role → Option Nat
  | .needs => some t.needs
  | .needsMut => some t.needsMut
  | .holds => some t.holds
  | .body => t.body
  | _ => none

-- spec: ops.using.needs
abbrev Args := List (Role × Access × Option Nat)

-- spec: ops.using.needs
structure Signature where
  inputs : Args
  results : Args
  exit : Args
  deriving DecidableEq

-- spec: ops.using.needs
def instantiate (t : Types) (xs : Slots) : Args :=
  xs.map fun (r,a) => (r,a,associated t r)

-- spec: ops.using.needs
def expected (c : Component) (t : Types) : Signature :=
  let m := members c
  ⟨instantiate t m.enterInputs,instantiate t m.enterResults,instantiate t m.exitInputs⟩

-- spec: ops.using.needs
structure Env where
  types : Definitions
  facts : Facts

-- spec: ops.using.needs
def ByValue (e : Env) : Bool → Option Nat → Prop
  | false, none => True
  | true, some n => Permitted e.facts (e.types n) ∧ Sized e.facts (e.types n)
  | _,_ => False

-- spec: ops.using.needs
def checkValue (e : Env) : Bool → Option Nat → Bool
  | false, none => true
  | true, some n => eligible e.facts (e.types n) && sized e.facts (e.types n)
  | _,_ => false

-- spec: ops.using.needs
theorem by_value (e : Env) (b : Bool) (k : Option Nat) :
    checkValue e b k = true ↔ ByValue e b k := by
  cases b <;> cases k <;> simp [checkValue,ByValue,eligible_iff,sized_iff]

-- spec: ops.using.needs
def Valid (e : Env) (c : Component) (i : Decl × Signature) (t : Types) :=
  i.1 = stated t ∧
  Permitted e.facts (e.types t.needs) ∧ Permitted e.facts (e.types t.needsMut) ∧
  Permitted e.facts (e.types t.holds) ∧ ByValue e (members c).givenKey t.body ∧
  i.2 = expected c t

-- spec: ops.using.needs
def inspect (e : Env) (c : Component) : Decl × Signature → Except Unit Types
  | (⟨some a,some b,some h,d⟩,s) =>
    let t : Types := ⟨a,b,h,d⟩
    if eligible e.facts (e.types a) && eligible e.facts (e.types b) &&
      eligible e.facts (e.types h) && checkValue e (members c).givenKey d &&
      decide (s = expected c t) then .ok t else .error ()
  | _ => .error ()

-- spec: ops.using.needs
theorem inspected (e : Env) (c : Component) (i : Decl × Signature) (t : Types) :
    inspect e c i = .ok t ↔ Valid e c i t := by
  constructor
  · rcases i with ⟨⟨_|a,_|b,_|h,d⟩,s⟩ <;> simp only [inspect] <;> try (intro h; cases h)
    split
    next ok =>
      simp only [Bool.and_eq_true,eligible_iff,by_value,decide_eq_true_eq] at ok
      intro eq; cases eq
      exact ⟨rfl,ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩
    · intro he; cases he
  · rcases i with ⟨dec,s⟩
    rintro ⟨rfl,a,b,h,d,rfl⟩
    cases t
    simp_all only [inspect,stated,Bool.and_eq_true,eligible_iff,by_value,
      decide_eq_true_eq,and_self,↓reduceIte]

-- spec: ops.using.needs
def stage (e : Env) (c : Component) := Stage.ofDecision (inspect e c) (Valid e c) (inspected e c)

-- spec: ops.using.needs
theorem required (h : Valid e c i t) :
    i.1.needs = some t.needs ∧ i.1.needsMut = some t.needsMut ∧
    i.1.holds = some t.holds ∧ i.1.body.isSome = (members c).givenKey := by
  rw [h.1]
  have v := h.2.2.2.2.1
  simp only [stated,true_and]
  cases hm : (members c).givenKey <;> cases hb : t.body <;> simp [hm,hb,ByValue] at v ⊢

-- spec: ops.using.needs
theorem restatement (h : Valid e c i t) :
    let extra : Args := [(.needs,.borrow .shared,some t.needs),
      (.needsMut,.borrow .exclusive,some t.needsMut),(.holds,.borrow .exclusive,some t.holds)]
    (i.2.inputs.drop (if (members c).givenKey then 1 else 0)) = extra ∧
    (i.2.exit.drop (if (members c).givenKey then 2 else 1)) = extra ∧
    ((members c).givenKey = true →
      i.2.results.head? = some (.body,.byValue,t.body) ∧
      i.2.exit.head? = some (.body,.byValue,t.body)) := by
  rw [h.2.2.2.2.2]
  cases c <;> exact ⟨rfl,rfl,fun h => by cases h <;> exact ⟨rfl,rfl⟩⟩

end Reference.Validity.AuxSignature

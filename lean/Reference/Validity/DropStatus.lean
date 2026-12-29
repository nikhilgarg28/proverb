import Reference.Validity.DropDeclaration

/-! The class of an instantiation with a written or derived Drop.
The contract is the substituted contract. Needs are flattened parts,
including parts of mutable sides. Gives is tested for exact unit,
not for an empty set of parts. Non-applicability is separate from
a missing permission for one particular call. -/
namespace Reference.Validity.DropStatus
open ScopeEnd FieldCleanup

-- spec: values.drop.discard values.drop.discharges
structure Contract where
  sharedParts : List Nat
  mutableParts : List Nat
  givesUnit : Bool

-- spec: values.drop.discard values.drop.discharges
inductive Origin where
  | written | derived
  deriving DecidableEq

-- spec: values.drop.discard values.drop.discharges
inductive Class where
  | discard | conditional | linear
  deriving DecidableEq

-- spec: values.drop.discard values.drop.discharges
def Unconditional (c : Contract) :=
  c.sharedParts = [] ∧ c.mutableParts = [] ∧ c.givesUnit = true

-- spec: values.drop.discard values.drop.discharges
def classify : Option Contract → Class
  | none => .linear
  | some c =>
    if c.sharedParts.isEmpty && c.mutableParts.isEmpty && c.givesUnit
    then .discard else .conditional

-- spec: values.drop.discard values.drop.discharges
inductive Classifies : Option Contract → Class → Prop where
  | unavailable : Classifies none .linear
  | empty : Unconditional c → Classifies (some c) .discard
  | obligation : ¬ Unconditional c → Classifies (some c) .conditional

-- spec: values.drop.discard values.drop.discharges
theorem classified (m : Option Contract) (out : Class) :
    classify m = out ↔ Classifies m out := by
  cases m with
  | none => exact ⟨fun h => (h : Class.linear = out) ▸ Classifies.unavailable,
      by intro h; cases h; rfl⟩
  | some c =>
    have guard : (c.sharedParts.isEmpty && c.mutableParts.isEmpty && c.givesUnit) =
        true ↔ Unconditional c := by
      simp only [Unconditional,Bool.and_eq_true,List.isEmpty_iff,and_assoc]
    rw [classify]
    constructor
    · split
      · rename_i h
        rintro rfl; exact .empty (guard.mp h)
      · rename_i h
        rintro rfl; exact .obligation (fun free => h (guard.mpr free))
    · intro h
      cases h with
      | empty free => rw [ite_eq_left (guard.mpr free)]
      | obligation needs => rw [ite_eq_right (fun yes => needs (guard.mp yes))]

-- spec: values.drop.discard values.drop.discharges
def stage : Stage (Option Contract) Class Unit :=
  Stage.ofDecision (fun c => Except.ok (ε := Unit) (classify c)) Classifies
    (fun i o => by rw [Except.ok.injEq,classified])

-- spec: values.drop.discard values.drop.discharges
theorem iff_free (c : Contract) : classify (some c) = .discard ↔ Unconditional c := by
  rw [classified]
  exact ⟨by intro h; cases h; assumption,.empty⟩

-- spec: values.drop.discard values.drop.discharges
theorem still_drop (c : Contract) : classify (some c) ≠ .linear := by
  intro h
  cases (classified ..).mp h

-- spec: values.drop.discard values.drop.discharges values.open.owned
def duty : Origin → Option Contract → Duty
  | _,none => .linear
  | .written,some _ => .own
  | .derived,some _ => .supplied

-- spec: values.drop.discard values.drop.discharges values.open.owned
theorem call (o : Origin) (c : Contract) (v : V) :
    classify (some c) ≠ .linear ∧
    plan (.whole (duty o (some c)) v) =
      some [if o = .written then .own v else .supplied v] := by
  exact ⟨still_drop _,by cases o <;> simp [plan,duty]⟩

-- spec: values.drop.discard values.drop.discharges core.ctx.drop
theorem no_implicit (o : Origin) (v : V) :
    classify none = .linear ∧ plan (.whole (duty o none) v) = none := by
  exact ⟨rfl,by cases o <;> simp [plan,duty]⟩

-- spec: values.drop.discard values.open.owned
def parent : Origin → Option Contract → Nat → LinearHome.Parent
  | .written,none,k => some (.linear,k)
  | _,_,_ => none

-- spec: values.drop.discard values.open.owned
theorem emptied (b : List V → V) (k : Nat) (fs : List (Tree V)) (gone : ∀ f ∈ fs, f = .moved) :
    let t := fun o => Tree.opened (duty o none) (parent o none k) b fs
    ¬ Clean (t .written) ∧ Clean (t .derived) := by
  refine ⟨nested_ticket .here, .openFields (by decide) (fun _ h => by cases h) ?_⟩
  intro f m
  rw [gone _ m]
  exact .moved

end Reference.Validity.DropStatus

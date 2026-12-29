import Reference.Validity.ModelOrder

/-! RFC 0179. Check the submitted proof independently of the other
laws, then expose the member from the ordinary TotalOrder entry. -/
namespace Reference.Validity.OrderMember
open Reference.Validity.Equivalence ModelOrder

variable {M : Type} {rel le : M → M → Prop} (base : Base rel le)

-- spec: gen.std.logical gen.trait.laws
inductive Fault where
  | missing | invalid

-- spec: gen.std.logical gen.trait.laws
def install : Body (Cases le) → Except Fault (PLift (Total rel le))
  | .proved h => .ok ⟨⟨base,h⟩⟩
  | .missing => .error .missing
  | .invalid => .error .invalid

-- spec: gen.std.logical gen.trait.laws
theorem installs (body : Body (Cases le)) (out : PLift (Total rel le)) :
    install base body = .ok out ↔ Supplies body := by
  cases body <;> cases out <;> simp [install]
  all_goals first | exact fun h => nomatch h | exact .proved _

-- spec: gen.std.logical gen.trait.laws
theorem errors (body : Body (Cases le)) (err : Fault) :
    install base body = .error err ↔
      (body = .missing ∧ err = .missing) ∨ (body = .invalid ∧ err = .invalid) := by
  cases body <;> cases err <;> simp [install]

-- spec: gen.std.logical gen.trait.laws
def stage : Stage (Body (Cases le)) (PLift (Total rel le)) Fault where
  check := install base
  valid body _ := Supplies body
  rejects body err := (body = .missing ∧ err = .missing) ∨ (body = .invalid ∧ err = .invalid)
  accepts := installs base
  errors := errors base

-- spec: gen.std.logical gen.trait.laws
theorem omitted (law : Total rel le) : install law.toBase .missing = .error .missing := rfl

-- spec: gen.std.logical gen.trait.laws
theorem call (entry : Total rel le) (x y : M) : le x y ∨ ¬ le x y :=
  entry.le_decidable x y

-- spec: gen.std.logical
theorem classified (entry : Total rel le) (x y : M) :
    ∃ d, Describes le x y d ∧ ∀ e, Describes le x y e → d = e := by
  obtain ⟨d,h⟩ := (directions entry.toBase).mp entry.le_decidable x y
  exact ⟨d,h,fun _ k => unique h k⟩

/-- The logical call produces only a proof. Forgetting the proof field
leaves exactly the state supplied by the surrounding program. -/
-- spec: gen.std.logical
def invoke {State : Type} (entry : Total rel le) (x y : M) (state : State) :
    {s : State // s = state ∧ (le x y ∨ ¬ le x y)} :=
  ⟨state,rfl,call entry x y⟩

-- spec: gen.std.logical
theorem erased {State : Type} (entry : Total rel le) (x y : M) (state : State) :
    (invoke entry x y state).val = state := rfl

/-- Key in the paired fixtures has one logical Nat field. -/
-- spec: gen.std.logical gen.trait.laws
structure Key where
  n : Nat

-- spec: gen.std.logical gen.trait.laws
theorem keyBase : Base (fun a b : Key => a.n = b.n) (fun a b => a.n ≤ b.n) where
  symm _ _ h := h.symm
  trans _ _ _ h k := h.trans k
  refl _ := rfl
  reflexive _ := Nat.le_refl _
  transitive _ _ _ := Nat.le_trans
  total _ _ := Nat.le_total _ _
  tie _ _ := ⟨fun h => Nat.le_antisymm h.1 h.2,fun h => ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩⟩

-- spec: gen.std.logical gen.trait.laws
theorem key_cases : Cases (fun a b : Key => a.n ≤ b.n) :=
  fun a b => Decidable.em (a.n ≤ b.n)

-- spec: gen.std.logical gen.trait.laws
theorem forwarded : install keyBase (.proved key_cases) = .ok ⟨⟨keyBase,key_cases⟩⟩ := rfl

-- spec: gen.std.logical gen.trait.laws
theorem absent : install keyBase .missing = .error .missing := rfl

end Reference.Validity.OrderMember

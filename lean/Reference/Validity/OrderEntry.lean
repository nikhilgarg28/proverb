import Reference.Validity.SequenceOrder
import Reference.Validity.TupleComparison
import Reference.Validity.VariantOrder

/-! Library lookup uses the requested grade at every component.
The selected output is the actual method with its laws. Distinct
method implementations are data even if they induce the same relation. -/
namespace Reference.Validity.OrderEntry
open Reference.Validity.Structural StructuralLibrary OrderRelation

variable {U V : Type}

-- spec: gen.std.ordering
def lookup (make : U → V) : Option U → Except Unit V
  | none => .error ()
  | some x => .ok (make x)

-- spec: gen.std.ordering
theorem lookup_iff (make : U → V) (entry : Option U) (out : V) :
    lookup make entry = .ok out ↔ ∃ x, entry = some x ∧ out = make x := by
  cases entry <;> simp [lookup,eq_comm]

-- spec: gen.std.ordering
def single (make : U → V) : Stage (Option U) V Unit :=
  Stage.ofDecision (lookup make) (fun entry out => ∃ x, entry = some x ∧ out = make x)
    (lookup_iff make)

variable (g : Grade) {R S M X Y Z : Type} (v : View R S M) (w : View X Y Z)

-- spec: gen.std.ordering
def optionStage : Stage (Option (Method v g)) (Method (Equality.optional v) g) Unit :=
  single VariantOrder.optionMethod

-- spec: gen.std.ordering
def sequenceStage (bound : Nat → Prop) :
    Stage (Option (Method v g)) (Method (sequence v bound) g) Unit :=
  single (fun m => SequenceOrder.method m bound)

-- spec: gen.std.ordering
theorem unary (entry : Option (Method v g)) (bound : Nat → Prop) :
    ((optionStage g v).check entry = .error () ↔ entry = none) ∧
    ((sequenceStage g v bound).check entry = .error () ↔ entry = none) := by
  cases entry <;> simp [optionStage,sequenceStage,single,Stage.ofDecision,lookup,Except.mapError]

-- spec: gen.std.ordering
def binary : Option (Method v g) × Option (Method w g) →
    Except Unit (Method (Equality.outcome v w) g)
  | (some a,some b) => .ok (VariantOrder.resultMethod a b)
  | _ => .error ()

-- spec: gen.std.ordering
theorem binary_iff (entries : Option (Method v g) × Option (Method w g))
    (out : Method (Equality.outcome v w) g) :
    binary g v w entries = .ok out ↔ ∃ a b, entries = (some a,some b) ∧
      out = VariantOrder.resultMethod a b := by
  rcases entries with ⟨a,b⟩
  cases a <;> cases b <;> simp [binary,eq_comm,and_assoc]

-- spec: gen.std.ordering
theorem binary_denied (a : Option (Method v g)) (b : Option (Method w g)) :
    binary g v w (a,b) = .error () ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [binary]

-- spec: gen.std.ordering
def resultStage : Stage (Option (Method v g) × Option (Method w g))
    (Method (Equality.outcome v w) g) Unit :=
  Stage.ofDecision (binary g v w)
    (fun es out => ∃ a b, es = (some a,some b) ∧ out = VariantOrder.resultMethod a b)
    (binary_iff g v w)

/-- For a user enum the sole input is an independently resolved method.
There is no construction from the variants or their declaration order. -/
-- spec: gen.std.ordering
def userStage : Stage (Option (Method v g)) (Method v g) Unit :=
  single id

-- spec: gen.std.ordering
theorem explicit_only (entry : Option (Method v g)) (out : Method v g) :
    (userStage g v).check entry = .ok out ↔ entry = some out := by
  rw [Stage.accepts]
  change (∃ m, entry = some m ∧ out = id m) ↔ _
  simp

-- spec: gen.std.ordering
theorem no_default : (userStage g v).check none = .error () := rfl

variable {n : Nat} {A B C : Fin n → Type} (parts : ∀ i, View (A i) (B i) (C i))

-- spec: gen.std.ordering gen.std.tuple-impl
abbrev Inputs := (i : Fin n) → Option (Method (parts i) g)

-- spec: gen.std.ordering gen.std.tuple-impl
def select (entries : Inputs g parts) : Except Unit (Method (product parts) g) :=
  if h : n ≤ 12 ∧ ∀ i, (entries i).isSome = true then
    .ok (TupleComparison.method (fun i => (entries i).get (h.2 i)))
  else .error ()

-- spec: gen.std.ordering gen.std.tuple-impl
theorem selected (entries : Inputs g parts) (out : Method (product parts) g) :
    select g parts entries = .ok out ↔ n ≤ 12 ∧
      ∃ methods : ∀ i, Method (parts i) g, (∀ i, entries i = some (methods i)) ∧
        out = TupleComparison.method methods := by
  constructor
  · unfold select
    split
    · rename_i h
      intro eq
      exact ⟨h.1,_,fun i => (Option.some_get (h.2 i)).symm,(Except.ok.inj eq).symm⟩
    · simp
  · rintro ⟨hn,ms,all,rfl⟩
    have visible : ∀ i, (entries i).isSome = true := fun i => by rw [all]; rfl
    rw [select,dite_eq_left]
    · congr 2
      funext i
      exact Option.some.inj ((Option.some_get (visible i)).trans (all i))
    · exact ⟨hn,visible⟩

-- spec: gen.std.ordering gen.std.tuple-impl
theorem denied (entries : Inputs g parts) :
    select g parts entries = .error () ↔ 12 < n ∨ ∃ i, entries i = none := by
  unfold select
  split
  · rename_i ok
    have yes : ∀ i, entries i ≠ none := fun i => Option.isSome_iff_ne_none.mp (ok.2 i)
    simp [yes,Nat.not_lt_of_le ok.1]
  · rename_i no
    apply iff_of_true rfl
    by_cases within : n ≤ 12
    · exact .inr (by simpa [within,Option.isSome_iff_ne_none] using no)
    · exact .inl (Nat.lt_of_not_le within)

-- spec: gen.std.ordering gen.std.tuple-impl
def tupleStage : Stage (Inputs g parts) (Method (product parts) g) Unit :=
  Stage.ofDecision (select g parts) (fun entries out => n ≤ 12 ∧
    ∃ methods : ∀ i, Method (parts i) g, (∀ i, entries i = some (methods i)) ∧
      out = TupleComparison.method methods) (selected g parts)

end Reference.Validity.OrderEntry

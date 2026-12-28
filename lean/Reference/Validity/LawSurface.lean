import Reference.Validity.LawMeaning
import Reference.Validity.WitnessBinding

/-! A dictionary is already resolved and specialized. Its surface is
available to callers through a bound, including when a default is
inherited. The absence of a law at a slot does not invalidate a trait.
Reading that slot as a proof does require a proof-returning logic fn. -/
namespace Reference.Validity.LawSurface
open LawApply WitnessRoute

variable {A T P : Type}

-- spec: gen.trait.laws
inductive Result (A T P : Type) where
  | value
  | proposition
  | proof (s : Telescope A T P)

-- spec: gen.trait.laws
structure Method (A T P : Type) where
  kind : OverrideContract.Kind
  result : Result A T P

-- spec: gen.trait.laws
def classify : Option (Method A T P) → Option (Telescope A T P)
  | some ⟨.logical,.proof s⟩ => some s
  | _ => none

-- spec: gen.trait.laws
theorem classified (m : Option (Method A T P)) (s : Telescope A T P) :
    classify m = some s ↔ m = some ⟨.logical,.proof s⟩ := by
  cases m with
  | none => simp [classify]
  | some m => rcases m with ⟨k,r⟩; cases k <;> cases r <;> simp [classify]

-- spec: gen.trait.laws core.check.evidence
abbrev Members (A T P : Type) := Nat → Nat → Option (Method A T P)

-- spec: gen.trait.laws core.check.evidence
abbrev Selection (A T P : Type) := Nat × Telescope A T P

variable (table : Table) (env : List Nat) (methods : Members A T P) (field : Nat)

-- spec: gen.trait.laws core.check.evidence
def lookup (r : Route) : Except Unit (Selection A T P) :=
  match resolve table env r with
  | none => .error ()
  | some i =>
    match classify (methods i field) with
    | none => .error ()
    | some s => .ok (i,s)

-- spec: gen.trait.laws core.check.evidence
def Chosen (r : Route) (out : Selection A T P) :=
  Resolves table env r out.1 ∧ methods out.1 field = some ⟨.logical,.proof out.2⟩

-- spec: gen.trait.laws core.check.evidence
theorem chosen (r : Route) (out : Selection A T P) :
    lookup table env methods field r = .ok out ↔ Chosen table env methods field r out := by
  rcases out with ⟨i,s⟩
  simp only [lookup,Chosen,← resolved,← classified]
  cases resolve table env r with
  | none => simp
  | some k =>
    by_cases h : k = i
    · subst i; cases eq : classify (methods k field) <;> simp [eq]
    · cases eq : classify (methods k field) <;> simp [h,eq]

-- spec: gen.trait.laws core.check.evidence
def stage : Stage Route (Selection A T P) Unit :=
  Stage.ofDecision (lookup table env methods field) (Chosen table env methods field)
    (chosen table env methods field)

-- spec: gen.trait.laws core.check.evidence
theorem specialized (rs : List Route) (bs : List Nat) (ok : WitnessBinding.Instantiates table env rs bs)
    (r direct : Route) (via : WitnessBinding.substitute rs r = some direct) :
    lookup table bs methods field r = lookup table env methods field direct := by
  have eq := WitnessBinding.substitution table env rs bs ok r
  rw [via,Option.bind_some] at eq
  unfold lookup
  rw [eq]

end Reference.Validity.LawSurface

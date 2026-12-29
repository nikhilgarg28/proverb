import Reference.Validity.EquivalenceStage
import Reference.Validity.EquivalenceCases

/-! A model-existence statement for the five translated judgments. A
candidate decides what evidence can lawfully be supplied for a relation.
A scope specifies which of that evidence is actually present. -/
namespace Reference.Validity.EquivalenceModel
open Reference.Validity.Equivalence Reference.Validity.EquivalenceLibrary
open Reference.Validity.DerivedRelation Reference.Validity.EquivalenceStage

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
structure Meaning where
  permits : Carrier → Level → Prop
  evidence : ∀ c l, permits c l → l.Laws c.rel

-- spec: gen.std.exact-equiv.helper
def Meaning.scope (m : Meaning) (c : Carrier) (visible : Level → Prop)
    (provided : ∀ l, visible l → m.permits c l) : Context c.rel :=
  ⟨visible, fun l found => m.evidence c l (provided l found)⟩

/-- All clauses quantify over the same interpretation. The quantifiers over
scopes range over arbitrary subsets of the available lawful evidence.
The conditional library and structural cases keep their visibility requirements. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv gen.std.exact-equiv.helper
structure Satisfies (m : Meaning) : Prop where
  written : ∀ c l, m.permits c l ↔ Declared c.rel l
  partialBodies : ∀ c (d : PartialDecl c.ty), d.Admits c.rel ↔
    m.permits c .partialEquiv ∧ ∃ s t, d = .members c.rel (.proved s) (.proved t)
  reflBodies : ∀ c (d : PartialDecl c.ty) b, AdmitsEquiv c.rel (d.Admits c.rel) b ↔
    m.permits c .equiv ∧ d.Admits c.rel ∧ ∃ proof, b = .proved proof
  exactBodies : ∀ c (d : PartialDecl c.ty) b e,
    let parent := AdmitsEquiv c.rel (d.Admits c.rel) b
    AdmitsExact c.rel parent e ↔ m.permits c .exactEquiv ∧ parent ∧ ∃ proof, e = .proved proof
  builtin : ∀ b : Builtin, b.Requires → m.permits b.carrier .equiv
  coincides : ∀ c, m.permits c .exactEquiv → ∀ a b, c.rel a b ↔ a = b
  library : ∀ {ι : Type} (types : ι → Carrier) (visible : ι → Prop),
    (∀ i, visible i → m.permits (types i) .exactEquiv) → ∀ q : Request ι,
    q.Provides visible → m.permits (q.carrier types) .exactEquiv
  rawFloat : ∀ p, ¬ m.permits (ieee p) .exactEquiv
  derive : ∀ {ι : Type} {A : ι → Type} (schema : Schema ι) (r : ∀ i, A i → A i → Prop)
    (q : Query schema r), q.Eligible ↔ ∃ entry, install q = .ok entry ∧ entry.val = q.level ∧
      m.permits ⟨V (A := A) schema, Rel schema r⟩ entry.val
  deriveInputs : ∀ {ι : Type} (input : DerivedRelation.Input ι) req parent fields site level,
    input.Derives req parent fields site level ↔ ∃ s, input = .structural s ∧ Generates s req parent fields site level
  modelSelection : ∀ c generated kind l, ModelEvidence generated (m.permits c) kind l ↔
    (match kind with | .structural => generated l | .handwritten => m.permits c l)
  helper : ∀ c (visible : Level → Prop) (provided : ∀ l, visible l → m.permits c l)
    (a b : c.ty) (h : c.rel a b), visible .exactEquiv ↔
      ∃ eq, Helper (m.scope c visible provided) h eq ∧ ∀ p : c.ty → Prop, p a → p b

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def interpretation : Meaning := ⟨fun c l => l.Laws c.rel, fun _ _ h => h⟩

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem satisfies_all : Satisfies interpretation where
  written c l := (declarations c.rel l).symm
  partialBodies c d := ⟨fun h => ⟨partial_laws d h, (partial_admission ..).mp h⟩,
    fun h => (partial_admission ..).mpr h.2⟩
  reflBodies c d b := ⟨fun h => ⟨equiv_laws d h, (equiv_admission d b).mp h⟩,
    fun h => (equiv_admission d b).mpr h.2⟩
  exactBodies c d b e := ⟨fun h => ⟨exact_laws d h, (exact_admission _ e).mp h⟩,
    fun h => (exact_admission _ e).mpr h.2⟩
  builtin b h := (declarations ..).mp (builtin_member b h)
  coincides _ h := Equivalence.coincides h
  library types _ evidence q h := (declarations ..).mp (library_members (model := types) evidence q h)
  rawFloat := ieee_inexact
  derive schema r q := by
    constructor
    · intro ok
      let e : Entry (Rel schema r) := ⟨q.level, generated_members schema ok (fun i => q.evidence i q.level)⟩
      exact ⟨e, (install_iff q e).mpr ⟨ok, rfl⟩, rfl, (declarations ..).mp e.property⟩
    · rintro ⟨e, run, _, _⟩
      exact ((install_iff q e).mp run).1
  deriveInputs := derive_inputs
  modelSelection c g k l := model_evidence g (interpretation.permits c) k l
  helper c vis given a b h := by
    let ctx := interpretation.scope c vis given
    constructor
    · intro found
      obtain ⟨same, use⟩ := (helper_available ctx h).mpr found
      exact ⟨same, use, fun p ha => same ▸ ha⟩
    · rintro ⟨same, use, _⟩
      exact (helper_available ctx h).mp ⟨same, use⟩

-- spec: gen.std.logical.refl gen.std.exact-equiv
def keyOnly : Carrier := ⟨EquivalenceCases.Rec, EquivalenceCases.keyRel⟩

/-- In every satisfying interpretation a blanket inference from Equiv to
ExactEquiv would contradict the written key-only declaration. -/
-- spec: gen.std.logical.refl gen.std.exact-equiv gen.std.exact-equiv.helper
theorem distinguishes_levels (m : Meaning) (model : Satisfies m) :
    m.permits keyOnly .equiv ∧ ¬ m.permits keyOnly .exactEquiv :=
  ⟨(model.written ..).mpr EquivalenceCases.key_members.2,
    fun permits => EquivalenceCases.key_inexact ((model.written ..).mp permits)⟩

/-- Negative control on the specification itself. Adding the hypothetical
rule that every Equiv is exact makes the family unsatisfiable in *every*
interpretation, by the two records that differ only in their note. -/
-- spec: gen.std.logical.refl gen.std.exact-equiv
theorem universal_promotion_inconsistent :
    ¬ ∃ m : Meaning, Satisfies m ∧ ∀ c, m.permits c .equiv → m.permits c .exactEquiv := by
  rintro ⟨m, model, promote⟩
  obtain ⟨equiv, inexact⟩ := distinguishes_levels m model
  exact inexact (promote keyOnly equiv)

/-- Only true is related to itself. Symmetry and transitivity hold on Bool
but reflexivity fails on the inhabited value false. -/
-- spec: gen.std.logical.laws gen.std.logical.refl
def partialBool : Carrier := ⟨Bool, fun a b => a = true ∧ b = true⟩

-- spec: gen.std.logical.laws gen.std.logical.refl
theorem partial_without_refl (m : Meaning) (model : Satisfies m) :
    m.permits partialBool .partialEquiv ∧ ¬ m.permits partialBool .equiv := by
  constructor
  · apply (model.written ..).mpr
    exact ⟨_, .checked (fun _ _ h => ⟨h.2, h.1⟩) (fun _ _ _ h k => ⟨h.1, k.2⟩)⟩
  · intro yes
    have impossible := (m.evidence _ _ yes).refl false
    cases impossible.1

/-- Relative satisfiability, with inhabited standard, derived (via the
universal derive clause) and inexact carriers in the same interpretation. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem joint_model : ∃ m : Meaning, Satisfies m ∧ m.permits (discrete Nat) .exactEquiv ∧
    (m.permits keyOnly .equiv ∧ ¬ m.permits keyOnly .exactEquiv) ∧
    (m.permits partialBool .partialEquiv ∧ ¬ m.permits partialBool .equiv) :=
  ⟨interpretation, satisfies_all, equality_laws Nat, distinguishes_levels interpretation satisfies_all,
    partial_without_refl interpretation satisfies_all⟩

/-- A record with two natural-number fields. The same field type can be
reachable through a generic bound exposing only Equiv. -/
-- spec: gen.derive.exact-equiv
def point : Schema Unit :=
  ⟨.pair (.field ()) (.field ()), by rintro ⟨⟩; simp [Shape.fields]⟩

-- spec: gen.derive.exact-equiv gen.std.exact-equiv
def pointQuery (exposeExact : Bool) (level : Level) : Query point (A := fun _ => Nat) (fun _ => Eq) where
  site := .logicalType
  level := level
  requested s _ := s == .logicalType
  parent s l := decide (s = .logicalType ∧ l ≠ .exactEquiv)
  parentEvidence _ l _ := by
    have laws := exact_members (root := point.root) (c := point.root) (fun (_ : Unit) => equality_laws Nat)
    cases l <;> first | exact laws | exact laws.toEquivLaws | exact laws.toPartialLaws
  component _ l := decide (l ≠ .exactEquiv) || exposeExact
  evidence _ l _ := by
    cases l <;> first | exact equality_laws Nat | exact (equality_laws Nat).toEquivLaws |
      exact (equality_laws Nat).toPartialLaws

/-- Closed inputs reach every outcome. The payloads and relational fact
are identical in the three runs. Only the request and the scope vary. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem reachable_outcomes :
    let a : V (A := fun _ => Nat) point := .pair (.field 2) (.field 7)
    let fact : Rel point (fun _ => Eq) a a := .pair (.field rfl) (.field rfl)
    (pipeline fact).check (pointQuery true .exactEquiv) = .ok ⟨rfl⟩ ∧
    (pipeline fact).check (pointQuery false .exactEquiv) = .error (.inl ()) ∧
    (pipeline fact).check (pointQuery false .equiv) = .error (.inr ()) := ⟨rfl, rfl, rfl⟩

end Reference.Validity.EquivalenceModel

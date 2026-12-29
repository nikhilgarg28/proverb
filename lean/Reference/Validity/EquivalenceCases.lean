import Reference.Validity.DerivedRelation
import Reference.Validity.EquivalenceLibrary

/-! Semantic instances of the decided RFC 0084 litmus programs. These
theorems use the declarations and relationships expressed by the fixtures;
parsing their source and reconstructing their proofs are later obligations. -/
namespace Reference.Validity.EquivalenceCases
open Reference.Validity.Equivalence Reference.Validity.EquivalenceLibrary
open Reference.Validity.DerivedRelation

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
structure Rec where
  key : Nat
  note : Nat

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def keyRel (a b : Rec) : Prop := a.key = b.key

-- spec: gen.std.logical.laws gen.std.logical.refl
theorem by_key {α : Type} (key : α → Nat) : EquivLaws (fun a b => key a = key b) :=
  ⟨⟨fun _ _ h => h.symm, fun _ _ _ ab bc => ab.trans bc⟩, fun _ => rfl⟩

-- spec: gen.std.logical.laws gen.std.logical.refl
theorem key_members : Declared keyRel .partialEquiv ∧ Declared keyRel .equiv :=
  ⟨(declarations ..).mpr (by_key Rec.key).toPartialLaws, (declarations ..).mpr (by_key Rec.key)⟩

-- spec: gen.std.logical.laws
theorem missing_symm (t : Body (∀ a b c, keyRel a b → keyRel b c → keyRel a c)) :
    ¬ PartialDecl.Admits (.members keyRel .missing t) keyRel := by intro h; cases h

/-- One counterexample refutes symmetry whether the proposed proof uses
a bare hole, opens the relation or goes through a generic helper. -/
-- spec: gen.std.logical.laws
theorem order_not_symmetric : ¬ Declared (fun a b : Nat => a < b) .partialEquiv := by
  intro h
  exact (by decide : ¬ (1 < 0)) (((declarations ..).mp h).symm 0 1 (by decide))

-- spec: gen.std.logical.refl
theorem missing_refl (d : PartialDecl Rec) : ¬ AdmitsEquiv keyRel (d.Admits keyRel) .missing :=
  fun h => nomatch h.2

-- spec: gen.std.logical.refl
theorem equal_implies_related {r : α → α → Prop} (laws : EquivLaws r) (a b : α) :
    (a = b → r a b) ∧ (¬ r a b → a ≠ b) := by
  have back : a = b → r a b := fun eq => eq ▸ laws.refl a
  exact ⟨back, fun no eq => no (back eq)⟩

-- spec: gen.std.exact-equiv gen.std.exact-equiv.helper
theorem key_inexact : ¬ Declared keyRel .exactEquiv := by
  intro h
  have same := ((declarations ..).mp h).exact ⟨0, 0⟩ ⟨0, 1⟩ rfl
  have impossible := congrArg Rec.note same
  cases impossible

-- spec: gen.std.exact-equiv.helper
theorem equiv_cannot_transport :
    EquivLaws keyRel ∧ ∃ (a b : Rec) (p : Rec → Prop), keyRel a b ∧ p a ∧ ¬ p b :=
  ⟨by_key Rec.key, ⟨0,0⟩, ⟨0,1⟩, (fun x => x.note = 0), rfl, rfl, by decide⟩

-- spec: gen.std.exact-equiv.helper
theorem equiv_only_helper (a b : Rec) (h : keyRel a b) :
    let ctx : Context keyRel :=
      ⟨fun l => l = .equiv, fun l found => by cases found; exact by_key Rec.key⟩
    ¬ ∃ proof, Helper ctx h proof := by
  dsimp only
  intro call
  cases (helper_available _ h).mp call

-- spec: gen.std.exact-equiv
theorem option_requires_exact (p : Payload ι) (inScope : ι → Prop) (absent : ¬ inScope p.model) :
    ¬ (Request.optionModel p).Provides inScope := fun h => absent h.2

-- spec: gen.std.exact-equiv
theorem model_examples (inScope : Carrier → Prop) (nat : inScope (discrete Nat))
    (bool : inScope (discrete Bool)) (present : ∀ c, inScope c → ExactLaws c.rel) :
    ExactLaws (option (option (discrete Nat))).rel ∧
    Declared ((Request.resultModel ⟨discrete Bool, True⟩ ⟨discrete Nat, True⟩).carrier id).rel .exactEquiv ∧
    ∀ p : Payload Carrier, p.runtimeEq → inScope p.model →
      Declared ((Request.optionModel p).carrier id).rel .exactEquiv :=
  ⟨option_laws _ (option_laws _ (present _ nat)), library_members (model := id) present _ ⟨True.intro, True.intro, bool, nat⟩,
    fun _ runtime model => library_members (model := id) present _ ⟨runtime, model⟩⟩

/-- The runtime comparison contract contributes its true branch fact. The
Option model gives the caller sameness on that branch. -/
-- spec: gen.std.exact-equiv
theorem option_branch (p : Carrier) (law : ExactLaws p.rel) (a b : (option p).ty)
    (answer : Bool) (contract : (answer = true) ↔ (option p).rel a b) (yes : answer = true) :
    a = b := (option_laws p law).exact a b (contract.mp yes)

-- spec: gen.std.exact-equiv
theorem tuple_boundary (c : Carrier) (v : Carrier → Prop) (h : v c) :
    (Request.tuple 12 (fun _ => c)).Provides v ∧ ¬ (Request.tuple 13 (fun _ => c)).Provides v :=
  ⟨⟨by decide, fun _ => h⟩, fun big => (by decide : ¬ 13 ≤ 12) big.1⟩

-- spec: gen.derive.exact-equiv
theorem inexact_field (schema : Schema ι) (site : Site) (req parent : Site → Level → Prop)
    (evidence : ι → Level → Prop) (field : ι) (missing : ¬ evidence field .exactEquiv) :
    ¬ Generates schema req parent evidence site .exactEquiv :=
  fun h => missing (((generates_iff ..).mp h).2.2 field)

/-- The Outer fixture compares Rec and Nat. The counterexample for Rec
discharges the missing-field premise even if all possible laws are visible. -/
-- spec: gen.derive.exact-equiv
theorem outer_rejects (req parent : Site → Level → Prop) :
    let s : Schema Bool := ⟨.pair (.field false) (.field true), by intro i; cases i <;> simp [Shape.fields]⟩
    let fields := fun (i : Bool) (l : Level) =>
      if i then Declared (α := Nat) Eq l else Declared keyRel l
    ¬ Generates s req parent fields .logicalType .exactEquiv := by
  dsimp only
  apply inexact_field (field := false)
  exact key_inexact

-- spec: gen.derive.exact-equiv gen.std.logical.laws
theorem shade_symm (a b : Value (fun _ : Unit => Nat) (.either (.field ()) .unit) (.either (.field ()) .unit)) :
    Related (fun _ => Eq) a b → Related (fun _ => Eq) b a :=
  symmetric (fun _ => (equality_laws Nat).toPartialLaws)

/-- Generated proofs are ordinary members. Their exact evidence feeds the
public helper, and the result can be passed on for any dependent fact. -/
-- spec: gen.derive.exact-equiv gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.std.exact-equiv.helper
theorem derived_transport (schema : Schema ι) {A : ι → Type} {r : ∀ i, A i → A i → Prop}
    {wanted parents : Site → Level → Prop} {available : ι → Level → Prop} {site : Site}
    (gen : Generates schema wanted parents available site .exactEquiv)
    (members : ∀ i, available i .exactEquiv → ExactLaws (r i))
    (a b : Value A schema.root schema.root) (ab : Related r a b) :
    let ctx : Context (Related (root := schema.root) r (c := schema.root)) :=
      ⟨fun l => Generates schema wanted parents available site l ∧ Declared _ l,
        fun l found => (declarations _ l).mp found.2⟩
    ∃ same : a = b, Helper ctx ab same ∧ ∀ p : Value A schema.root schema.root → Prop, p a → p b := by
  have admitted := generated_members schema (r := r) gen members
  have laws : ExactLaws _ := (declarations ..).mp admitted
  exact ⟨helper_equality laws ab, .apply (And.intro gen admitted), fun p => replace_in_fact laws p ab⟩

/-- Concrete two-Nat record realizes the hypotheses of the joint theorem. -/
-- spec: gen.derive.exact-equiv gen.std.exact-equiv.helper
theorem point_transport :
    let root : Shape Unit := .pair (.field ()) (.field ())
    ∀ (a b : Value (fun _ : Unit => Nat) root root), Related (fun _ => Eq) a b →
      ∀ (p : Value (fun _ : Unit => Nat) root root → Prop), p a → p b := by
  let schema : Schema Unit := ⟨.pair (.field ()) (.field ()), by intro i; cases i; simp [Shape.fields]⟩
  let parent := fun (s : Site) (l : Level) =>
    s = .logicalType ∧ Declared (α := Value (fun _ : Unit => Nat) schema.root schema.root) (Related (fun _ => Eq)) l
  have gen : Generates schema (fun s _ => s = .logicalType) parent (fun _ _ => True) .logicalType .exactEquiv := by
    refine ⟨rfl, ?_, fun _ _ => True.intro⟩
    intro p hp
    cases hp
    exact ⟨rfl, (declarations ..).mpr (equiv_members (fun _ => (equality_laws Nat).toEquivLaws))⟩
  dsimp only
  intro a b related
  obtain ⟨_, _, transport⟩ := derived_transport (r := fun _ => Eq) schema gen
    (fun _ _ => equality_laws Nat) a b related
  exact transport

end Reference.Validity.EquivalenceCases

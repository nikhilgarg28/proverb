import Reference.Validity.LogicalMembers
import Reference.Validity.DerivedRelation

/-! At a resolved derive site the schema lists precisely the compared
fields. Recursive occurrences reuse the same declaration. Only equality
traits are derived here, independently of any candidate order. -/
namespace Reference.Validity.LogicalFields
open LogicalPlan LogicalLift LogicalEntry LogicalComparison
open DerivedRelation (Schema Value Related)

variable {n : Nat} (fields : Fin n → Model) (schema : Schema (Fin n))

-- spec: gen.std.logical gen.derive.exact-equiv
abbrev Data := Value (fun i => (fields i).ty) schema.root schema.root

variable (le : Data fields schema → Data fields schema → Prop)

-- spec: gen.std.logical gen.derive.exact-equiv
abbrev carrier : Model :=
  ⟨Data fields schema,Related (fun i => (fields i).rel),le⟩

-- spec: gen.std.logical gen.derive.exact-equiv
def derived (key : Nat) (parts : ∀ i, Plan (fields i) .partialEquiv) :
    Plan (carrier fields schema le) .partialEquiv :=
  compound key fields parts fun law => DerivedRelation.partial_members
    (r := fun i => (fields i).rel) law

-- spec: gen.std.logical gen.derive.exact-equiv
def reflexive (key : Nat) (parts : ∀ i, Plan (fields i) .equiv) :
    Plan (carrier fields schema le) .equiv :=
  compound key fields parts fun law => DerivedRelation.equiv_members
    (r := fun i => (fields i).rel) law

-- spec: gen.std.logical gen.derive.exact-equiv
theorem relation (key : Nat) (parts : ∀ i, Plan (fields i) .partialEquiv)
    (x y : Data fields schema) (env : Env) (t : Term (Data fields schema)) :
    (LogicalUse.stage (derived fields schema le key parts) x y).check (env,.equiv) = .ok t ↔
      (env key = true ∧ ∀ i, Available env (parts i).tree) ∧
      t = .related (Related (fun i => (fields i).rel)) x y := by
  rw [LogicalUse.equality]
  exact and_congr (children ..) Iff.rfl

-- spec: gen.std.logical gen.derive.exact-equiv
theorem reflexivity (key : Nat) (parts : ∀ i, Plan (fields i) .equiv)
    (env : Env) (e : Entry (carrier fields schema le) .equiv)
    (ok : lookup (reflexive fields schema le key parts) env = .ok e) :
    (env key = true ∧ ∀ i, Available env (parts i).tree) ∧
      ∀ x : Data fields schema, Related (fun i => (fields i).rel) x x :=
  ⟨(children ..).mp ((found ..).mp ok).1,e.laws.refl⟩

-- spec: gen.std.logical gen.derive.exact-equiv
theorem no_order (key : Nat) (parts : ∀ i, Plan (fields i) .equiv)
    (x y : Data fields schema) (env : Env) :
    (LogicalUse.stage (reflexive fields schema le key parts) x y).check (env,.le) =
      .error .partialOrder := by
  change resolve (LogicalUse.evidence (lookup (reflexive fields schema le key parts) env)) x y .le = _
  cases lookup (reflexive fields schema le key parts) env <;> rfl

-- spec: gen.std.logical gen.std.logical.refl
def set (A : Type) (cmp : (A → Prop) → (A → Prop) → Prop) : Model :=
  ⟨A → Prop,(EquivalenceLibrary.Builtin.set A).carrier.rel,cmp⟩

-- spec: gen.std.logical gen.std.logical.refl
theorem membership (A : Type) (cmp : (A → Prop) → (A → Prop) → Prop) :
    LogicalMembers.requirements (set A cmp) .equiv ∧
      ∀ s t : A → Prop, (set A cmp).rel s t ↔ ∀ a, s a ↔ t a :=
  ⟨(LogicalMembers.characterized ..).mpr
    ((Reference.Validity.Equivalence.declarations _ .equiv).mp
      (EquivalenceLibrary.builtin_member (.set A) trivial)),fun _ _ => Iff.rfl⟩

end Reference.Validity.LogicalFields

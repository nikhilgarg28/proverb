import Reference.Validity.Structural
import Reference.Validity.DerivedRelation

/-! An aggregate has one resolved schema for runtime fields, snapshots
and structural models. The model relation need only be an equivalence.
The derived proof uses each field's law on *snapshots* and preserves the
variant tags of finite values, including recursive occurrences. -/
namespace Reference.Validity.StructuralDerive
open Reference.Validity.Equivalence DerivedRelation Structural

variable {ι : Type} {A B : ι → Type} {root c : Shape ι}

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
def project (f : ∀ i, A i → B i) : {s : Shape ι} → Value A root s → Value B root s
  | _, .unit => .unit
  | _, .field (i := i) x => .field (f i x)
  | _, .pair l r => .pair (project f l) (project f r)
  | _, .left x => .left (project f x)
  | _, .right x => .right (project f x)
  | _, .roll x => .roll (project f x)

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
theorem projected (f : ∀ i, A i → B i) (r : ∀ i, B i → B i → Prop)
    (s : ∀ i, A i → A i → Prop) (each : ∀ i a b, s i a b ↔ r i (f i a) (f i b))
    (x y : Value A root c) :
    Related s x y ↔ Related r (project f x) (project f y) := by
  constructor
  · intro h
    induction h with
    | unit => exact .unit
    | field h => exact .field ((each ..).mp h)
    | pair _ _ l r => exact .pair l r
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | roll _ ih => exact .roll ih
  · induction x with
    | unit => cases y; exact fun _ => .unit
    | field a =>
      cases y
      intro h
      cases h with | field eq => exact .field ((each ..).mpr eq)
    | pair _ _ l r =>
      cases y
      intro h
      cases h with | pair a b => exact .pair (l _ a) (r _ b)
    | left _ ih =>
      cases y <;> intro h <;> cases h
      exact .left (ih _ (by assumption))
    | right _ ih =>
      cases y <;> intro h <;> cases h
      exact .right (ih _ (by assumption))
    | roll _ ih =>
      cases y
      intro h
      cases h with | roll a => exact .roll (ih _ a)

variable {R S M : ι → Type} (v : ∀ i, View (R i) (S i) (M i))
    (schema : Schema ι)

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
abbrev Whole (A : ι → Type) := Value A schema.root schema.root

variable (eq : Whole schema R → Whole schema R → Bool)

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
def aggregate : View (Whole schema R) (Whole schema S) (Whole schema M) :=
  ⟨project (fun i => (v i).snap), project (fun i => (v i).model),
   Related (fun i => (v i).rel), eq⟩

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
theorem agreement (fields : ∀ i, Agrees (v i)) :
    Agrees (aggregate v schema eq) ↔
      ∀ a b, eq a b = true ↔ Related (fun i x y => (v i).eq x y = true) a b := by
  have both (a b : Whole schema R) :
      Related (fun i x y => (v i).eq x y = true) a b ↔
      (aggregate v schema eq).rel ((aggregate v schema eq).model ((aggregate v schema eq).snap a))
        ((aggregate v schema eq).model ((aggregate v schema eq).snap b)) := by
    refine (projected (fun i => (v i).snap)
      (fun i x y => (v i).rel ((v i).model x) ((v i).model y)) _ fields a b).trans ?_
    exact projected (fun i => (v i).model) (fun i => (v i).rel) _ (fun _ _ _ => Iff.rfl) _ _
  exact ⟨fun h a b => (h a b).trans (both a b).symm,
    fun h a b => (h a b).trans (both a b)⟩

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
theorem parent (fields : ∀ i, Parent (v i))
    (code : ∀ a b, eq a b = true ↔ Related (fun i x y => (v i).eq x y = true) a b) :
    Parent (aggregate v schema eq) :=
  ⟨equiv_members (fun i => (fields i).relation),
   (agreement v schema eq (fun i => (fields i).contract)).mpr code⟩

-- spec: types.class.structural gen.derive.exact-equiv
theorem identical (fields : ∀ i, Law (v i)) : Identical (aggregate v schema eq) := by
  intro a b h
  have lifted := (projected (fun i => (v i).model) (fun i => (v i).rel)
    (fun i x y => (v i).rel ((v i).model x) ((v i).model y))
    (fun _ _ _ => Iff.rfl) a b).mpr h
  exact DerivedRelation.faithful (fun i => (snapshot_laws (v i) (fields i).toParent).mp (fields i)) lifted

-- spec: types.class.structural gen.derive.checked
theorem generated (fields : ∀ i, Law (v i)) (equality : Parent (aggregate v schema eq)) :
    Admits (aggregate v schema eq)
      ⟨some ⟨equality⟩,.proved (identical v schema eq fields)⟩ :=
  .checked _ _

end Reference.Validity.StructuralDerive

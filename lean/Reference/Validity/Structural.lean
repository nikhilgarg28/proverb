import Reference.Validity.EquivalenceLibrary
import Reference.Validity.ConstIdentity
import Reference.Validity.LiteralClass

/-! A comparison operates on runtime values. The additional law is about
*all snapshots*, independently of which ones happen to be observed at
the calls in the program. The model relation is allowed to identify
distinct values outside the image of the model function. -/
namespace Reference.Validity.Structural
open Reference.Validity.Equivalence EquivalenceLibrary

-- spec: types.class.structural gen.std
structure View (R S M : Type) where
  snap : R → S
  model : S → M
  rel : M → M → Prop
  eq : R → R → Bool

variable {R S M : Type} (v : View R S M)

-- spec: types.class.structural gen.std gen.derive.checked
def Agrees : Prop :=
  ∀ a b, v.eq a b = true ↔ v.rel (v.model (v.snap a)) (v.model (v.snap b))

-- spec: types.class.structural gen.std
structure Parent : Prop where
  relation : EquivLaws v.rel
  contract : Agrees v

-- spec: types.class.structural
def Identical : Prop := ∀ x y, v.rel (v.model x) (v.model y) → x = y

-- spec: types.class.structural
structure Law : Prop extends Parent v where
  identical : Identical v

-- spec: types.class.structural gen.std.logical.refl
theorem models (law : Law v) (x y : S) :
    v.rel (v.model x) (v.model y) ↔ x = y :=
  ⟨law.identical x y, fun h => h ▸ law.relation.refl _⟩

-- spec: types.class.structural gen.std
theorem comparison (law : Law v) (a b : R) :
    v.eq a b = true ↔ v.snap a = v.snap b :=
  (law.contract a b).trans (models v law _ _)

/-- The induced relation on snapshots is exact. This result provides
no blanket implementation of ExactEquiv for the model's whole carrier. -/
-- spec: types.class.structural gen.std.exact-equiv
theorem snapshot_laws (h : Parent v) :
    Law v ↔ ExactLaws (fun x y => v.rel (v.model x) (v.model y)) :=
  ⟨fun law => from_coincidence (models v law), fun exactness => ⟨h,exactness.exact⟩⟩

-- spec: types.class.structural gen.std.exact-equiv
theorem faithful (parent : Parent v) (exactness : ExactLaws v.rel) :
    Law v ↔ ∀ x y, v.model x = v.model y → x = y := by
  constructor
  · intro h x y eq
    exact h.identical x y ((coincides exactness ..).mpr eq)
  · exact fun injective => ⟨parent,fun x y h => injective x y (exactness.exact _ _ h)⟩

-- spec: types.class.structural
theorem forgotten (x y : S) (different : x ≠ y) (hidden : v.model x = v.model y) :
    ¬ Law v := by
  intro law
  exact different (law.identical _ _ (hidden ▸ law.relation.refl _))

/-- An Eq supertrait entry has already been checked. Resolution may
still fail to find it. The body is the result of checking the submitted
logic member, using the same evidence format as the equivalence rules. -/
-- spec: types.class.structural
structure Request where
  parent : Option (PLift (Parent v))
  body : Body (Identical v)

-- spec: types.class.structural
inductive Admits : Request v → Prop where
  | checked (parent : Parent v) (law : Identical v) :
      Admits ⟨some ⟨parent⟩,.proved law⟩

-- spec: types.class.structural
def install (q : Request v) : Except Unit (PLift (Law v)) :=
  match q.parent, q.body with
  | some h, .proved law => .ok ⟨⟨h.down,law⟩⟩
  | _, _ => .error ()

-- spec: types.class.structural
theorem installs (q : Request v) (out : PLift (Law v)) :
    install v q = .ok out ↔ Admits v q := by
  constructor
  · rcases q with ⟨p,b⟩
    cases p <;> cases b <;> simp [install] <;> intros <;> constructor
  · intro ok
    cases ok
    cases out
    rfl

-- spec: types.class.structural
theorem denied (q : Request v) :
    install v q = .error () ↔ q.parent = none ∨ ¬ Supplies q.body := by
  rcases q with ⟨p,b⟩
  cases p <;> cases b <;> simp [install]
  all_goals first | exact fun h => nomatch h | exact .proved _

-- spec: types.class.structural
def stage : Stage (Request v) (PLift (Law v)) Unit :=
  Stage.ofDecision (install v) (fun q _ => Admits v q) (installs v)

-- spec: types.class.structural
theorem possible : (∃ q, Admits v q) ↔ Law v := by
  constructor
  · rintro ⟨q,h⟩; cases h with | checked p law => exact ⟨p,law⟩
  · exact fun h => ⟨_,.checked h.toParent h.identical⟩

/-- Neither comparison nor the call site checks the declaration again.
A missing implementation or explicit bound stays observable. -/
-- spec: types.class.structural
def compare (a b : R) : Option (PLift (Law v)) → Except Unit Bool
  | none => .error ()
  | some _ => .ok (v.eq a b)

-- spec: types.class.structural
theorem compared (a b : R) (visible : Option (PLift (Law v))) (result : Bool) :
    compare v a b visible = .ok result ↔
      visible ≠ none ∧ (result = true ↔ v.snap a = v.snap b) := by
  cases visible with
  | none => simp [compare]
  | some h =>
    simp only [compare, Except.ok.injEq, ← comparison v h.down]
    cases result <;> cases v.eq a b <;> simp

-- spec: types.class.structural
def callStage (a b : R) : Stage (Option (PLift (Law v))) Bool Unit :=
  Stage.ofDecision (compare v a b)
    (fun evidence r => evidence ≠ none ∧ (r = true ↔ v.snap a = v.snap b)) (compared v a b)

-- spec: types.class.structural types.arg.const.same
theorem same_const {A : Type} (known : Nat → List A → Option S) (law : Law v)
    (a b : R) (left right : Nat) :
    v.eq a b = true ↔ ConstIdentity.Same known
      (.closed left (v.snap a)) (.closed right (v.snap b)) :=
  (comparison v law a b).trans (ConstIdentity.closed ..).symm

-- spec: types.class.structural types.class.literal types.param.const
theorem const_domain (visible : Option (PLift (Law v))) (bounds : List Nat)
    (owner : ConstParameter.Owner) (ty : ConstForm.Ty) (t : LiteralClass.Ty)
    (paths : List (List Nat)) (uses : List Nat) (out : ConstForm.Ty) :
    ConstParameter.admit owner (LiteralClass.profile bounds ty t visible.isSome paths uses) =
      .ok out ↔ LiteralClass.Has bounds t ∧ visible ≠ none ∧
      paths = [] ∧ uses = [] ∧ out = ty := by
  rw [LiteralClass.parameter]
  cases visible <;> simp

end Reference.Validity.Structural

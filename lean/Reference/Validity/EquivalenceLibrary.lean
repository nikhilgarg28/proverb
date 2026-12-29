import Reference.Validity.Equivalence

/-! Interpret the named library instances of RFC 0084 at the level of
logical values. Visible evidence is an input: an implementation or an
explicit bound may supply it. Mathematical exactness alone cannot. -/
namespace Reference.Validity.EquivalenceLibrary
open Reference.Validity.Equivalence

-- spec: gen.std.exact-equiv
structure Carrier where
  ty : Type
  rel : ty → ty → Prop

-- spec: gen.std.exact-equiv
def discrete (α : Type) : Carrier := ⟨α, Eq⟩

-- spec: gen.std.exact-equiv
theorem from_coincidence {r : α → α → Prop} (iffEq : ∀ x y, r x y ↔ x = y) : ExactLaws r := by
  refine ⟨⟨⟨?_, ?_⟩, fun x => (iffEq x x).mpr rfl⟩, fun x y => (iffEq x y).mp⟩
  · intro x y h; exact (iffEq y x).mpr ((iffEq x y).mp h).symm
  · intro x y z h k; exact (iffEq x z).mpr (((iffEq x y).mp h).trans ((iffEq y z).mp k))

-- spec: gen.std.exact-equiv gen.std.logical.refl
inductive Elements (r : α → α → Prop) : List α → List α → Prop where
  | nil : Elements r [] []
  | cons : r x y → Elements r xs ys → Elements r (x :: xs) (y :: ys)

-- spec: gen.std.exact-equiv gen.std.logical.refl
theorem elements_refl {r : α → α → Prop} (h : ∀ x, r x x) (xs : List α) : Elements r xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

-- spec: gen.std.logical.laws gen.std.logical.refl
theorem elements_equiv {r : α → α → Prop} (h : EquivLaws r) : EquivLaws (Elements r) := by
  refine ⟨⟨?_, ?_⟩, elements_refl h.refl⟩
  · intro xs ys xy
    induction xy with
    | nil => exact .nil
    | cons ab _ ih => exact .cons (h.symm _ _ ab) ih
  · intro xs ys zs xy yz
    induction xy generalizing zs with
    | nil => exact yz
    | cons ab _ ih =>
      cases yz with
      | cons bc tail => exact .cons (h.trans _ _ _ ab bc) (ih _ tail)

-- spec: gen.std.exact-equiv
theorem list_laws {r : α → α → Prop} (h : ExactLaws r) : ExactLaws (Elements r) := by
  apply from_coincidence
  intro xs ys
  constructor
  · intro related
    induction related with
    | nil => rfl
    | cons xy _ ih => cases h.exact _ _ xy; cases ih; rfl
  · rintro rfl; exact elements_refl h.refl xs

-- spec: gen.std.exact-equiv
def tuple (n : Nat) (fields : Fin n → Carrier) : Carrier :=
  ⟨(i : Fin n) → (fields i).ty, fun a b => ∀ i, (fields i).rel (a i) (b i)⟩

-- spec: gen.std.exact-equiv
theorem tuple_laws (fields : Fin n → Carrier) (laws : ∀ i, ExactLaws (fields i).rel) :
    ExactLaws (tuple n fields).rel := by
  apply from_coincidence
  exact fun x y => ⟨fun related => funext (fun i => (laws i).exact _ _ (related i)),
    fun eq => eq ▸ fun i => (laws i).refl (x i)⟩

-- spec: gen.std.exact-equiv
def option (p : Carrier) : Carrier := ⟨Option p.ty, fun
  | none, none => True
  | some a, some b => p.rel a b
  | _, _ => False⟩

-- spec: gen.std.exact-equiv
def result (p e : Carrier) : Carrier := ⟨Sum p.ty e.ty, fun
  | .inl a, .inl b => p.rel a b
  | .inr a, .inr b => e.rel a b
  | _, _ => False⟩

-- spec: gen.std.exact-equiv
theorem option_laws (p : Carrier) (h : ExactLaws p.rel) : ExactLaws (option p).rel := by
  apply from_coincidence
  intro x y
  cases x <;> cases y <;> simp [option, coincides h]

-- spec: gen.std.exact-equiv
theorem result_laws (p e : Carrier) (h : ExactLaws p.rel) (k : ExactLaws e.rel) :
    ExactLaws (result p e).rel := by
  apply from_coincidence
  intro x y
  cases x <;> cases y <;> simp [result, coincides h, coincides k]

-- spec: gen.std.exact-equiv
inductive Precision where
  | binary32 | binary64

-- spec: gen.std.exact-equiv
def Precision.width : Precision → Nat
  | .binary32 => 32
  | .binary64 => 64

-- spec: gen.std.exact-equiv
def Precision.fraction : Precision → Nat
  | .binary32 => 23
  | .binary64 => 52

/-- Non-NaNs have magnitude at most the encoding of infinity. IEEE
equality identifies both zero encodings and otherwise compares bits. -/
-- spec: gen.std.exact-equiv
def ieee (p : Precision) : Carrier :=
  let sign := 2 ^ (p.width - 1)
  let infinity := sign - 2 ^ p.fraction
  ⟨Fin (2 ^ p.width), fun a b =>
    a.val % sign ≤ infinity ∧ b.val % sign ≤ infinity ∧
      (a = b ∨ (a.val % sign = 0 ∧ b.val % sign = 0))⟩

-- spec: gen.std.exact-equiv
theorem ieee_inexact (p : Precision) : ¬ ExactLaws (ieee p).rel := by
  intro h
  cases p with
  | binary32 =>
    have nan := h.refl (⟨0x7fc00000, by decide⟩ : Fin (2 ^ 32))
    exact (by decide : ¬ (0x7fc00000 : Nat) % (2^31) ≤ 2^31 - 2^23) nan.1
  | binary64 =>
    have nan := h.refl (⟨0x7ff8000000000000, by decide⟩ : Fin (2 ^ 64))
    exact (by decide : ¬ (0x7ff8000000000000 : Nat) % (2^63) ≤ 2^63 - 2^52) nan.1

/-- The nominal distinction between runtime Eq and model ExactEquiv is
observable on Option and Result even when the model is concrete. -/
-- spec: gen.std.exact-equiv
structure Payload (ι : Type u) where
  model : ι
  runtimeEq : Prop

-- spec: gen.std.exact-equiv
inductive Atom where
  | nat | int | bool | unit | charModel | unsignedModel | signedModel
  | bounded (signed : Bool) (width : Nat)
  | totalFloat (p : Precision)

-- spec: gen.std.exact-equiv
def Atom.ty : Atom → Type
  | .nat | .charModel | .unsignedModel => Nat
  | .int | .signedModel => Int
  | .bool => Bool
  | .unit => Unit
  | .bounded false width => Fin (2 ^ width)
  | .bounded true width => {z : Int // -(2 ^ (width - 1) : Int) ≤ z ∧ z < 2 ^ (width - 1)}
  | .totalFloat p => Fin (2 ^ p.width)

-- spec: gen.std.exact-equiv
inductive Request (ι : Type u) where
  | primitive (a : Atom)
  | tuple (arity : Nat) (components : Fin arity → ι)
  | list (p : ι)
  | optionModel (p : Payload ι)
  | resultModel (p e : Payload ι)
  | rawFloat (p : Precision)

-- spec: gen.std.exact-equiv
def Request.carrier (model : ι → Carrier) : Request ι → Carrier
  | .primitive a => discrete a.ty
  | .tuple n fields => EquivalenceLibrary.tuple n (fun i => model (fields i))
  | .list p => ⟨List (model p).ty, Elements (model p).rel⟩
  | .optionModel p => option (model p.model)
  | .resultModel p e => result (model p.model) (model e.model)
  | .rawFloat p => ieee p

/-- Exactly the heads and bounds of the RFC's built-in and std instances.
Lookup uses resolved type identities, so distinct types can have the same
mathematical carrier and different implementations. -/
-- spec: gen.std.exact-equiv
def Request.Provides (inScope : ι → Prop) : Request ι → Prop
  | .primitive _ => True
  | .tuple n fields => n ≤ 12 ∧ ∀ i, inScope (fields i)
  | .list p => inScope p
  | .optionModel p => p.runtimeEq ∧ inScope p.model
  | .resultModel p e => p.runtimeEq ∧ e.runtimeEq ∧ inScope p.model ∧ inScope e.model
  | .rawFloat _ => False

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem library_members {inScope : ι → Prop} {model : ι → Carrier}
    (evidence : ∀ i, inScope i → ExactLaws (model i).rel) (q : Request ι) (h : q.Provides inScope) :
    Declared (q.carrier model).rel .exactEquiv := by
  apply (declarations _ _).mpr
  cases q with
  | primitive a => exact equality_laws a.ty
  | tuple n fields => exact tuple_laws _ (fun i => evidence _ (h.2 i))
  | list p => exact list_laws (evidence p h)
  | optionModel p => exact option_laws _ (evidence _ h.2)
  | resultModel p e => exact result_laws _ _ (evidence _ h.2.2.1) (evidence _ h.2.2.2)
  | rawFloat p => exact False.elim h

/-- An intrinsic declaration supplies its own reflexivity member. For a
set, extensional membership is stated abstractly, allowing membership to
incorporate the element equivalence. Only reflexivity is required here. -/
-- spec: gen.std.logical.refl
inductive Builtin where
  | seq (elem : Carrier) | set (elem : Type) | bounded (signed : Bool) (width : Nat)

-- spec: gen.std.logical.refl
def Builtin.carrier : Builtin → Carrier
  | .seq e => ⟨List e.ty, Elements e.rel⟩
  | .set α => ⟨α → Prop, fun s t => ∀ x, s x ↔ t x⟩
  | .bounded signed width => discrete (Atom.bounded signed width).ty

-- spec: gen.std.logical.refl
def Builtin.Requires : Builtin → Prop
  | .seq e => EquivLaws e.rel
  | _ => True

-- spec: gen.std.logical.refl
theorem builtin_member (b : Builtin) (h : b.Requires) : Declared b.carrier.rel .equiv := by
  apply (declarations ..).mpr
  cases b with
  | seq e => exact elements_equiv h
  | set α => exact ⟨⟨fun _ _ ab x => (ab x).symm, fun _ _ _ ab bc x => (ab x).trans (bc x)⟩,
      fun _ _ => Iff.rfl⟩
  | bounded s w => exact (equality_laws _).toEquivLaws

end Reference.Validity.EquivalenceLibrary

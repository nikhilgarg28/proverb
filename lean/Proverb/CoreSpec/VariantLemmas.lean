import Proverb.CoreSpec.BoolLemmas

/-!
# A value against one constructor

What a derived comparison and its proofs say of any type `T` whose values
are told apart by a number (`gen.derive.model.relations`). `tag b` is the
number of `b`'s constructor. `fields n M` is the type of a function from the
fields of the constructor numbered `n` to `M` of it, and `pick b M k` is `k`
at `b`'s fields. A derive writes these three for its type, and the rest is
here once, whatever the constructors are.

Proved over the kernel vocabulary and exported like `NatLemmas`.
-/
namespace Proverb.CoreSpec.VariantLemmas
universe u

/-- The prelude's `Nat.beq.sound`. -/
theorem same_number (a b : Nat) (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Whether `b` has the constructor numbered `i` and `f` says so of its
fields: `no` where the numbers differ. -/
noncomputable def check (T : Type u) (tag : T → Nat) (fields : Nat → (T → Type) → Type)
    (pick : (b : T) → (M : T → Type) → fields (tag b) M → M b)
    (A : Type) (no : A) (i : Nat) (f : fields i (fun _ => A)) (b : T) : A :=
  Bool.rec (motive := fun v => Nat.beq i (tag b) = v → A) (fun _ => no)
    (fun h => pick b (fun _ => A)
      (Eq.rec (motive := fun n _ => fields n (fun _ => A)) f (same_number i (tag b) h)))
    (Nat.beq i (tag b)) (Eq.refl (Nat.beq i (tag b)))

/-- A proposition as a type, for `pick` to give a proof. -/
def Lift (p : Prop) : Type := PSigma (fun _ : PUnit.{1} => p)

/-- What proves `P b` for `b` of the constructor numbered `i`: that it follows
where `f` holds of the fields of `b`. At a known `b` this is `P b` from what
`f` says of them. -/
def Proves (T : Type u) (tag : T → Nat) (fields : Nat → (T → Type) → Type)
    (pick : (b : T) → (M : T → Type) → fields (tag b) M → M b)
    (A : Type) (holds : A → Prop) (i : Nat) (f : fields i (fun _ => A)) (P : T → Prop)
    (b : T) : Type :=
  Lift ((h : Nat.beq i (tag b) = true) →
    holds (pick b (fun _ => A)
      (Eq.rec (motive := fun n _ => fields n (fun _ => A)) f (same_number i (tag b) h))) → P b)

/-- `P b` where `check i f b` holds, from `k`, which proves it at the fields
of the constructor numbered `i` wherever `f` holds of them. -/
theorem sound (T : Type u) (tag : T → Nat) (fields : Nat → (T → Type) → Type)
    (pick : (b : T) → (M : T → Type) → fields (tag b) M → M b)
    (A : Type) (no : A) (holds : A → Prop) (never : holds no → False)
    (i : Nat) (f : fields i (fun _ => A)) (P : T → Prop)
    (k : fields i (Proves T tag fields pick A holds i f P))
    (b : T) (e : holds (check T tag fields pick A no i f b)) : P b :=
  Bool.rec
    (motive := fun v => (h : Nat.beq i (tag b) = v) →
      holds (Bool.rec (motive := fun v => Nat.beq i (tag b) = v → A) (fun _ => no)
        (fun h => pick b (fun _ => A)
          (Eq.rec (motive := fun n _ => fields n (fun _ => A)) f (same_number i (tag b) h)))
        v h) → P b)
    (fun _ e => False.elim (never e))
    (fun h e =>
      PSigma.snd (pick b (Proves T tag fields pick A holds i f P)
        (Eq.rec (motive := fun n _ => fields n (Proves T tag fields pick A holds i f P))
          k (same_number i (tag b) h))) h e)
    (Nat.beq i (tag b)) (Eq.refl (Nat.beq i (tag b))) e

/-- `sound` of a comparison that is a `bool`. -/
theorem sound_bool (T : Type u) (tag : T → Nat) (fields : Nat → (T → Type) → Type)
    (pick : (b : T) → (M : T → Type) → fields (tag b) M → M b)
    (i : Nat) (f : fields i (fun _ => Bool)) (P : T → Prop)
    (k : fields i (Proves T tag fields pick Bool (fun t => t = true) i f P))
    (b : T) (e : check T tag fields pick Bool false i f b = true) : P b :=
  sound T tag fields pick Bool false (fun t => t = true) (BoolLemmas.differ False) i f P k b e

/-- `sound` of a comparison that is a proposition. -/
theorem sound_prop (T : Type u) (tag : T → Nat) (fields : Nat → (T → Type) → Type)
    (pick : (b : T) → (M : T → Type) → fields (tag b) M → M b)
    (i : Nat) (f : fields i (fun _ => Prop)) (P : T → Prop)
    (k : fields i (Proves T tag fields pick Prop (fun t => t) i f P))
    (b : T) (e : check T tag fields pick Prop (false = true) i f b) : P b :=
  sound T tag fields pick Prop (false = true) (fun t => t) (BoolLemmas.differ False) i f P k b e

#export_definitions exported [
  "Variant.check", check; "Variant.Lift", Lift; "Variant.Proves", Proves;
  "Variant.sound", sound; "Variant.sound.bool", sound_bool; "Variant.sound.prop", sound_prop]

/-- The exported definitions, each after the constants it uses. -/
def definitions : List ProofKernel.Definition := Exported.parse exported

end Proverb.CoreSpec.VariantLemmas

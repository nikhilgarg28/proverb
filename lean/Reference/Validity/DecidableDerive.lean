import Reference.Validity.DecidableMember
import Reference.Validity.CheckedDerive

/-! Compared data uses the same schema as derived ExactEquiv. A predicate
on the entire data tree accounts for all proof fields, including fields
whose propositions depend on the values of earlier components. -/
namespace Reference.Validity.DecidableDerive
open DerivedRelation DecidableMember

variable {ι : Type} {A : ι → Type} {root c : Shape ι}

-- spec: gen.derive.decidable-eq logic.decide.known
def same (entries : ∀ i, Entry (A i)) :
    {s : Shape ι} → Value A root s → Value A root s → Bool
  | _, .unit, .unit => true
  | _, .field (i := i) x, .field y => (entries i).same x y
  | _, .pair l r, .pair a b => same entries l a && same entries r b
  | _, .left x, .left y => same entries x y
  | _, .right x, .right y => same entries x y
  | _, .left _, .right _ | _, .right _, .left _ => false
  | _, .roll x, .roll y => same entries x y

-- spec: gen.derive.decidable-eq logic.decide.known
theorem fields (entries : ∀ i, Entry (A i)) (x y : Value A root c) :
    same entries x y = true ↔ Related (fun _ => Eq) x y := by
  constructor
  · induction x with
    | unit => cases y; exact fun _ => .unit
    | @field i x =>
      cases y with
      | field z => exact fun h => .field (((entries i).decides x z).mp h)
    | pair _ _ l r =>
      cases y with
      | pair a b =>
        rw [same,Bool.and_eq_true]
        exact fun h => .pair (l a h.1) (r b h.2)
    | left _ ih =>
      cases y with
      | left z => exact fun h => .left (ih z h)
      | right => simp [same]
    | right _ ih =>
      cases y with
      | right z => exact fun h => .right (ih z h)
      | left => simp [same]
    | roll _ ih =>
      cases y with
      | roll z => exact fun h => .roll (ih z h)
  · intro rel
    induction rel with
    | unit => rfl
    | @field i x y h => exact ((entries i).decides x y).mpr h
    | pair _ _ l r => simp [same,l,r]
    | left _ ih | right _ ih | roll _ ih => exact ih

-- spec: gen.derive.decidable-eq logic.decide.known
theorem identity (entries : ∀ i, Entry (A i)) (x y : Value A root c) :
    same entries x y = true ↔ x = y := by
  have laws := fun i => EquivalenceLibrary.from_coincidence (r := @Eq (A i)) (fun _ _ => Iff.rfl)
  rw [fields]
  exact ⟨faithful laws,fun eq => eq ▸ reflexive (fun i => (laws i).toEquivLaws) x⟩

-- spec: gen.derive.decidable-eq gen.derive.exact-equiv gen.std.exact-equiv
theorem compatible (entries : ∀ i, Entry (A i)) (r : ∀ i, A i → A i → Prop)
    (laws : ∀ i, Reference.Validity.Equivalence.ExactLaws (r i)) (x y : Value A root c) :
    same entries x y = true ↔ Related r x y := by
  rw [identity]
  exact ⟨fun eq => eq ▸ reflexive (fun i => (laws i).toEquivLaws) x,faithful laws⟩

-- spec: gen.derive.decidable-eq logic.prop.match.proof
theorem proof_fields {T : Type} (obligations : T → Prop) (x y : Subtype obligations) :
    x.val = y.val ↔ x = y := ⟨Subtype.ext, fun eq => congrArg Subtype.val eq⟩

-- spec: gen.derive.decidable-eq logic.prop.match.proof
theorem independent (entries : ∀ i, Entry (A i)) (obligations : Value A root c → Prop)
    (x y : Subtype obligations) :
    same entries x.val y.val = true ↔ x = y :=
  (identity entries x.val y.val).trans (proof_fields obligations x y)

-- spec: gen.derive.decidable-eq gen.std.decidable-eq
def generate (entries : ∀ i, Entry (A i)) (obligations : Value A root c → Prop) :
    Entry (Subtype obligations) :=
  ⟨fun x y => same entries x.val y.val,independent entries obligations⟩

-- spec: gen.derive.decidable-eq gen.std.decidable-eq gen.derive.checked
theorem installed (entries : ∀ i, Entry (A i)) (obligations : Value A root c → Prop)
    (src : CheckedDerive.Source) :
    let e := generate entries obligations
    (CheckedDerive.stage (DecidableMember.stage _ true)).check
      (src,.members e.same (.proved e.decides)) = .ok e := rfl

-- spec: gen.derive.decidable-eq gen.std.decidable-eq gen.derive.checked
theorem admitted (entries : ∀ i, Entry (A i)) (obligations : Value A root c → Prop)
    (g : DeciderReach.Graph n) (i : Fin n) (src : CheckedDerive.Source) :
    let e := generate entries obligations
    (CheckedDerive.stage (checkStage _ true g i)).check (src,.members e.same (.proved e.decides))
      = .ok e ↔ ¬ DeciderReach.Reaches g .classical i ∧ ¬ DeciderReach.Reaches g .choose i := by
  intro e
  rw [Stage.accepts]
  change (_ ∧ _ ∧ _) ↔ _
  exact ⟨And.left,fun h => ⟨h,rfl,rfl⟩⟩

end Reference.Validity.DecidableDerive

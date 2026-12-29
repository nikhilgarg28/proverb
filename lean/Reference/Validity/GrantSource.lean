import Reference.Validity.GrantShare
import Reference.Validity.RootKind

/-! Classification of a primitive source at a resolved library identity. This is a library judgment. It does not add a permission kind to the language. A private struct name on its own creates no authority. -/
namespace Reference.Validity.GrantSource
open StakeAsset RootKind

-- spec: perm.define perm.deed perm.root
inductive Source where
  | root (name : Name)
  | share (carrier : Nat)
  | nominal (id : Nat)

-- spec: perm.define perm.deed perm.root
inductive Authority where
  | root (kind : Kind)
  | share (carrier : Nat)

variable (e : Classes)

-- spec: perm.define perm.deed perm.root
inductive Valid : Source → Authority → Prop where
  | root : Valid (.root (.resolved k)) (.root k)
  | share : Eligible e c → Valid (.share c) (.share c)

-- spec: perm.define perm.deed perm.root
def select : Source → Except Unit Authority
  | .root name => do
    let k ← resolve name
    .ok (.root k)
  | .share c => do
    let _ ← StakeAsset.check e (.type c)
    .ok (.share c)
  | .nominal _ => .error ()

-- spec: perm.define perm.deed perm.root
theorem selected (s : Source) (o : Authority) : select e s = .ok o ↔ Valid e s o := by
  constructor
  · cases s with
    | root n =>
      rw [select,bind_ok]
      rintro ⟨k,h,eq⟩
      cases (resolved n k).mp h
      cases eq
      exact .root
    | share c =>
      rw [select,bind_ok]
      rintro ⟨_,h,eq⟩
      cases eq
      cases (StakeAsset.checked ..).mp h with
      | type ok => exact .share ok
    | nominal => intro h; cases h
  · intro h
    cases h with
    | root => rfl
    | share ok => exact (bind_ok ..).mpr ⟨_,(StakeAsset.checked ..).mpr (.type ok),rfl⟩

-- spec: perm.define perm.deed perm.root
def stage := Stage.ofDecision (select e) (Valid e) (selected e)

-- spec: perm.define perm.deed perm.root
theorem primitive (s : Source) (o : Authority) :
    (stage e).check s = .ok o ↔
      (∃ k, s = .root (.resolved k) ∧ o = .root k) ∨
        ∃ c, Eligible e c ∧ s = .share c ∧ o = .share c := by
  rw [Stage.accepts]
  constructor
  · intro ok
    cases ok with
    | root => exact .inl ⟨_,rfl,rfl⟩
    | share h => exact .inr ⟨_,h,rfl,rfl⟩
  · rintro (⟨_,rfl,rfl⟩|⟨_,h,rfl,rfl⟩)
    · exact .root
    · exact .share h

-- spec: perm.define perm.deed
theorem no_nominal (n : Nat) : (stage e).check (.nominal n) = .error () := rfl

-- spec: perm.define perm.deed perm.charter
theorem charter (c : Nat) :
    (stage e).check (.share c) = .ok (.share c) ↔ Eligible e c := by
  rw [Stage.accepts]
  exact ⟨fun h => by cases h; assumption,Valid.share⟩

end Reference.Validity.GrantSource

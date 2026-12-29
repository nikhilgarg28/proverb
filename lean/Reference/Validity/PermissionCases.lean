import Reference.Validity.DropMethodCases

/-! Comparing a method spelled with member references and one spelled
with concrete definitions. A negative lookup illustrates why searching
for a member name before substituting its definition is unsound. -/
namespace Reference.Validity.PermissionCases
open PermissionType PermissionParts DropSignature DropMethodCases

-- spec: gen.trait.perm.modes values.drop.contract perm.lookup.normalize
def members (d : Definitions) (a b g : Request) : Members :=
  ⟨resolve d a,resolve d b,resolve d g⟩

-- spec: gen.trait.perm.modes values.drop.contract perm.lookup.normalize gen.trait.contract
theorem expanded_signature (d : Definitions) (a b g : Nat) (m : Members)
    (defs : Valid context (slots m) m) :
    let chosen := members d (.atom (.associated a)) (.atom (.associated b)) (.atom (.associated g))
    checkMethod m (signature .mutable owner chosen) = .ok m ↔
      d a = m.needs ∧ d b = m.needsMut ∧ d g = m.gives := by
  dsimp only [checkMethod]
  rw [DropSignature.accepted]
  have yes : ∀ x, SignatureView.view (signature .mutable owner x).fields = types owner x :=
    fun _ => rfl
  rw [yes,same_types]
  cases m
  simp [defs,signature,members,resolve]

-- spec: perm.tuple.parts perm.lookup.normalize
def nested : Definitions :=
  let base : Definitions := fun n => permission n
  let first := extend base 7 (.tuple [.atom (.rigid (.permission 5)),.tuple []])
  extend first 8 (.merged (.atom (.associated 7)) (.atom (.associated 7)))

-- spec: perm.tuple.parts perm.lookup.normalize
theorem twice :
    let q := Shape.atom (Name.associated 8)
    (PermissionParts.pipeline nested).check q = .ok [5,5] := by
  rw [normalized]
  refine ⟨_,(resolved ..).mp rfl,(projected ..).mp ?_⟩
  simp [nested,extend,resolve,permission,parts]

-- spec: perm.tuple.parts perm.lookup.normalize
theorem unknown (d : Definitions) (n : Nat) :
    (PermissionParts.pipeline d).check (.atom (.rigid (.permission n))) = .ok [n] :=
  (normalized ..).mpr ⟨_,.rigid,.one⟩

-- spec: perm.lookup.normalize
theorem lookup_result (d : Definitions) (key : Nat) (t : Ty) :
    (lookup d (PermissionNotation.stage t)).check (.atom (.associated key)) =
      .ok (d key) ↔ t = d key := by
  rw [searched]
  change (∃ u, Resolves d (.atom (.associated key)) u ∧ t = u ∧ u = d key) ↔ _
  exact ⟨by rintro ⟨_,_,h,rfl⟩; exact h,fun h => ⟨_,.member,h,rfl⟩⟩

-- spec: perm.lookup.normalize perm.tuple.parts
theorem unequal :
    let query := lookup nested (PermissionNotation.stage (permission 8))
    query.check (.atom (.associated 8)) = .error (.inr ()) ∧
    query.check (.atom (.rigid (.permission 8))) = .ok (permission 8) := by
  dsimp only
  constructor
  · rw [rejection]
    refine ⟨_,(),.member,?_,rfl⟩
    change ¬ ∃ o, permission 8 = nested 8 ∧ nested 8 = o
    simp [nested,extend,resolve,permission]
  · exact (searched ..).mpr ⟨_,.rigid,rfl,rfl⟩

end Reference.Validity.PermissionCases

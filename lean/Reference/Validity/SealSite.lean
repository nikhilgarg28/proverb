import Reference.Validity.Resolution
import Reference.Validity.OpeningAudience
import Reference.Validity.Traversal

/-! Connect named module paths to the interned crate and module
identities at a field or item check. The interner is injective on
resolved segments. File placement plays no part in this translation. -/
namespace Reference.Validity.SealSite
open Reference.Organization OpeningAccess

-- spec: mod.vis.default
structure Interner where
  code : String → Nat
  faithful : ∀ x y, code x = code y → x = y

variable (i : Interner)

-- spec: mod.vis.default
def home (m : ModuleId) : Home :=
  ⟨i.code m.crateId,m.path.map i.code⟩

-- spec: mod.vis.default
theorem reflect (xs ys : List String) :
    xs.map i.code = ys.map i.code → xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq]
      exact fun ⟨a,b⟩ => ⟨i.faithful _ _ a,ih _ b⟩

-- spec: mod.vis.default
theorem path (xs ys : List String) :
    xs.map i.code <+: ys.map i.code ↔ xs <+: ys := by
  rw [List.prefix_iff_eq_take,List.prefix_iff_eq_take,List.length_map,← List.map_take]
  exact ⟨reflect i xs _,congrArg (List.map i.code)⟩

-- spec: mod.vis.default
theorem location (m s : ModuleId) :
    Descendant (home i m) (home i s) ↔ Resolution.Below m s := by
  change i.code m.crateId = i.code s.crateId ∧ m.path.map i.code <+: s.path.map i.code ↔ _
  rw [path]
  exact ⟨fun ⟨u,x⟩ => ⟨i.faithful _ _ u,x⟩,fun h => ⟨congrArg i.code h.1,h.2⟩⟩

-- spec: mod.vis.default mod.vis.fields
def audience : Visibility → OpeningAudience.Visibility
  | .everywhere => .everywhere
  | .within m => .within (home i m)

-- spec: mod.vis.default mod.vis.fields
theorem consistent (v : Visibility) (s : ModuleId) :
    OpeningAudience.Visibility.permits (home i s) (audience i v) = true ↔
      Resolution.Visible s v := by
  rw [OpeningAudience.granted]
  cases v with
  | everywhere => exact Iff.rfl
  | within m => exact location i m s

-- spec: mod.vis.default mod.vis.fields
theorem gate (m s : ModuleId) (v : OpeningAudience.Visibility) :
    OpeningAudience.access ⟨v,.within (home i m)⟩ (home i s) = true ↔
      OpeningAudience.Visible (home i s) v ∧ Resolution.Below m s := by
  rw [OpeningAudience.accessible]
  exact and_congr_right fun _ => location i m s

end Reference.Validity.SealSite

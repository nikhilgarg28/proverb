import Reference.Validity.PermissionParts
import Reference.Validity.OverrideContract

/-! Embedding permission types in the signature language. Tuple
boundaries, arity and Merged sides are observable at comparison,
even when they generate no requests. The form tags are local to this
type grammar. -/
namespace Reference.Validity.PermissionNotation
open PermissionType EquationPattern

-- spec: perm.tuple.parts values.drop.contract
def spine : List Expr → Expr
  | [] => .leaf (.form 0)
  | x :: xs => .app (.app (.leaf (.form 1)) x) (spine xs)

-- spec: perm.tuple.parts values.drop.contract
def code : Ty → Expr
  | .atom (.permission k) => .leaf (.typeName k)
  | .atom (.emptyNeed k) => .leaf (.localId k)
  | .tuple xs => .app (.leaf (.form 2)) (spine (xs.map code))
  | .merged a b => .app (.app (.leaf (.form 3)) (code a)) (code b)

-- spec: perm.tuple.parts values.drop.contract
theorem spine_injective (xs ys : List Expr) (h : spine xs = spine ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons =>
      obtain ⟨eq,tail⟩ := Expr.app.inj h
      rw [(Expr.app.inj eq).2,ih _ tail]

-- spec: perm.tuple.parts values.drop.contract gen.trait.contract
theorem faithful (x y : Ty) (h : code x = code y) : x = y := by
  induction x using Shape.rec (motive_2 := fun xs =>
      ∀ ys, xs.map code = ys.map code → xs = ys) generalizing y with
  | nil ys h => cases ys <;> cases h; rfl
  | cons x xs ih tail ys h =>
    cases ys with
    | nil => cases h
    | cons =>
      obtain ⟨eq,es⟩ := List.cons.inj h
      rw [ih _ eq,tail _ es]
  | atom a =>
    cases y with
    | atom b => cases a <;> cases b <;> simp [code] at h ⊢ <;> assumption
    | _ => cases a <;> simp [code] at h
  | tuple _ ih =>
    cases y with
    | atom b => cases b <;> simp [code] at h
    | merged => simp [code] at h
    | tuple =>
      rw [code,code] at h
      rw [ih _ (spine_injective _ _ (Expr.app.inj h).2)]
  | merged _ _ l r =>
    cases y with
    | atom b => cases b <;> simp [code] at h
    | tuple => simp [code] at h
    | merged =>
      rw [code,code] at h
      obtain ⟨eq,tail⟩ := Expr.app.inj h
      rw [l _ (Expr.app.inj eq).2,r _ tail]

-- spec: perm.tuple.parts values.drop.contract
def compare (expected actual : Ty) : Except Unit Ty :=
  if code expected = code actual then .ok actual else .error ()

-- spec: perm.tuple.parts values.drop.contract
theorem compared (expected actual out : Ty) :
    compare expected actual = .ok out ↔ expected = actual ∧ actual = out := by
  unfold compare
  split
  · rename_i h; rw [faithful _ _ h]; simp
  · rename_i ne
    exact iff_of_false (by intro h; cases h) (fun h => ne (congrArg code h.1))

-- spec: perm.tuple.parts values.drop.contract
def stage (expected : Ty) : Stage Ty Ty Unit :=
  Stage.ofDecision (compare expected) (fun t o => expected = t ∧ t = o) (compared expected)

-- spec: perm.tuple.parts
theorem nested (a b c : Ty) :
    let t := Shape.tuple [a,.tuple [b,c]]
    let u := Shape.tuple [a,b,c]
    PermissionParts.parts t = PermissionParts.parts u ∧ code t ≠ code u := by
  constructor
  · simp [PermissionParts.parts]
  · intro h
    have bad := faithful _ _ h
    simp at bad

-- spec: perm.tuple.parts values.drop.discard
theorem units :
    let u : Ty := .tuple []
    let pair : Ty := .tuple [u,u]
    PermissionParts.parts pair = [] ∧ code u ≠ code pair ∧
    DropStatus.classify (some (PermissionParts.contract u pair pair)) = .conditional := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp [PermissionParts.parts]
  · intro h; cases faithful _ _ h
  · simp [PermissionParts.contract,PermissionParts.parts,DropStatus.classify]

end Reference.Validity.PermissionNotation

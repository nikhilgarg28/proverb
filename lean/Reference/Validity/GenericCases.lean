import Reference.Validity.DefaultCases

namespace Reference.Validity.GenericCases
open GenericBody GenericAccess EquationPattern
open DefaultCases (member supplied)
open NameCases (root)
open EquationCases (x y goal binary call)

-- spec: logic.unfold.generic
def param := Expr.leaf (.localId 50)
-- spec: logic.unfold.generic
def u32 := Expr.leaf (.typeName 32)
-- spec: logic.unfold.generic
def wrap (t : Expr) := Expr.app (.leaf (.typeName 2)) t
-- spec: logic.unfold.generic
def bound (t : Expr) := Expr.app (.leaf (.name 9)) t

-- spec: logic.unfold.generic
def inst (t : Expr) : Instance :=
  ⟨⟨7,2,.direct,binary 1 (.slot 1) (.slot 1)⟩,.app (.leaf (.typeName 2)) (.slot 0),
    [.app (.leaf (.name 9)) (.slot 0)],fun i => if i = 0 then t else x,goal 2⟩

-- spec: logic.unfold.generic
def selected (t : Expr) : Candidate := ⟨8,supplied,some (inst t)⟩

-- spec: logic.unfold.generic
def atType (t : Expr) : Call := ⟨⟨wrap t,[bound t]⟩,true,true,[selected t]⟩

-- spec: logic.unfold.generic
def result (t : Expr) : OpeningRecord.Receipt := ⟨8,7,⟨call 8 t x,call 1 x x⟩⟩

-- spec: logic.unfold.generic
theorem generic (t : Expr) :
    check member .development (atType t) = .ok (result t) ∧
    check member (.release (.primitive 32)) (atType t) = .ok (result t) := by
  have head : matchesHead (atType t).env (inst t) = true :=
    (established ..).mpr ⟨rfl,by intro q h; cases List.mem_singleton.mp h; exact .head _⟩
  have hit : resolve (atType t).env (selected t) = some
      (request 8 (BodyDirection.target (BodyCases.decl root 2 (some 55))) (inst t)) := by
    rw [selected,resolve]
    exact ite_eq_left head
  rw [same _ _ (.release _)]
  suffices h : check member .development (atType t) = .ok (result t) from ⟨h,h⟩
  change BodySite.atPath member ⟨.original,⟨true,true,[resolve (atType t).env (selected t)]⟩⟩ = _
  rw [hit]
  rfl

-- spec: logic.unfold.generic
theorem concrete_only :
    let concrete := {inst u32 with pattern := .app (.leaf (.typeName 2)) (.leaf (.typeName 32))}
    let q := fun t => Call.mk ⟨wrap t,[bound u32]⟩ true true [⟨8,supplied,some concrete⟩]
    check member .development (q param) = .error () ∧
    check member (.release (.primitive 32)) (q param) = .error () ∧
    check member .development (q u32) = .ok (result u32) ∧
    check member .development {atType param with env := ⟨wrap param,[]⟩} = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.generic logic.unfold.defaults
theorem bound_only :
    let e := Candidate.mk 8 .evidence (some (inst param))
    let q := {atType param with candidates := [e]}
    check member .development q = .error () ∧
    check member (.release (.primitive 32)) q = .error () ∧
    check member .development {q with candidates := [selected param,e]} = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.generic logic.unfold.context
theorem distinct :
    let bool := Expr.leaf (.typeName 1)
    check member .development (atType u32) = .ok (result u32) ∧
    check member .development (atType bool) = .ok (result bool) ∧
    (result u32).equation.left ≠ (result bool).equation.left :=
  ⟨rfl,rfl,by decide⟩

-- spec: logic.unfold.generic
theorem entry :
    let model := Expr.app (.leaf (.typeName 4)) param
    let a : Args 3 := fun i => if i = 0 then model else x
    let f := Instance.mk ⟨1,3,.direct,binary 1 (.slot 1) (.slot 2)⟩ (.slot 0)
      [.app (.leaf (.name 9)) (.slot 0)] a (goal 3)
    let q := Call.mk ⟨model,[bound model]⟩ true true [⟨2,.free root,some f⟩]
    let left := Expr.app (call 2 model x) x
    check (.free root) .development q = .ok ⟨2,1,⟨left,call 1 x x⟩⟩ ∧
    left ≠ Expr.app (call 2 model y) x := ⟨rfl,by decide⟩

end Reference.Validity.GenericCases

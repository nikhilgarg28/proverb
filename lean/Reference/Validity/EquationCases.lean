import Reference.Validity.EquationLaw
import Reference.Validity.NestedCases

/-! The equation step of the eight RFC 0101 package cases. These are
judgments on resolved instances. Match and if nodes use rigid tags,
and the two bound fields in a list arm have fresh identities. -/
namespace Reference.Validity.EquationCases
open EquationPattern StrategyEquation

-- spec: logic.strategy.equation
def known : Expr → Bool
  | .leaf (.ctor _) => true
  | .app f _ => known f
  | _ => false

-- spec: logic.strategy.equation
def goal (n : Nat) : Context n := ⟨fun _ => true,known,fun _ => false⟩

-- spec: logic.strategy.equation
def x : Expr := .leaf (.localId 0)
-- spec: logic.strategy.equation
def y : Expr := .leaf (.localId 1)
-- spec: logic.strategy.equation
def nil : Expr := .leaf (.ctor 0)
-- spec: logic.strategy.equation
def call (f : Nat) (a b : Expr) : Expr := .app (.app (.leaf (.name f)) a) b

-- spec: logic.strategy.equation
def binary {n : Nat} (f : Nat) (a b : Pattern n) : Pattern n :=
  .app (.app (.leaf (.name f)) a) b

-- spec: logic.strategy.equation
def casesOnList (f : Nat) : Pattern 2 :=
  .app (.app (.app (.leaf (.form 0)) (.slot 0)) (.slot 1))
    (.app (.app (.leaf (.ctor 1)) (.leaf (.localId 2)))
      (binary f (.leaf (.localId 3)) (.slot 1)))

-- spec: logic.strategy.equation
def append (f : Nat) : Name 2 := .definition f (.structural 0) (casesOnList f)

-- spec: logic.strategy.equation
def opened (f : Nat) (a b : Expr) : Expr :=
  .app (.app (.app (.leaf (.form 0)) a) b)
    (.app (.app (.leaf (.ctor 1)) (.leaf (.localId 2))) (call f (.leaf (.localId 3)) b))

-- spec: logic.strategy.equation
theorem generic (f : Nat) (a b : Expr) (h : known a = true) :
    equation (goal 2) (append f) (call f a b) = some ⟨call f a b,opened f a b⟩ :=
  (definition (goal 2) f (fun i => if i = 0 then a else b) rfl (.structural 0)
    (casesOnList f)).mpr h

-- spec: logic.strategy.equation
theorem induction :
    let cons := Expr.app (.app (.leaf (.ctor 1)) x) y
    equation (goal 2) (append 7) (call 7 nil nil) = some ⟨call 7 nil nil,opened 7 nil nil⟩ ∧
    equation (goal 2) (append 7) (call 7 cons nil) = some ⟨call 7 cons nil,opened 7 cons nil⟩ :=
  ⟨generic _ _ _ rfl,generic _ _ _ rfl⟩

-- spec: logic.strategy.equation
theorem unknown : equation (goal 2) (append 7) (call 7 x nil) = none := rfl

-- spec: logic.strategy.equation
def appendNil : Name 1 :=
  .lemma (.same (binary 7 (.slot 0) (.leaf (.ctor 0))) (.slot 0)) []

-- spec: logic.strategy.equation
theorem twice :
    equation (goal 1) appendNil (call 7 (call 7 x nil) nil) =
      some ⟨call 7 (call 7 x nil) nil,call 7 x nil⟩ ∧
    equation (goal 1) appendNil (call 7 x nil) = some ⟨call 7 x nil,x⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.equation
def conditional {n : Nat} (c yes no : Pattern n) : Pattern n :=
  .app (.app (.app (.leaf (.form 1)) c) yes) no

-- spec: logic.strategy.equation
def maximum : Name 2 := .definition 8 .direct
  (conditional (binary 4 (.slot 0) (.slot 1)) (.slot 1) (.slot 0))

-- spec: logic.strategy.equation logic.strategy.steps
theorem one : equation (goal 2) maximum (call 8 x y) =
    some ⟨call 8 x y,.app (.app (.app (.leaf (.form 1)) (call 4 x y)) y) x⟩ := rfl

-- spec: logic.strategy.equation
def down : Name 1 :=
  .definition 9 .measured (conditional (binary 10 (.slot 0) (.leaf (.number 0)))
    (.leaf (.number 0)) (.app (.leaf (.name 9)) (binary 11 (.slot 0) (.leaf (.number 1)))))

-- spec: logic.strategy.equation
theorem measured (a : Expr) :
    let t := Expr.app (.leaf (.name 9)) a
    equation (goal 1) down t = some ⟨t,
      .app (.app (.app (.leaf (.form 1)) (call 10 a (.leaf (.number 0)))) (.leaf (.number 0)))
        (.app (.leaf (.name 9)) (call 11 a (.leaf (.number 1))))⟩ :=
  (definition (goal 1) 9 (fun _ => a) rfl .measured
    (conditional (binary 10 (.slot 0) (.leaf (.number 0)))
      (.leaf (.number 0)) (.app (.leaf (.name 9)) (binary 11 (.slot 0) (.leaf (.number 1)))))).mpr
    trivial

-- spec: logic.strategy.equation
theorem zero : (equation (goal 1) down (.app (.leaf (.name 9)) (.leaf (.number 0)))).isSome :=
  by rw [measured]; rfl

-- spec: logic.strategy.equation
def repeated : Name 1 := .lemma (.same (binary 7 (.slot 0) (.slot 0)) (.slot 0)) []

-- spec: logic.strategy.equation
theorem consistent :
    equation (goal 1) repeated (call 7 x x) = some ⟨call 7 x x,x⟩ ∧
    equation (goal 1) repeated (call 7 x y) = none := ⟨rfl,rfl⟩

-- spec: logic.strategy.equation
theorem skipped :
    equation (goal 2) (.lemma (.same (.slot 0) (.slot 1)) []) x = none ∧
    equation (goal 1) (.lemma (.other (.slot 0)) []) x = none ∧
    equation {goal 1 with application := fun _ => false} appendNil (call 7 x nil) = none :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.equation logic.fn.total.nested
theorem two_positions (body : Pattern 2) :
    StructuralCalls.structural (NestedCases.lists 2) [NestedCases.both] = .ok [0,1] ∧
    equation (goal 2) (.definition 12 (.structural 0) body) (call 12 x nil) = none ∧
    equation (goal 2) (.definition 12 (.structural 1) body) (call 12 x nil) =
      some ⟨call 12 x nil,fill (fun i => if i = 0 then x else nil) body⟩ :=
  ⟨NestedCases.tails,rfl,(definition (goal 2) 12 (fun i => if i = 0 then x else nil) rfl
    (.structural 1) body).mpr rfl⟩

end Reference.Validity.EquationCases

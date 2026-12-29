import Reference.Validity.WrittenConversion
import Reference.Validity.StrategyEncoding

/-! A checked proof travels with its statement. After argument
resolution a library lemma has a fixed list of required statements.
Only a successful check against those statements returns a new proof.
A unary template is a resolved predicate or function with one slot.
All applications have already passed ordinary type formation. -/
namespace Reference.Validity.EquationValue
open EquationPattern

-- spec: logic.unfold.scope logic.eq.use
def same (x y : Expr) := Expr.app (.app (.leaf (.form 2)) x) y

-- spec: logic.unfold.scope logic.eq.use
theorem encoding (x y : StrategyTerm.Source) :
    same (StrategyEncoding.encode x) (StrategyEncoding.encode y) =
      StrategyEncoding.encode (.pair .same x y) := rfl

-- spec: logic.unfold.scope logic.eq.use
theorem exact_pair (x y a b : Expr) : same x y = same a b ↔ x = a ∧ y = b := by
  simp [same]

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
def atValue (p : Pattern 1) (x : Expr) := fill (fun _ => x) p

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
inductive Lemma where
  | sym (x y : Expr)
  | trans (x y z : Expr)
  | congr (x y : Expr) (f : Pattern 1)
  | subst (x y : Expr) (p : Pattern 1)

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
def signature : Lemma → List Expr × Expr
  | .sym x y => ([same x y],same y x)
  | .trans x y z => ([same x y,same y z],same x z)
  | .congr x y f => ([same x y],same (atValue f x) (atValue f y))
  | .subst x y p => ([same x y,atValue p x],atValue p y)

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
inductive Applies : Lemma → List Expr → Expr → Prop where
  | sym : Applies (.sym x y) [same x y] (same y x)
  | trans : Applies (.trans x y z) [same x y,same y z] (same x z)
  | congr : Applies (.congr x y f) [same x y] (same (atValue f x) (atValue f y))
  | subst : Applies (.subst x y p) [same x y,atValue p x] (atValue p y)

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem required (l : Lemma) (args : List Expr) (out : Expr) :
    signature l = (args,out) ↔ Applies l args out := by
  constructor
  · cases l <;> intro eq <;> cases eq <;> constructor
  · intro h; cases h <;> rfl

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
def invoke (l : Lemma) (args : List Expr) : Except Unit Expr :=
  if (signature l).1 = args then .ok (signature l).2 else .error ()

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem applied (l : Lemma) (args : List Expr) (out : Expr) :
    invoke l args = .ok out ↔ Applies l args out := by
  rw [← required,invoke]
  cases signature l
  split <;> simp_all

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem rejected (l : Lemma) (args : List Expr) (u : Unit) :
    invoke l args = .error u ↔ ¬ ∃ e, Applies l args e := by
  cases u
  simp only [← required,invoke]
  cases signature l
  simp

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
def stage (l : Lemma) : Stage (List Expr) Expr Unit :=
  ⟨Applies l,fun a _ => ¬ ∃ e, Applies l a e,invoke l,applied l,rejected l⟩

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem substitute (R : Expr → Expr → Prop) (laws : WrittenEvidence.Congruence R)
    (x y : Expr) (eq : R x y) (p : Pattern 1) :
    R (atValue p x) (atValue p y) := by
  induction p with
  | slot => exact eq
  | leaf => exact laws.refl _
  | app _ _ l r => exact laws.app l r

-- spec: logic.unfold.scope logic.eq.use logic.eq.replace
theorem sound (R : Expr → Expr → Prop) (laws : WrittenEvidence.Congruence R)
    (holds : Expr → Prop) (identity : ∀ a b, holds (same a b) ↔ R a b)
    (respects : ∀ a b, R a b → holds a → holds b)
    (l : Lemma) (args : List Expr) (out : Expr) (ok : invoke l args = .ok out)
    (facts : ∀ q ∈ args, holds q) : holds out := by
  cases (applied ..).mp ok with
  | sym => exact (identity ..).mpr (laws.sym ((identity ..).mp (facts _ (.head _))))
  | trans =>
    exact (identity ..).mpr (laws.trans ((identity ..).mp (facts _ (.head _)))
      ((identity ..).mp (facts _ (.tail _ (.head _)))))
  | congr =>
    exact (identity ..).mpr (substitute _ laws _ _ ((identity ..).mp (facts _ (.head _))) _)
  | subst =>
    exact respects _ _ (substitute _ laws _ _ ((identity ..).mp (facts _ (.head _))) _)
      (facts _ (.tail _ (.head _)))

end Reference.Validity.EquationValue

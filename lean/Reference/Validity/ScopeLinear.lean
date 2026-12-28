import Reference.Validity.ScopeSearch
import Reference.Validity.HoleEquation

/-! The arithmetic boundary, after evaluation of numerals and
classification by type. Nonlinear subterms and opaque applications
arrive as whole atoms. Nat subtraction is also an atom here. This
models the input to arithmetic, independent of the elimination method. -/
namespace Reference.Validity.ScopeLinear
open EquationPattern EquationValue ProofUse ScopeSearch

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
inductive Form where
  | literal (n : Int)
  | atom (key : Expr)
  | add (x y : Form)
  | subtractInt (x y : Form)
  | scale (n : Int) (x : Form)

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
def denote (value : Expr → Int) : Form → Int
  | .literal n => n
  | .atom k => value k
  | .add x y => denote value x + denote value y
  | .subtractInt x y => denote value x - denote value y
  | .scale n x => n * denote value x

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
theorem atom_identity (x y : Expr) :
    (∀ v, denote v (.atom x) = denote v (.atom y)) ↔ x = y := by
  constructor
  · intro yes
    by_cases h : y = x
    · exact h.symm
    have eq := yes (fun a => if a = x then 1 else 0)
    simp [denote,h] at eq
  · rintro rfl v; rfl

-- spec: logic.unfold.scope logic.hole.linear
def keys : Form → List Expr
  | .literal _ => []
  | .atom k => [k]
  | .add x y | .subtractInt x y => keys x ++ keys y
  | .scale _ x => keys x

-- spec: logic.unfold.scope logic.hole.linear
theorem opaque_atoms (t : Form) (v w : Expr → Int)
    (agree : ∀ k ∈ keys t, v k = w k) : denote v t = denote w t := by
  induction t with
  | literal => rfl
  | atom => exact agree _ (.head _)
  | scale _ _ ih => rw [denote,denote,ih agree]
  | add _ _ l r | subtractInt _ _ l r =>
    rw [denote,denote,l (fun k h => agree k (List.mem_append_left _ h)),
      r (fun k h => agree k (List.mem_append_right _ h))]

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
def Satisfies (fs : List Expr) (term : Expr → Option Form) (v : Expr → Int) :=
  ∀ a b, same a b ∈ fs → ∀ l r, term a = some l → term b = some r → denote v l = denote v r

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
theorem equal_values (fs : List Expr) (term : Expr → Option Form) (v : Expr → Int)
    (facts : Satisfies fs term v) (a b : Expr) (eq : HoleEquation.Edge fs a b)
    (l r : Form) (left : term a = some l) (right : term b = some r) :
    denote v l = denote v r :=
  eq.elim (fun h => facts _ _ h l r left right) (fun h => (facts _ _ h r l right left).symm)

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
theorem retained (mode : WrittenConversion.Mode) (s u : State) (t : ProofBlock.Term)
    (ok : retain mode t s = .ok u) (x y : Expr)
    (statement : ProofBlock.Proves s.frame s.facts t (same x y))
    (goal : Expr) (term : Expr → Option Form) (v : Expr → Int)
    (l r : Form) (left : term x = some l) (right : term y = some r) :
    ∃ q, prepare u .linear (.body (.plain goal)) = .ok q ∧ q.goal = goal ∧
      (Satisfies q.facts term v ↔
        denote v l = denote v r ∧ Satisfies s.facts term v) := by
  obtain ⟨_,a,proved,fs⟩ := (ProofUse.retained ..).mp ok
  have eq : a = same x y := (ProofBlock.stage s.frame mode s.facts).unique proved statement
  subst a
  refine ⟨⟨goal,u.facts⟩,rfl,rfl,?_⟩
  dsimp only
  rw [fs]
  constructor
  · exact fun h => ⟨h _ _ (.head _) l r left right,fun a b mem => h _ _ (.tail _ mem)⟩
  · rintro ⟨new,old⟩ a b mem
    rcases List.mem_cons.mp mem with e|h
    · obtain ⟨rfl,rfl⟩ := (exact_pair ..).mp e
      intro c d hc hd
      cases Option.some.inj (left.symm.trans hc)
      cases Option.some.inj (right.symm.trans hd)
      exact new
    · exact old a b h

-- spec: logic.unfold.scope logic.eq.use logic.hole.linear
theorem successor (v : Expr → Int) (a b : Expr)
    (eq : denote v (.atom a) = denote v (.add (.atom b) (.literal 1))) :
    denote v (.atom b) < denote v (.atom a) := by
  simp only [denote] at *
  omega

end Reference.Validity.ScopeLinear

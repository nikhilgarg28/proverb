import Reference.Validity.EquationPattern
import Reference.Validity.DecisionOpening

/-! One permitted name and one subterm after ordinary elaboration.
The goal supplies its existing check on propositions. The non-proof
parameters of a lemma have slots. Proof parameters and other required
propositions enter the premise list instead. The application judgment
includes scope, type and generic instance constraints. -/
namespace Reference.Validity.StrategyEquation
open EquationPattern
variable {n : Nat}

-- spec: logic.strategy.equation
inductive Method (n : Nat) where
  | direct | structural (position : Fin n) | measured

-- spec: logic.strategy.equation
inductive Conclusion (n : Nat) where
  | other (proposition : Pattern n)
  | same (left right : Pattern n)

-- spec: logic.strategy.equation
inductive Name (n : Nat) where
  | definition (owner : Nat) (method : Method n) (body : Pattern n)
  | lemma (result : Conclusion n) (needs : List (Pattern n))

-- spec: logic.strategy.equation
structure Context (n : Nat) where
  application : Args n → Bool
  known : Expr → Bool
  check : Expr → Bool

-- spec: logic.strategy.equation logic.strategy.steps
structure Equation where
  left : Expr
  right : Expr

-- spec: logic.strategy.equation
def Ready (g : Context n) (a : Args n) : Method n → Prop
  | .structural i => g.known (a i) = true
  | _ => True

-- spec: logic.strategy.equation
def mode (g : Context n) (a : Args n) : Method n → DecisionOpening.Recursion
  | .direct => .direct
  | .measured => .measured
  | .structural i => .structural (g.known (a i))

-- spec: logic.strategy.equation logic.decide.known
theorem shared (g : Context n) (a : Args n) (m : Method n)
    (d : DecisionOpening.Application) (h : d.recursion = mode g a m) :
    DecisionOpening.eligible d (.name d.signature.owner) = true ↔ Ready g a m := by
  rw [DecisionOpening.permission]
  cases m with
  | structural i => cases k : g.known (a i) <;> simp [DecisionOpening.Gives,h,mode,Ready,k]
  | _ => simp [DecisionOpening.Gives,h,mode,Ready]

-- spec: logic.strategy.equation
def premises (g : Context n) (a : Args n) (ps : List (Pattern n)) :=
  ps.all (fun p => g.check (fill a p))

-- spec: logic.strategy.equation
theorem checked (g : Context n) (a : Args n) (ps : List (Pattern n)) :
    premises g a ps = true ↔ ∀ p ∈ ps, g.check (fill a p) = true := by
  simp [premises]

-- spec: logic.strategy.equation
def instanceOf (g : Context n) (l r : Pattern n) (gate : Args n → Bool)
    (t : Expr) : Option Equation :=
  (solve l t).bind fun a =>
    if g.application a && gate a then some ⟨t,fill a r⟩ else none

-- spec: logic.strategy.equation
theorem instantiated (g : Context n) (l r : Pattern n) (gate : Args n → Bool)
    (t : Expr) (e : Equation) :
    instanceOf g l r gate t = some e ↔
      Covers l ∧ ∃ a, fill a l = t ∧ g.application a = true ∧ gate a = true ∧ e = ⟨t,fill a r⟩ := by
  simp only [instanceOf,Option.bind_eq_some_iff,solved]
  constructor
  · rintro ⟨a,⟨covers,eq⟩,h⟩
    split at h
    · rename_i yes
      exact ⟨covers,a,eq,(Bool.and_eq_true ..).mp yes |>.1,
        (Bool.and_eq_true ..).mp yes |>.2,(Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨covers,a,eq,ok,yes,rfl⟩
    exact ⟨a,⟨covers,eq⟩,by simp [ok,yes]⟩

-- spec: logic.strategy.equation
def canOpen (g : Context n) (a : Args n) (m : Method n) : Bool :=
  match mode g a m with
  | .structural b => b
  | _ => true

-- spec: logic.strategy.equation
theorem allowed (g : Context n) (a : Args n) (m : Method n) :
    canOpen g a m = true ↔ Ready g a m := by
  cases m <;> simp [canOpen,mode,Ready]

-- spec: logic.strategy.equation logic.strategy.steps
def equation (g : Context n) (name : Name n) (t : Expr) : Option Equation :=
  match name with
  | .definition owner m body => instanceOf g (head n owner) body (fun a => canOpen g a m) t
  | .lemma (.same l r) ps => instanceOf g l r (fun a => premises g a ps) t
  | .lemma (.other _) _ => none

-- spec: logic.strategy.equation logic.strategy.steps
def Gives (g : Context n) (name : Name n) (t : Expr) (e : Equation) : Prop :=
  match name with
  | .definition owner m body =>
    ∃ a, fill a (head n owner) = t ∧ g.application a = true ∧ Ready g a m ∧ e = ⟨t,fill a body⟩
  | .lemma (.same l r) ps =>
    Covers l ∧ ∃ a, fill a l = t ∧ g.application a = true ∧
      (∀ p ∈ ps, g.check (fill a p) = true) ∧ e = ⟨t,fill a r⟩
  | .lemma (.other _) _ => False

-- spec: logic.strategy.equation logic.strategy.steps
theorem gives (g : Context n) (name : Name n) (t : Expr) (e : Equation) :
    equation g name t = some e ↔ Gives g name t e := by
  cases name with
  | definition => simp only [equation,Gives,instantiated,full,true_and,allowed]
  | lemma result => cases result <;> simp only [equation,Gives,instantiated,checked,reduceCtorEq]

-- spec: logic.strategy.equation logic.strategy.steps
theorem missing (g : Context n) (name : Name n) (t : Expr) :
    equation g name t = none ↔ ¬ ∃ e, Gives g name t e := by
  simp only [← gives]
  cases equation g name t <;> simp

-- spec: logic.strategy.equation logic.strategy.steps
def stage (g : Context n) (name : Name n) : Stage Expr (Option Equation) Empty :=
  ⟨fun t out => match out with
    | some e => Gives g name t e
    | none => ¬ ∃ e, Gives g name t e,
    fun _ _ => False,fun t => .ok (equation g name t),
    fun t out => by cases out <;> simp only [Except.ok.injEq,gives,missing],
    fun _ e => nomatch e⟩

-- spec: logic.strategy.equation
theorem definition (g : Context n) (owner : Nat) (a : Args n) (ok : g.application a = true)
    (m : Method n) (body : Pattern n) :
    let t := fill a (head n owner)
    equation g (.definition owner m body) t = some ⟨t,fill a body⟩ ↔ Ready g a m := by
  intro t
  rw [gives]
  constructor
  · rintro ⟨b,eq,_,h,_⟩
    obtain rfl : b = a := unique _ _ _ (full owner) eq
    exact h
  · exact fun h => ⟨a,rfl,ok,h,rfl⟩

-- spec: logic.strategy.equation
theorem lemma (g : Context n) (l r : Pattern n) (a : Args n) (ok : g.application a = true)
    (ps : List (Pattern n)) :
    let t := fill a l
    equation g (.lemma (.same l r) ps) t = some ⟨t,fill a r⟩ ↔
      Covers l ∧ ∀ p ∈ ps, g.check (fill a p) = true := by
  intro t
  rw [gives]
  constructor
  · rintro ⟨all,b,eq,_,h,_⟩
    obtain rfl : b = a := unique _ _ _ all eq
    exact ⟨all,h⟩
  · exact fun h => ⟨h.1,a,rfl,ok,h.2,rfl⟩

end Reference.Validity.StrategyEquation

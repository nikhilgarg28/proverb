import Reference.Validity.ProofUse
import Reference.Validity.KnownIdentity
import Reference.Validity.DecisionOpening

/-! The ordinary logical redexes permitted even inside an expansion.
Lambda and let binders are resolved templates. An ordinary match
has an aligned arm for every constructor and already typed field
arguments. None of these reductions receives an opening supply. -/
namespace Reference.Validity.ScopeReduction
open EquationPattern EquationValue

-- spec: logic.unfold.scope
inductive Redex where
  | beta (body : Pattern 1) (arg : Expr)
  | letIn (value : Expr) (body : Pattern 1)
  | arm {n : Nat} (arms : Nat → Pattern n) (tag : Nat) (fields : Args n)
  | call (fn arg : Expr)
  | unknownMatch (stuck : Expr)

-- spec: logic.unfold.scope
def reduce : Redex → Option Expr
  | .beta body arg => some (atValue body arg)
  | .letIn v body => some (atValue body v)
  | .arm cases tag fields => some (fill fields (cases tag))
  | .call .. | .unknownMatch .. => none

-- spec: logic.unfold.scope
inductive Step : Redex → Expr → Prop where
  | beta : Step (.beta b a) (fill (fun _ => a) b)
  | letIn : Step (.letIn a b) (fill (fun _ => a) b)
  | arm : Step (.arm cases tag fields) (fill fields (cases tag))

-- spec: logic.unfold.scope
theorem reduced (r : Redex) (e : Expr) : reduce r = some e ↔ Step r e := by
  constructor
  · cases r <;> intro h <;> first | contradiction | cases Option.some.inj h; constructor
  · intro h; cases h <;> rfl

-- spec: logic.unfold.scope
theorem blocked (r : Redex) :
    reduce r = none ↔ (∃ f x, r = .call f x) ∨ (∃ e, r = .unknownMatch e) := by
  cases r <;> simp [reduce]

-- spec: logic.unfold.scope
def stage : Stage Redex (Option Expr) Empty :=
  ⟨fun r out => match out with
    | none => (∃ f x, r = .call f x) ∨ (∃ e, r = .unknownMatch e)
    | some e => Step r e,
    fun _ _ => False,fun r => .ok (reduce r),
    by intro r out; cases out <;> simp [reduced,blocked],fun _ e => nomatch e⟩

-- spec: logic.unfold.scope
theorem after_insertion (b : Pattern 1) (x f arg : Expr) (call : atValue b x = .app f arg) :
    reduce (.beta b x) = some (.app f arg) ∧ reduce (.letIn x b) = some (.app f arg) ∧
    reduce (.call f arg) = none := by
  simp [reduce,call]

-- spec: logic.unfold.scope logic.decide.known
inductive Decision where
  | equality (q : KnownIdentity.Query)
  | application (a : DecisionOpening.Application)

-- spec: logic.unfold.scope logic.decide.known
def decideValue : Decision → Option Bool
  | .equality q =>
    match KnownIdentity.reduce q with
    | .bit b => some b
    | _ => none
  | .application _ => none

-- spec: logic.unfold.scope logic.decide.known
def Computes : Decision → Prop
  | .equality q => KnownIdentity.Ground q
  | .application _ => False

-- spec: logic.unfold.scope logic.decide.known
theorem automatic (d : Decision) : (∃ b, decideValue d = some b) ↔ Computes d := by
  cases d with
  | equality q =>
    rw [Computes,← KnownIdentity.computes,decideValue]
    cases KnownIdentity.reduce q <;> simp
  | application => simp [Computes,decideValue]

-- spec: logic.unfold.scope logic.decide.known
theorem manual (i a b : Nat) (fields : KnownIdentity.Query) :
    decideValue (.equality (.constructor .written i a b fields)) = none := rfl

-- spec: logic.unfold.scope logic.decide.known
theorem separate (a : DecisionOpening.Application) (access : DecisionOpening.Access)
    (p : DecisionScan.Program)
    (ok : (DecisionOpening.rewrite a access).expansion = some p) :
    decideValue (.application a) = none ∧ DecisionOpening.Gives a access ∧ p.source = a.body := by
  have h := (DecisionOpening.rewritten a access _).mp rfl
  have exp := h.2.2
  rw [ok] at exp
  exact ⟨rfl,exp.1,exp.2.1⟩

-- spec: logic.unfold.scope logic.decide.known
theorem sound (facts : Nat → Prop) (q : KnownIdentity.Query) (b : Bool)
    (ok : decideValue (.equality q) = some b) : b = true ↔ KnownIdentity.Holds facts q := by
  rw [decideValue] at ok
  have yes := KnownIdentity.sound facts q
  cases he : KnownIdentity.reduce q <;> rw [he] at ok yes
  · cases ok; exact yes
  all_goals contradiction

end Reference.Validity.ScopeReduction

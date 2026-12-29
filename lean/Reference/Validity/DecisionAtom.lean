import Reference.Validity.DecisionLogic
import Reference.Validity.DecisionCall
import Reference.Validity.DecidableMember
import Reference.Validity.RangePlan

/-! Selection at a resolved site. Comparison operands have already
been type checked. Each operand of a chain is a number of the given
kind. The scope supplies ordinary premises separately from additional
bounds required only to make a decision. -/
namespace Reference.Validity.DecisionAtom
open DecisionFact DecisionHeader DecisionCall
open Reference.Validity.Equivalence (ExactLaws)

-- spec: logic.decide.forms
inductive Number where
  | nat | int | integerModel (type : Nat)
  deriving DecidableEq

-- spec: logic.decide.forms
inductive Equality where
  | identity | different | related | unrelated
  deriving DecidableEq

-- spec: logic.decide.forms
inductive Op where
  | lt | le | gt | ge | equality (op : Equality)
  deriving DecidableEq

-- spec: logic.decide.forms
inductive Excluded where
  | parameter | boundMember | declared | nonnumericOrder | other
  deriving DecidableEq

-- spec: logic.decide.forms
inductive Atom where
  | boolean
  | numeric (kind : Number) (first : Op) (rest : List Op)
  | bits (op : Equality)
  | comparison (type : Nat) (op : Equality)
  | pattern
  | application (signature : Option Signature)
  | universal (binder : RangePlan.Binder)
  | excluded (reason : Excluded)

-- spec: logic.decide.forms
inductive Selection where
  | primitive
  | same (type : Nat)
  | predicate (code : Code)
  | bounded (cut : RangeBound.Cut)

-- spec: logic.decide.forms
structure Context where
  entry : Nat → Bool
  exactLaw : Nat → Bool
  facts : Facts

-- spec: logic.decide.forms
def needsExact : Equality → Bool
  | .identity | .different => false
  | .related | .unrelated => true

-- spec: logic.decide.forms
def select (ctx : Context) : Atom → Option Selection
  | .boolean | .numeric .. | .bits _ | .pattern => some .primitive
  | .comparison t op =>
    if ctx.entry t && (!needsExact op || ctx.exactLaw t) then some (.same t) else none
  | .application sig => (DecisionCall.select ctx.facts sig).toOption.map .predicate
  | .universal binder => (RangePlan.select binder).toOption.map .bounded
  | .excluded _ => none

-- spec: logic.decide.forms
def Applicable (ctx : Context) (a : Atom) (out : Selection) : Prop :=
  match a with
  | .boolean | .numeric .. | .bits _ | .pattern => out = .primitive
  | .comparison t .identity | .comparison t .different =>
    ctx.entry t = true ∧ out = .same t
  | .comparison t .related | .comparison t .unrelated =>
    ctx.entry t = true ∧ ctx.exactLaw t = true ∧ out = .same t
  | .application sig => ∃ s, sig = some s ∧ Available s ctx.facts ∧ out = .predicate s.code
  | .universal binder =>
    ∃ c cut, binder = .nat c ∧ RangeBound.First (RangeBound.flatten c) cut ∧ out = .bounded cut
  | .excluded _ => False

-- spec: logic.decide.forms
theorem selected (ctx : Context) (a : Atom) (out : Selection) :
    select ctx a = some out ↔ Applicable ctx a out := by
  cases a with
  | comparison t op =>
    cases op <;> cases e : ctx.entry t <;> cases x : ctx.exactLaw t <;>
      simp [select,Applicable,e,x,needsExact,eq_comm]
  | application sig =>
    have eq : select ctx (.application sig) = some out ↔
        ∃ k, DecisionCall.select ctx.facts sig = .ok k ∧ out = .predicate k := by
      rw [select]; cases DecisionCall.select ctx.facts sig <;> simp [Except.toOption,eq_comm]
    rw [eq,Applicable]
    constructor
    · rintro ⟨k,ok,rfl⟩
      obtain ⟨s,hs,avail,rfl⟩ := (DecisionCall.selected ..).mp ok
      exact ⟨s,hs,avail,rfl⟩
    · rintro ⟨s,hs,avail,rfl⟩
      exact ⟨s.code,(DecisionCall.selected ..).mpr ⟨s,hs,avail,rfl⟩,rfl⟩
  | universal b =>
    have eq : select ctx (.universal b) = some out ↔
        ∃ cut, RangePlan.select b = .ok cut ∧ out = .bounded cut := by
      rw [select]; cases RangePlan.select b <;> simp [Except.toOption,eq_comm]
    rw [eq,Applicable]
    constructor
    · rintro ⟨cut,ok,rfl⟩
      obtain ⟨c,h,first⟩ := (RangePlan.chosen ..).mp ok
      exact ⟨c,cut,h,first,rfl⟩
    · rintro ⟨c,cut,h,first,rfl⟩
      exact ⟨cut,(RangePlan.chosen ..).mpr ⟨c,h,first⟩,rfl⟩
  | _ => simp [select,Applicable,eq_comm]

-- spec: logic.decide.forms
theorem absent (ctx : Context) (a : Atom) :
    select ctx a = none ↔ ¬ ∃ out, Applicable ctx a out := by
  simp only [← selected]
  cases select ctx a <;> simp

-- spec: logic.decide.forms gen.std.decidable-eq
def scope {A : Type} {rel : A → A → Prop} (entry : Option (DecidableMember.Entry A))
    (exactLaw : Option (PLift (ExactLaws rel))) (facts : Facts) : Context :=
  ⟨fun _ => entry.isSome, fun _ => exactLaw.isSome, facts⟩

-- spec: logic.decide.forms gen.std.decidable-eq
theorem evidence {A : Type} {rel : A → A → Prop} (entry : Option (DecidableMember.Entry A))
    (exactLaw : Option (PLift (ExactLaws rel))) (facts : Facts) (t : Nat) (op : Equality) :
    select (scope entry exactLaw facts) (.comparison t op) = some (.same t) ↔
      (∃ e, entry = some e) ∧ (needsExact op = true → ∃ law, exactLaw = some law) := by
  cases op <;> cases entry <;> cases exactLaw <;> simp [select,scope,needsExact]

-- spec: logic.decide.forms logic.decide.fn
theorem missing_needs (ctx : Context) (s : Signature) (k : Nat) (need : k ∈ s.needs)
    (no : ctx.facts.need k = false) : select ctx (.application (some s)) = none := by
  apply (absent ..).mpr
  rintro ⟨out,t,h,ok,_⟩
  cases h
  have yes := ok.2.1 k need
  rw [no] at yes
  contradiction

end Reference.Validity.DecisionAtom

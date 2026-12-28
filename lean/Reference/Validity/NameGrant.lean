import Reference.Validity.OpeningAccess
import Reference.Validity.StrategyEquation

/-! Resolved identities are global across compilation units. One
callable path and its proof-site permissions are supplied by ordinary
resolution. Only a checked pure body with its totality and evidence
obligations discharged gets a revision and a template. The signature
of a lemma is enough even for a trusted or abstract declaration. -/
namespace Reference.Validity.NameGrant
open OpeningAccess StrategyEquation EquationPattern

-- spec: logic.strategy.names logic.unfold.dependencies
structure Body where
  version : Nat
  arity : Nat
  method : Method arity
  rhs : Pattern arity

-- spec: logic.strategy.names
structure Statement where
  arity : Nat
  result : Conclusion arity
  needs : List (Pattern arity)

-- spec: logic.strategy.names
inductive Subject where
  | nonLogical
  | lemma (permission : Bool) (statement : Statement)
  | definition (target : Target) (checked : Option Body)

-- spec: logic.strategy.names
structure Path where
  location : Nat
  key : Nat
  callable : Bool
  subject : Subject

-- spec: logic.strategy.names logic.unfold.dependencies
inductive Grant where
  | lemma (key : Nat) (statement : Statement)
  | definition (key : Nat) (body : Body)

-- spec: logic.strategy.names
def key : Grant → Nat
  | .lemma id _ | .definition id _ => id

-- spec: logic.strategy.names logic.unfold.dependencies
def dependency : Grant → Option (Nat × Nat)
  | .lemma .. => none
  | .definition id b => some (id,b.version)

-- spec: logic.strategy.names logic.unfold.dependencies
def issue (c : Caller) (p : Path) : Option Grant :=
  if p.callable then
    match p.subject with
    | .lemma false s => some (.lemma p.key s)
    | .definition t (some b) =>
      if permits c t then some (.definition p.key b) else none
    | _ => none
  else none

-- spec: logic.strategy.names logic.unfold.dependencies
def Valid (c : Caller) (p : Path) (u : Grant) :=
  p.callable = true ∧ match p.subject with
    | .lemma perm s => perm = false ∧ u = .lemma p.key s
    | .definition t body => Allowed c t ∧ ∃ b, body = some b ∧ u = .definition p.key b
    | .nonLogical => False

-- spec: logic.strategy.names logic.unfold.dependencies
theorem issued (c : Caller) (p : Path) (u : Grant) : issue c p = some u ↔ Valid c p u := by
  rcases p with ⟨loc,id,callable,subj⟩
  cases callable with
  | false => simp [issue,Valid]
  | true =>
    cases subj with
    | nonLogical => simp [issue,Valid]
    | lemma perm s => cases perm <;> simp [issue,Valid,eq_comm]
    | definition t body =>
      cases body <;> cases h : permits c t <;> simp [issue,Valid,← OpeningAccess.allowed,h] <;> exact eq_comm

-- spec: logic.strategy.names
def admit (c : Caller) (p : Path) : Except Nat Grant :=
  match issue c p with
  | none => .error p.location
  | some u => .ok u

-- spec: logic.strategy.names
theorem accepted (c : Caller) (p : Path) (u : Grant) : admit c p = .ok u ↔ Valid c p u := by
  rw [← issued,admit]
  cases issue c p <;> simp

-- spec: logic.strategy.names
theorem rejected (c : Caller) (p : Path) (loc : Nat) :
    admit c p = .error loc ↔ p.location = loc ∧ ¬ ∃ u, Valid c p u := by
  simp only [admit,← issued]
  cases issue c p <;> simp

-- spec: logic.strategy.names
def stage (c : Caller) : Stage Path Grant Nat :=
  ⟨Valid c,fun p loc => p.location = loc ∧ ¬ ∃ u, Valid c p u,admit c,accepted c,rejected c⟩

-- spec: logic.strategy.names
theorem preserves_key (c : Caller) (p : Path) (u : Grant) (ok : Valid c p u) : key u = p.key := by
  rcases p with ⟨loc,id,a,kind⟩
  cases kind with
  | nonLogical => exact False.elim ok.2
  | lemma => rw [ok.2.2]; rfl
  | definition =>
    obtain ⟨_,_,rfl⟩ := ok.2.2
    rfl

-- spec: logic.strategy.names logic.unfold.dependencies
theorem records (c : Caller) (p : Path) (u : Grant) (ok : Valid c p u) (id v : Nat) :
    dependency u = some (id,v) ↔
      id = p.key ∧ ∃ t b, p.subject = .definition t (some b) ∧
        Allowed c t ∧ b.version = v := by
  rcases p with ⟨loc,i,a,kind⟩
  cases kind with
  | nonLogical => exact False.elim ok.2
  | lemma => rw [ok.2.2]; simp [dependency]
  | definition t b =>
    have yes := ok.2.1
    obtain ⟨body,eq,rfl⟩ := ok.2.2
    change Allowed c t at yes
    subst b
    simp [dependency,yes,and_assoc,eq_comm]

-- spec: logic.strategy.names logic.unfold.dependencies
theorem lemma_only (c : Caller) (loc id : Nat) (s : Statement) :
    issue c ⟨loc,id,true,.lemma false s⟩ = some (.lemma id s) ∧
    dependency (.lemma id s) = none := ⟨rfl,rfl⟩

end Reference.Validity.NameGrant

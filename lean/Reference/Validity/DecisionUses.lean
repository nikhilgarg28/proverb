import Reference.Validity.RecursiveCall

/-! Self-dependencies introduced by decision lookup. Input is the
resolved use tree, including exactly the expansions opened at this site.
A key is either a proposition declaration or identity at a resolved type.
A dependency not mediated by a fully applied decision is a cycle. -/
namespace Reference.Validity.DecisionUses
open StructuralCalls

-- spec: logic.decide.itself
inductive Key where
  | identity (type : Nat)
  | predicate (decl : Nat)
  deriving DecidableEq

-- spec: logic.decide.itself
inductive Role where
  | body | proof
  deriving DecidableEq

-- spec: logic.decide.itself
inductive Uses (n : Nat) where
  | empty
  | decision (key : Key) (call : Call n)
  | dependency (key : Key)
  | opened (expansion : Uses n)
  | join (left right : Uses n)

-- spec: logic.decide.itself
inductive Error where
  | P0326
  deriving DecidableEq

variable {n : Nat}

-- spec: logic.decide.itself
inductive Calls (key : Key) : Uses n → List (Call n) → Prop where
  | empty : Calls key .empty []
  | recursive : Calls key (.decision key call) [call]
  | external : other ≠ key → Calls key (.decision other call) []
  | independent : other ≠ key → Calls key (.dependency other) []
  | opened : Calls key e cs → Calls key (.opened e) cs
  | join : Calls key l cs → Calls key r ds → Calls key (.join l r) (cs ++ ds)

-- spec: logic.decide.itself
def gather (key : Key) : Uses n → Except Error (List (Call n))
  | .empty => .ok []
  | .decision other call => .ok (if other = key then [call] else [])
  | .dependency other => if other = key then .error .P0326 else .ok []
  | .opened e => gather key e
  | .join l r =>
    match gather key l,gather key r with
    | .ok cs,.ok ds => .ok (cs ++ ds)
    | _,_ => .error .P0326

-- spec: logic.decide.itself
theorem gathered (key : Key) (e : Uses n) (out : List (Call n)) :
    gather key e = .ok out ↔ Calls key e out := by
  constructor
  · induction e generalizing out with
    | empty => intro h; cases h; exact .empty
    | decision other call =>
      rw [gather]; split
      · intro h; cases h; subst other; exact .recursive
      · intro h; cases h; exact .external (by assumption)
    | dependency other =>
      rw [gather]; split
      · intro h; contradiction
      · intro h; cases h; exact .independent (by assumption)
    | opened _ ih => exact fun h => .opened (ih _ h)
    | join l r il ir =>
      rw [gather]
      cases left : gather key l <;> cases right : gather key r <;> intro h <;> try contradiction
      cases h
      exact .join (il _ left) (ir _ right)
  · intro h
    induction h <;> simp_all [gather]

-- spec: logic.decide.itself
def Cycle (key : Key) : Uses n → Prop
  | .empty | .decision .. => False
  | .dependency other => other = key
  | .opened e => Cycle key e
  | .join l r => Cycle key l ∨ Cycle key r

-- spec: logic.decide.itself
theorem cycle (key : Key) (e : Uses n) :
    gather key e = .error .P0326 ↔ Cycle key e := by
  induction e with
  | empty | decision => simp [gather,Cycle]
  | dependency other => by_cases h : other = key <;> simp [gather,Cycle,h]
  | opened _ ih => exact ih
  | join l r il ir =>
    rw [gather,Cycle,← il,← ir]
    cases gather key l <;> cases gather key r <;> simp <;> rename_i e <;> cases e <;> simp

-- spec: logic.decide.itself
def stage (key : Key) (n : Nat) : Stage (Uses n) (List (Call n)) Error :=
  ⟨Calls key,fun e _ => Cycle key e,gather key,gathered key,fun e err => by
    cases err; exact cycle key e⟩

-- spec: logic.decide.itself
theorem opening (key : Key) (e : Uses n) :
    gather key (.opened e) = gather key e := rfl

end Reference.Validity.DecisionUses

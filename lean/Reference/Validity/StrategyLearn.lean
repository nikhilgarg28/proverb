import Reference.Validity.StrategySimplify

/-! Each original fact gets its own budget. A policy controls which
earlier results can serve as premises, where the next fact goes in
the new group, and whether a nonempty cycle contributes a fact.
The caller supplies the first unused fact key. -/
namespace Reference.Validity.StrategyLearn
open StrategyGoal StrategySimplify

-- spec: logic.strategy.steps
structure Policy where
  live : Bool
  keepOrder : Bool
  keepCycles : Bool

-- spec: logic.strategy.steps
def context (p : Policy) (base added : List Fact) :=
  if p.live then added ++ base else base

-- spec: logic.strategy.steps logic.strategy.goal
def insert (p : Policy) (added : List Fact) (id : Nat) (f : Fact)
    (r : RewriteBudget.Result) : List Fact :=
  if r.trace.isEmpty || (!p.keepCycles && decide (r.out = f.proposition)) then added
  else if p.keepOrder then added ++ [⟨id,r.out⟩] else ⟨id,r.out⟩ :: added

-- spec: logic.strategy.steps logic.eq.replace
def gather (p : Policy) (engine : Engine) (base : List Fact) (id : Nat)
    (added : List Fact) : List Fact → List Fact
  | [] => added
  | f :: fs =>
    let r := RewriteBudget.run (engine (context p base added)) 20 f.proposition
    gather p engine base (id+1) (insert p added id f r) fs

-- spec: logic.strategy.steps logic.eq.replace
inductive Scan (p : Policy) (engine : Engine) (base : List Fact) :
    Nat → List Fact → List Fact → List Fact → Prop where
  | done : Scan p engine base n added [] added
  | step {f : Fact} : RewriteBudget.Valid (engine (context p base added)) 20 f.proposition r →
      Scan p engine base (n+1) (insert p added n f r) fs out →
      Scan p engine base n added (f :: fs) out

-- spec: logic.strategy.steps logic.eq.replace
theorem scanned (p : Policy) (engine : Engine) (base : List Fact) (id : Nat)
    (added fs out : List Fact) :
    gather p engine base id added fs = out ↔ Scan p engine base id added fs out := by
  constructor
  · rintro rfl
    induction fs generalizing id added with
    | nil => exact .done
    | cons f fs ih => exact .step (RewriteBudget.valid ..) (ih _ _)
  · intro h
    induction h with
    | done => rfl
    | step yes _ ih => rw [gather,(RewriteBudget.exact_run ..).mpr yes]; exact ih

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
def learn (p : Policy) (engine : Engine) (id : Nat) (g : Goal) : Goal :=
  ⟨g.proposition,gather p engine g.facts id [] g.facts ++ g.facts⟩

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
def Valid (p : Policy) (engine : Engine) (id : Nat) (g out : Goal) :=
  out.proposition = g.proposition ∧ ∃ added, Scan p engine g.facts id [] g.facts added ∧
    out.facts = added ++ g.facts

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
theorem learned (p : Policy) (engine : Engine) (id : Nat) (g out : Goal) :
    learn p engine id g = out ↔ Valid p engine id g out := by
  cases out
  simp [learn,Valid,← scanned,eq_comm]

-- spec: logic.strategy.steps logic.eq.replace
def stage (p : Policy) (engine : Engine) (id : Nat) : Stage Goal Goal Empty :=
  ⟨Valid p engine id,fun _ _ => False,fun g => .ok (learn p engine id g),
    fun g out => by simp only [Except.ok.injEq,learned],fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.strategy.goal
theorem retained (p : Policy) (engine : Engine) (id : Nat) (g out : Goal)
    (ok : Valid p engine id g out) : out.proposition = g.proposition ∧ g.facts <:+ out.facts := by
  obtain ⟨same,added,_,eq⟩ := ok
  exact ⟨same,added,eq.symm⟩

-- spec: logic.strategy.steps
theorem unchanged (p : Policy) (engine : Engine) (id : Nat) (g : Goal)
    (no : ∀ f ∈ g.facts, ∀ t ∈ StrategyFind.order f.proposition, engine g.facts t = none) :
    learn p engine id g = g := by
  have go (fs : List Fact) (n : Nat) (sub : ∀ f ∈ fs, f ∈ g.facts) :
      gather p engine g.facts n [] fs = [] := by
    induction fs generalizing n with
    | nil => rfl
    | cons f fs ih =>
      have ctx : context p g.facts [] = g.facts := by simp [context]
      rw [gather,ctx,(RewriteBudget.idle _ 19 _).mpr (no f (sub f (.head _)))]
      exact ih _ (fun a h => sub a (.tail _ h))
  rw [learn,go _ _ (fun _ h => h)]
  rfl

end Reference.Validity.StrategyLearn

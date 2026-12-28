import Reference.Validity.StrategySwap

/-! Fact equations are oriented as written. A goal substitution uses
the original facts, newest first. A rewritten fact is a separate value,
added only by have. Its fresh identity is supplied by the caller. -/
namespace Reference.Validity.StrategyFacts
open StrategyTerm StrategyGoal StrategySwap

-- spec: logic.strategy.steps logic.eq.replace
def equation (f : Fact) : Option Equation :=
  match f.proposition with
  | .pair .same a b => some ⟨a,b⟩
  | _ => none

-- spec: logic.strategy.steps logic.eq.replace
theorem extracted (f : Fact) (e : Equation) :
    equation f = some e ↔ f.proposition = .pair .same e.left e.right := by
  rcases e with ⟨a,b⟩
  unfold equation
  cases f.proposition with
  | pair op => cases op <;> simp
  | _ => simp

-- spec: logic.strategy.steps logic.eq.replace
theorem no_equation (f : Fact) :
    equation f = none ↔ ¬ ∃ a b, f.proposition = .pair .same a b := by
  constructor
  · rintro no ⟨a,b,h⟩
    have eq := (extracted f ⟨a,b⟩).mpr h
    rw [no] at eq; contradiction
  · intro h
    cases e : equation f with
    | none => rfl
    | some x => exact False.elim (h ⟨_,_,(extracted ..).mp e⟩)

-- spec: logic.strategy.steps logic.eq.replace
def withEq (id : Nat) (e : Equation) (f : Fact) : Fact :=
  ⟨id,replace e f.proposition⟩

-- spec: logic.strategy.steps logic.eq.replace
def add (g : Goal) (f : Fact) : Goal := ⟨g.proposition,f :: g.facts⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem with_iff (id : Nat) (e : Equation) (f out : Fact) :
    withEq id e f = out ↔ out.id = id ∧ Every e f.proposition out.proposition := by
  cases out; simp [withEq,← replaced,eq_comm]

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
theorem added (g : Goal) (f : Fact) (out : Goal) :
    add g f = out ↔ out.proposition = g.proposition ∧ out.facts = f :: g.facts := by
  cases out; simp [add,eq_comm]

-- spec: logic.strategy.steps logic.eq.replace
def useFact (g : Goal) (f : Fact) : Goal :=
  match equation f with
  | some e => swap e g
  | none => g

-- spec: logic.strategy.steps logic.eq.replace
inductive Step (g : Goal) (f : Fact) : Goal → Prop where
  | skip : (¬ ∃ a b, f.proposition = .pair .same a b) → Step g f g
  | use : f.proposition = .pair .same a b → Every ⟨a,b⟩ g.proposition t → Step g f ⟨t,g.facts⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem used (g : Goal) (f : Fact) (out : Goal) :
    useFact g f = out ↔ Step g f out := by
  constructor
  · rintro rfl
    unfold useFact
    cases h : equation f with
    | none => exact .skip ((no_equation ..).mp h)
    | some e => cases e; exact .use ((extracted ..).mp h) ((replaced ..).mp rfl)
  · intro h
    cases h with
    | skip no => rw [useFact,(no_equation ..).mpr no]
    | @use a b t yes all =>
      rw [useFact,(extracted f ⟨a,b⟩).mpr yes]
      exact (swapped ..).mpr ⟨all,rfl⟩

-- spec: logic.strategy.steps logic.eq.replace
inductive Along : Goal → List Fact → Goal → Prop where
  | done : Along g [] g
  | next : Step g f u → Along u fs v → Along g (f :: fs) v

-- spec: logic.strategy.steps logic.eq.replace
theorem along (g : Goal) (fs : List Fact) (out : Goal) :
    fs.foldl useFact g = out ↔ Along g fs out := by
  constructor
  · rintro rfl
    induction fs generalizing g with
    | nil => exact .done
    | cons f fs ih => exact .next ((used ..).mp rfl) (ih _)
  · intro h
    induction h with
    | done => rfl
    | next step _ ih => rw [List.foldl_cons,(used ..).mpr step,ih]

-- spec: logic.strategy.steps logic.eq.replace
def substitute (g : Goal) : Goal := g.facts.foldl useFact g

-- spec: logic.strategy.steps logic.eq.replace
def stage : Stage Goal Goal Empty :=
  ⟨fun g => Along g g.facts,fun _ _ => False,fun g => .ok (substitute g),
    fun g out => by simp only [Except.ok.injEq,substitute,along],fun _ e => nomatch e⟩

-- spec: logic.strategy.steps logic.eq.replace logic.strategy.goal
theorem preserved (g : Goal) : (substitute g).facts = g.facts := by
  have stable (fs : List Fact) (u v : Goal) (h : Along u fs v) : v.facts = u.facts := by
    induction h with
    | done => rfl
    | next s _ ih => rw [ih]; cases s <;> rfl
  exact stable _ _ _ ((along g g.facts _).mp rfl)

-- spec: logic.strategy.steps logic.eq.replace
theorem carried (m : Meaning) (id : Nat) (e : Equation) (f : Fact)
    (law : m.equal e.left e.right) (h : m.holds f.proposition) :
    m.holds (withEq id e f).proposition :=
  (m.proposition _ _ (sound m e law _ _ ((replaced ..).mp rfl))).mp h

-- spec: logic.strategy.steps logic.eq.replace
theorem proof (m : Meaning) (g : Goal) (known : ∀ f ∈ g.facts, m.holds f.proposition)
    (after : m.holds (substitute g).proposition) : m.holds g.proposition := by
  have go (fs : List Fact) (u v : Goal) (h : Along u fs v)
      (facts : ∀ f ∈ fs, m.holds f.proposition) (ok : m.holds v.proposition) :
      m.holds u.proposition := by
    induction h with
    | done => exact ok
    | @next u f _ _ _ step _ ih =>
      have middle := ih (fun x mem => facts x (.tail _ mem)) ok
      have fact := facts f (.head _)
      cases step with
      | skip => exact middle
      | use eq all =>
        rw [eq] at fact
        exact (m.proposition _ _ (sound m _ (m.identity _ _ fact) _ _ all)).mpr middle
  exact go g.facts g _ ((along ..).mp rfl) known after

end Reference.Validity.StrategyFacts

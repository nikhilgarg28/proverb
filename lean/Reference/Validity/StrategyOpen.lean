import Reference.Validity.StrategySwap
import Reference.Validity.EquationLaw

/-! Each entry in the names list supplies a lookup on resolved subterms.
Selection visits the current goal. One substitution then replaces all
occurrences of the chosen left side. Later names see that new goal. -/
namespace Reference.Validity.StrategyOpen
open StrategyTerm StrategySwap StrategyGoal StrategyFind

-- spec: logic.strategy.steps logic.eq.replace
abbrev Lookup := Source → Option Equation

-- spec: logic.strategy.steps logic.eq.replace
def applyName (f : Lookup) (t : Source) : Source :=
  match seek f t with
  | none => t
  | some e => replace e t

-- spec: logic.strategy.steps logic.eq.replace
inductive Once (f : Lookup) (t : Source) : Source → Prop where
  | absent : (∀ u ∈ order t, f u = none) → Once f t t
  | rewrite : First f (order t) (some e) → Every e t u → Once f t u

-- spec: logic.strategy.steps logic.eq.replace
theorem once (f : Lookup) (t u : Source) : applyName f t = u ↔ Once f t u := by
  constructor
  · rintro rfl
    unfold applyName
    split
    · exact .absent ((none_iff ..).mp ‹_›)
    · exact .rewrite ((found ..).mp ‹_›) ((replaced ..).mp rfl)
  · intro h
    cases h with
    | absent no => rw [applyName,(none_iff ..).mpr no]
    | rewrite picked changed =>
      rw [applyName,(found ..).mpr picked]
      exact (replaced ..).mpr changed

-- spec: logic.strategy.steps logic.eq.replace
def run (t : Source) : List Lookup → Source
  | [] => t
  | f :: fs => run (applyName f t) fs

-- spec: logic.strategy.steps logic.eq.replace
inductive Sequence : Source → List Lookup → Source → Prop where
  | done : Sequence t [] t
  | step : Once f t u → Sequence u fs v → Sequence t (f :: fs) v

-- spec: logic.strategy.steps logic.eq.replace
theorem ordered (t : Source) (fs : List Lookup) (u : Source) :
    run t fs = u ↔ Sequence t fs u := by
  constructor
  · rintro rfl
    induction fs generalizing t with
    | nil => exact .done
    | cons f fs ih => exact .step ((once ..).mp rfl) (ih _)
  · intro h
    induction h with
    | done => rfl
    | step first _ ih => rw [run,(once ..).mpr first,ih]

-- spec: logic.strategy.steps logic.eq.replace
def openNames (fs : List Lookup) (g : Goal) : Goal :=
  {g with proposition := run g.proposition fs}

-- spec: logic.strategy.steps logic.eq.replace
theorem opened (fs : List Lookup) (g out : Goal) :
    openNames fs g = out ↔ Sequence g.proposition fs out.proposition ∧ g.facts = out.facts := by
  cases out; simp [openNames,← ordered]

-- spec: logic.strategy.steps logic.eq.replace
def stage (fs : List Lookup) : Stage Goal Goal Empty :=
  ⟨fun g out => Sequence g.proposition fs out.proposition ∧ g.facts = out.facts,
    fun _ _ => False,fun g => .ok (openNames fs g),
    fun g out => by simp only [Except.ok.injEq,opened],fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.eq.replace
def Lawful (m : Meaning) (f : Lookup) :=
  ∀ t e, f t = some e → e.left = t ∧ m.equal e.left e.right

-- spec: logic.strategy.steps logic.eq.replace
theorem preserves (m : Meaning) (f : Lookup) (valid : Lawful m f)
    (t u : Source) (ok : Once f t u) : m.holds t ↔ m.holds u := by
  cases ok with
  | absent => exact Iff.rfl
  | rewrite first all =>
    obtain ⟨a,_,yes⟩ := origin _ _ _ ((found ..).mpr first)
    exact m.proposition _ _ (sound m _ (valid a _ yes).2 _ _ all)

-- spec: logic.strategy.steps logic.eq.replace
theorem proof (m : Meaning) (g : Goal) (fs : List Lookup)
    (valid : ∀ f ∈ fs, Lawful m f) (after : m.holds (openNames fs g).proposition) :
    m.holds g.proposition := by
  change m.holds (run g.proposition fs) at after
  generalize g.proposition = t at *
  induction fs generalizing t with
  | nil => exact after
  | cons f fs ih =>
    apply (preserves m f (valid f (.head _)) t _ ((once ..).mp rfl)).mpr
    exact ih (fun x h => valid x (.tail _ h)) _ after

/-- A source occurrence supplies a resolved tree to the equation
matcher. Its answer is read back in the same hygienic context. -/
-- spec: logic.strategy.steps logic.strategy.equation
structure Presentation where
  encode : Source → EquationPattern.Expr
  readBack : EquationPattern.Expr → Option Source
  inverse : ∀ e t, readBack e = some t ↔ encode t = e

-- spec: logic.strategy.steps logic.strategy.equation
def lookup {n : Nat} (p : Presentation) (g : StrategyEquation.Context n)
    (name : StrategyEquation.Name n) : Lookup :=
  fun t => (StrategyEquation.equation g name (p.encode t)).bind fun e =>
    (p.readBack e.right).map (fun u => ⟨t,u⟩)

-- spec: logic.strategy.steps logic.strategy.equation
theorem offered {n : Nat} (p : Presentation) (g : StrategyEquation.Context n)
    (name : StrategyEquation.Name n) (t : Source) (e : Equation) :
    lookup p g name t = some e ↔
      ∃ answer, StrategyEquation.Gives g name (p.encode t) answer ∧
        ∃ u, p.encode u = answer.right ∧ e = ⟨t,u⟩ := by
  simp only [lookup,Option.bind_eq_some_iff,Option.map_eq_some_iff,p.inverse,StrategyEquation.gives]
  simp only [eq_comm]

-- spec: logic.strategy.steps logic.strategy.equation logic.eq.replace
theorem named {n : Nat} {V : Type} (p : Presentation) (g : StrategyEquation.Context n)
    (name : StrategyEquation.Name n) (m : Meaning) (v : EquationLaw.Meaning V)
    (compatible : ∀ a b, v.eval (p.encode a) = v.eval (p.encode b) → m.equal a b)
    (valid : EquationLaw.Valid v g name) (checks : ∀ x, g.check x = true → v.holds x) :
    Lawful m (lookup p g name) := by
  intro t e h
  obtain ⟨answer,yes,u,rhs,rfl⟩ := (offered ..).mp h
  obtain ⟨eq,law⟩ := EquationLaw.sound v g name valid checks _ _ ((StrategyEquation.gives ..).mpr yes)
  rw [eq,← rhs] at law
  exact ⟨rfl,compatible _ _ law⟩

end Reference.Validity.StrategyOpen

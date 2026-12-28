import Reference.Validity.BranchGoals
import Reference.Validity.StrategyOpen

/-! Consume a decision supplied by the facts of the current goal.
The separate fact judgment determines which tests it settles. This
step only uses that information on booleans. -/
namespace Reference.Validity.StrategyDecided
open StrategyGoal StrategyTerm StrategySwap StrategyOpen BranchGoals

-- spec: logic.strategy.steps
abbrev Answers := Source → Option Bool

-- spec: logic.strategy.steps logic.if
def literal (s : Site) (b : Bool) : Source := .leaf (.name (.constructor (s.key b)))

-- spec: logic.strategy.steps
def decided (s : Site) (facts : Answers) (c : Source) : Option Equation :=
  if s.isBool c then (facts c).map (fun b => ⟨c,literal s b⟩) else none

-- spec: logic.strategy.steps
def Gives (s : Site) (facts : Answers) (c : Source) (e : Equation) : Prop :=
  s.isBool c = true ∧ ∃ b, facts c = some b ∧ e = ⟨c,literal s b⟩

-- spec: logic.strategy.steps
theorem given (s : Site) (facts : Answers) (c : Source) (e : Equation) :
    decided s facts c = some e ↔ Gives s facts c e := by
  cases ht : s.isBool c <;> cases h : facts c <;> simp [decided,Gives,ht,h,eq_comm]

-- spec: logic.strategy.steps
theorem missing (s : Site) (facts : Answers) (c : Source) :
    decided s facts c = none ↔ s.isBool c = false ∨ facts c = none := by
  cases ht : s.isBool c <;> cases h : facts c <;> simp [decided,ht,h]

-- spec: logic.strategy.steps
def stage (s : Site) (facts : Answers) : Stage Source (Option Equation) Empty :=
  ⟨fun c out => match out with
    | some e => Gives s facts c e
    | none => s.isBool c = false ∨ facts c = none,
    fun _ _ => False,fun c => .ok (decided s facts c),
    fun c out => by cases out <;> simp only [Except.ok.injEq,given,missing],
    fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.if
theorem same_sign (s : Site) (c : Source) (b : Bool) :
    sign s c b = .pair .same c (literal s b) := rfl

-- spec: logic.strategy.steps
def Correct {s : Site} (m : Model s) (answers : Answers) :=
  ∀ c b, s.isBool c = true → answers c = some b → m.value c = b

-- spec: logic.strategy.steps logic.if
theorem equation {s : Site} (m : Model s) (answers : Answers) (ok : Correct m answers) :
    Lawful m.toMeaning (decided s answers) := by
  intro t e h
  obtain ⟨typed,b,eq,rfl⟩ := (given ..).mp h
  exact ⟨rfl,m.identity _ _ ((m.signed t b (m.typed _ typed)).mpr (ok _ _ typed eq))⟩

-- spec: logic.strategy.steps logic.eq.replace
theorem swapped {s : Site} (m : Model s) (answers : Answers) (ok : Correct m answers)
    (c : Source) (e : Equation) (h : decided s answers c = some e) (g : Goal)
    (proof : m.holds (swap e g).proposition) : m.holds g.proposition :=
  StrategySwap.proof m.toMeaning e (equation m answers ok _ _ h).2 g proof

-- spec: logic.strategy.steps
def conditional (s : Site) (answers : Answers) : Lookup
  | .fork .ifThen c x y =>
    if s.isBool c then (answers c).map (fun b =>
      ⟨.fork .ifThen c x y,if b then x else y⟩) else none
  | _ => none

-- spec: logic.strategy.steps
theorem chooses (s : Site) (answers : Answers) (t : Source) (e : Equation) :
    conditional s answers t = some e ↔
      ∃ c x y b, t = .fork .ifThen c x y ∧
        decided s answers c = some ⟨c,literal s b⟩ ∧ e = ⟨t,if b then x else y⟩ := by
  have literal_inj (a b : Bool) : literal s a = literal s b ↔ a = b := by
    cases a <;> cases b <;> simp [literal,s.distinct,Ne.symm s.distinct]
  cases t with
  | fork k c x y =>
    cases k with
    | ifThen =>
      cases r : answers c with
      | none => simp [conditional,decided,and_assoc,r]
      | some b =>
        cases b <;> cases h : s.isBool c <;>
          simp [conditional,decided,and_assoc,h,r,literal_inj] <;> exact eq_comm
    | matchList => simp [conditional]
  | _ => simp [conditional]

-- spec: logic.strategy.steps logic.if
theorem reduction {s : Site} (m : Model s) (answers : Answers) (ok : Correct m answers) :
    Lawful m.toMeaning (conditional s answers) := by
  intro t e h
  cases t with
  | fork k c x y =>
    cases k with
    | ifThen =>
      cases typed : s.isBool c <;> cases eq : answers c <;>
        simp [conditional,typed,eq] at h
      subst e
      exact ⟨rfl,by simpa only [ok _ _ typed eq] using m.branch c x y (m.typed c typed)⟩
    | matchList => contradiction
  | _ => contradiction

end Reference.Validity.StrategyDecided

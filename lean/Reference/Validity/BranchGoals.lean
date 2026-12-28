import Reference.Validity.BranchReduce
import Reference.Validity.SplitOrder
import Reference.Validity.LogicalIf

/-! Both explicit and automatic splits use one pair of branch goals.
Ordinary typing supplies the test for a boolean term, the resolved
constructor keys and a fresh key for the new fact. -/
namespace Reference.Validity.BranchGoals
open StrategyTerm StrategyGoal BranchReduce

-- spec: logic.strategy.steps
structure Site where
  isBool : Source → Bool
  key : Bool → Nat
  distinct : key true ≠ key false
  fresh : Nat

-- spec: logic.strategy.steps logic.if
def sign (s : Site) (c : Source) (b : Bool) : Source :=
  .pair .same c (.leaf (.name (.constructor (s.key b))))

-- spec: logic.strategy.steps logic.if
def branch (s : Site) (g : Goal) (c : Source) (b : Bool) : Goal :=
  ⟨takeSide c b g.proposition,⟨s.fresh,sign s c b⟩ :: g.facts⟩

-- spec: logic.strategy.steps logic.if
def Side (s : Site) (g : Goal) (c : Source) (b : Bool) (out : Goal) : Prop :=
  Reduced c b g.proposition out.proposition ∧
    out.facts = ⟨s.fresh,.pair .same c (.leaf (.name (.constructor (s.key b))))⟩ :: g.facts

-- spec: logic.strategy.steps logic.if
theorem formed (s : Site) (g : Goal) (c : Source) (b : Bool) (out : Goal) :
    branch s g c b = out ↔ Side s g c b out := by
  cases out; simp [branch,Side,sign,← reduced,eq_comm]

-- spec: logic.strategy.steps logic.if
theorem opposite (s : Site) (c : Source) : sign s c true ≠ sign s c false := by
  simp [sign,s.distinct]

-- spec: logic.strategy.steps
inductive How where
  | explicit (c : Source)
  | auto

-- spec: logic.strategy.steps
def condition (g : Goal) : How → Option Source
  | .explicit c => some c
  | .auto => SplitOrder.pick g.proposition

-- spec: logic.strategy.steps
def Chosen (g : Goal) (c : Source) : How → Prop
  | .explicit d => d = c
  | .auto => ∃ rest, SplitOrder.priority g.proposition = c :: rest

-- spec: logic.strategy.steps
theorem chosen (g : Goal) (c : Source) (how : How) :
    condition g how = some c ↔ Chosen g c how := by
  cases how <;> simp [condition,Chosen,SplitOrder.found]

-- spec: logic.strategy.steps
structure Pair where
  test : Source
  yes : Goal
  no : Goal

-- spec: logic.strategy.steps
def plan (s : Site) (g : Goal) (how : How) : Option Pair :=
  (condition g how).bind fun c =>
  if s.isBool c then some ⟨c,branch s g c true,branch s g c false⟩ else none

-- spec: logic.strategy.steps
def Valid (s : Site) (g : Goal) (how : How) (out : Pair) : Prop :=
  Chosen g out.test how ∧ s.isBool out.test = true ∧
    Side s g out.test true out.yes ∧ Side s g out.test false out.no

-- spec: logic.strategy.steps
theorem planned (s : Site) (g : Goal) (how : How) (out : Pair) :
    plan s g how = some out ↔ Valid s g how out := by
  simp only [plan,Option.bind_eq_some_iff,chosen]
  constructor
  · rintro ⟨c,h,eq⟩
    split at eq
    · cases eq
      exact ⟨h,‹_›,(formed ..).mp rfl,(formed ..).mp rfl⟩
    · contradiction
  · rcases out with ⟨c,y,n⟩
    intro h
    obtain ⟨choice,typed,yes,no⟩ := h
    change s.isBool c = true at typed
    exact ⟨c,choice,by rw [ite_eq_left typed,(formed ..).mpr yes,(formed ..).mpr no]⟩

-- spec: logic.strategy.steps
theorem missing (s : Site) (g : Goal) (how : How) :
    plan s g how = none ↔ ¬ ∃ c, Chosen g c how ∧ s.isBool c = true := by
  simp only [← chosen,plan]
  cases condition g how with
  | none => simp
  | some c => cases h : s.isBool c <;> simp [h]

-- spec: logic.strategy.steps
def stage (s : Site) (how : How) : Stage Goal (Option Pair) Empty :=
  ⟨fun g out => match out with
    | some p => Valid s g how p
    | none => ¬ ∃ c, Chosen g c how ∧ s.isBool c = true,
    fun _ _ => False,fun g => .ok (plan s g how),
    fun g out => by cases out <;> simp only [Except.ok.injEq,planned,missing],
    fun _ err => nomatch err⟩

-- spec: logic.strategy.steps
theorem explicit (s : Site) (g : Goal) (c : Source)
    (chosenTest : SplitOrder.pick g.proposition = some c) :
    plan s g .auto = plan s g (.explicit c) := by simp [plan,condition,chosenTest]

-- spec: logic.strategy.steps
structure Model (s : Site) extends Semantics where
  typed : ∀ c, s.isBool c = true → boolean c
  signed : ∀ c b, boolean c → (holds (sign s c b) ↔ value c = b)

-- spec: logic.strategy.steps
def Proves {s : Site} (m : Model s) (g : Goal) :=
  (∀ f ∈ g.facts, m.holds f.proposition) → m.holds g.proposition

-- spec: logic.strategy.steps
theorem both {s : Site} (m : Model s) (g : Goal) (how : How) (p : Pair)
    (ok : plan s g how = some p) (yes : Proves m p.yes) (no : Proves m p.no) :
    Proves m g := by
  obtain ⟨_,typed,l,r⟩ := (planned ..).mp ok
  have selected : Proves m (branch s g p.test (m.value p.test)) := by
    cases m.value p.test with
    | true => rw [(formed ..).mpr l]; exact yes
    | false => rw [(formed ..).mpr r]; exact no
  intro facts
  have isBool := m.typed _ typed
  apply (truth m.toSemantics p.test isBool g.proposition).mp
  apply selected
  intro f mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact (m.signed _ _ isBool).mpr rfl
  · exact facts f old

-- spec: logic.strategy.steps logic.if logic.decide.facts
theorem guard {s : Site} (m : Model s) (c : Source) (typed : s.isBool c = true)
    (model : DecisionFact.Interpretation) (g : DecisionFact.Guard) (b : Bool)
    (represents : m.value c = DecisionFact.value model g) :
    m.holds (sign s c b) ↔ (LogicalIf.context g b).holds model :=
  (m.signed c b (m.typed c typed)).trans (by rw [LogicalIf.correct,represents])

-- spec: logic.strategy.steps logic.decide.facts
theorem decision {s : Site} (m : Model s) (c : Source) (typed : s.isBool c = true)
    (p : Prop) (d : DecisionFact.Decision p) (represents : m.value c = d.result) (b : Bool) :
    m.holds (sign s c b) ↔ (DecisionFact.Fact.mk p b).holds :=
  (m.signed c b (m.typed c typed)).trans (by rw [represents]; exact DecisionFact.both d.correct b)

end Reference.Validity.BranchGoals

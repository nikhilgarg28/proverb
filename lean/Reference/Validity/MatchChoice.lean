import Reference.Validity.MatchLinear

/-! Only the first matching, successful alternative gets to commit.
The input records tested constructors and shared guard outcomes. -/
namespace Reference.Validity.MatchChoice
open MatchMove MatchPlan

-- spec: values.match.move
structure Test where
  pattern : Pattern
  matchesTag : Bool
  passes : Bool

-- spec: values.match.move
def Wins (t : Test) := t.matchesTag = true ∧ t.passes = true

-- spec: values.match.move
inductive First : List Test → Pattern → Prop where
  | here : Wins t → First (t::ts) t.pattern
  | later : ¬ Wins t → First ts a → First (t::ts) a

-- spec: values.match.move
def pick : List Test → Option Pattern
  | [] => none
  | t::ts => if t.matchesTag && t.passes then some t.pattern else pick ts

-- spec: values.match.move
theorem first (xs : List Test) (a : Pattern) : pick xs = some a ↔ First xs a := by
  constructor
  · induction xs with
    | nil => simp [pick]
    | cons t ts ih =>
      rw [pick]
      split
      · next yes => intro h; cases h; exact .here (Bool.and_eq_true_iff.mp yes)
      · next no => exact fun h => .later (mt Bool.and_eq_true_iff.mpr no) (ih h)
  · intro h
    induction h with
    | here ok => simp [pick,ok.1,ok.2]
    | later bad _ ih => rw [pick,ite_eq_right (mt Bool.and_eq_true_iff.mp bad),ih]

-- spec: values.match.move
def choose (r : Reading) (o : Origin) (xs : List Test) : Except Unit Out :=
  match pick xs with
  | none => .error ()
  | some a => commit r o (xs.map Test.pattern) a

-- spec: values.match.move
theorem chosen (r : Reading) (o : Origin) (xs : List Test) (out : Out) :
    choose r o xs = .ok out ↔
      ∃ a, First xs a ∧ Action r o (xs.map Test.pattern) a out := by
  simp only [choose,← first,← committed]
  cases pick xs <;> simp

-- spec: values.match.move
def stage (r : Reading) (o : Origin) : Stage (List Test) Out Unit :=
  Stage.ofDecision (choose r o)
    (fun xs out => ∃ a, First xs a ∧ Action r o (xs.map Test.pattern) a out)
    (chosen r o)

-- spec: values.match.move
theorem failed_guard (r : Reading) (o : Origin) (xs : List Test) (a b : Pattern)
    (won : First xs b) :
    choose r o (⟨a,true,false⟩::xs) = commit r o (a::xs.map Test.pattern) b := by
  simp [choose,pick,(first xs b).mpr won]

end Reference.Validity.MatchChoice

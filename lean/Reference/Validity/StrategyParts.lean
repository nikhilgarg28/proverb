import Reference.Validity.BranchGoals

/-! The strategy combinators consume the exact results of their
sub-strategies. A continuation can see the goal. The ambient typing
context also gains a local for a universal binder. -/
namespace Reference.Validity.StrategyParts
open StrategyTerm StrategyGoal BranchGoals

-- spec: logic.strategy.steps
structure Frame where
  goal : Goal
  locals : List (Nat × Source)

-- spec: logic.strategy.steps
def extend (s : Site) (f : Frame) (x : Option Nat) (a p : Source) : Frame :=
  match x with
  | some i => ⟨⟨p,f.goal.facts⟩,(i,a) :: f.locals⟩
  | none => ⟨⟨p,⟨s.fresh,a⟩ :: f.goal.facts⟩,f.locals⟩

-- spec: logic.strategy.steps
inductive Extended (s : Site) (f : Frame) : Option Nat → Source → Source → Frame → Prop where
  | variable : Extended s f (some i) a p ⟨⟨p,f.goal.facts⟩,(i,a) :: f.locals⟩
  | premise : Extended s f none a p ⟨⟨p,⟨s.fresh,a⟩ :: f.goal.facts⟩,f.locals⟩

-- spec: logic.strategy.steps
theorem extended (s : Site) (f : Frame) (x : Option Nat) (a p : Source) (u : Frame) :
    extend s f x a p = u ↔ Extended s f x a p u := by
  constructor
  · rintro rfl; cases x with
    | some => exact .variable
    | none => exact .premise
  · intro h; cases h <;> rfl

-- spec: logic.strategy.steps
def focus (f : Frame) (t : Source) : Frame := ⟨⟨t,f.goal.facts⟩,f.locals⟩

-- spec: logic.strategy.steps
abbrev Try (P : Type) := Frame → Option P

-- spec: logic.strategy.steps
inductive Step (P : Type) where
  | byCases (how : How) (yes no : Try P)
  | both (left right : Try P)
  | intro (rest : Try P)

-- spec: logic.strategy.steps
inductive Proof (P : Type) where
  | branches (c : Source) (yes no : P)
  | halves (left right : P)
  | intro (x : Option Nat) (body : P)

variable {P : Type}

-- spec: logic.strategy.steps
def together (a : Option P) (b : Unit → Option P) (make : P → P → Proof P) : Option (Proof P) :=
  a.bind fun x => (b ()).map (make x)

-- spec: logic.strategy.steps
theorem joined (a : Option P) (b : Unit → Option P) (make : P → P → Proof P) (q : Proof P) :
    together a b make = some q ↔ ∃ x y, a = some x ∧ b () = some y ∧ q = make x y := by
  cases a <;> cases h : b () <;> simp [together,h,eq_comm]

-- spec: logic.strategy.steps
def run (s : Site) (f : Frame) : Step P → Option (Proof P)
  | .byCases how yes no =>
    (plan s f.goal how).bind fun p =>
      together (yes ⟨p.yes,f.locals⟩) (fun _ => no ⟨p.no,f.locals⟩) (.branches p.test)
  | .both l r =>
    match f.goal.proposition with
    | .pair .both a b => together (l (focus f a)) (fun _ => r (focus f b)) .halves
    | _ => none
  | .intro rest =>
    match f.goal.proposition with
    | .pair (.bind x) a p => (rest (extend s f x a p)).map (.intro x)
    | _ => none

-- spec: logic.strategy.steps
def Gives (s : Site) (f : Frame) (step : Step P) (proof : Proof P) : Prop :=
  match step with
  | .byCases how yes no =>
    ∃ p, Valid s f.goal how p ∧ ∃ x y, yes ⟨p.yes,f.locals⟩ = some x ∧
      no ⟨p.no,f.locals⟩ = some y ∧ proof = .branches p.test x y
  | .both l r =>
    ∃ a b, f.goal.proposition = .pair .both a b ∧
      ∃ x y, l (focus f a) = some x ∧ r (focus f b) = some y ∧ proof = .halves x y
  | .intro rest =>
    ∃ x a p, f.goal.proposition = .pair (.bind x) a p ∧
      ∃ u, Extended s f x a p u ∧ ∃ v, rest u = some v ∧ proof = .intro x v

-- spec: logic.strategy.steps
theorem returns (s : Site) (f : Frame) (step : Step P) (q : Proof P) :
    run s f step = some q ↔ Gives s f step q := by
  cases step with
  | byCases => simp only [run,Gives,Option.bind_eq_some_iff,planned,joined]
  | both =>
    simp only [run,Gives]
    cases f.goal.proposition with
    | pair op => cases op <;> simp [joined,and_assoc]
    | _ => simp
  | intro =>
    simp only [run,Gives,← extended]
    cases f.goal.proposition with
    | pair op => cases op <;> simp [Option.map_eq_some_iff,and_assoc] <;> simp only [eq_comm]
    | _ => simp

-- spec: logic.strategy.steps
theorem failed (s : Site) (f : Frame) (step : Step P) :
    run s f step = none ↔ ¬ ∃ q, Gives s f step q := by
  simp only [← returns]
  cases run s f step <;> simp

-- spec: logic.strategy.steps
def stage (s : Site) (step : Step P) : Stage Frame (Option (Proof P)) Empty :=
  ⟨fun f out => match out with
    | some q => Gives s f step q
    | none => ¬ ∃ q, Gives s f step q,
    fun _ _ => False,fun f => .ok (run s f step),
    fun f out => by cases out <;> simp only [Except.ok.injEq,returns,failed],
    fun _ err => nomatch err⟩

end Reference.Validity.StrategyParts

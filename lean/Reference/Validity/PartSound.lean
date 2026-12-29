import Reference.Validity.StrategyParts

/-! Correct continuations carry the logical proof obligation back to
the input. The semantics ranges over assignments to local variables.
A universal introduction ranges over every extension at the domain.
Old facts survive extension because the binder is fresh for them. -/
namespace Reference.Validity.PartSound
open StrategyParts StrategyGoal StrategyTerm
variable {s : BranchGoals.Site} {W P : Type}

-- spec: logic.strategy.steps
structure Interpretation (s : BranchGoals.Site) (W : Type) where
  model : W → BranchGoals.Model s
  hasType : W → Nat → Source → Prop
  extendAt : W → Nat → Source → W → Prop
  bound : ∀ w i a v, extendAt w i a v → hasType v i a
  conjunction : ∀ w p q, (model w).holds (.pair .both p q) ↔
    (model w).holds p ∧ (model w).holds q
  implication : ∀ w p q, (model w).holds (.pair (.bind none) p q) ↔
    ((model w).holds p → (model w).holds q)
  universal : ∀ w i a p, (model w).holds (.pair (.bind (some i)) a p) ↔
    ∀ v, extendAt w i a v → (model v).holds p

variable (m : Interpretation s W)

-- spec: logic.strategy.steps
def Locals (w : W) (f : Frame) :=
  ∀ x ∈ f.locals, m.hasType w x.1 x.2

-- spec: logic.strategy.steps
def Facts (w : W) (f : Frame) :=
  ∀ x ∈ f.goal.facts, (m.model w).holds x.proposition

-- spec: logic.strategy.steps
def Fresh (f : Frame) :=
  ∀ i a p, f.goal.proposition = .pair (.bind (some i)) a p →
    ∀ w v, m.extendAt w i a v → Locals m w f → Facts m w f → Locals m v f ∧ Facts m v f

-- spec: logic.strategy.steps
def Proves (f : Frame) :=
  ∀ w, Locals m w f → Facts m w f → (m.model w).holds f.goal.proposition

-- spec: logic.strategy.steps
def Sound (k : Try P) := ∀ f p, k f = some p → Proves m f

-- spec: logic.strategy.steps
def Valid : Step P → Prop
  | .both l r | .byCases _ l r => Sound m l ∧ Sound m r
  | .intro rest => Sound m rest

-- spec: logic.strategy.steps
theorem introduction (f : Frame) (i : Option Nat) (a p : Source)
    (shape : f.goal.proposition = .pair (.bind i) a p) (fresh : Fresh m f)
    (rest : Proves m (extend s f i a p)) : Proves m f := by
  intro w locals facts
  rw [shape]
  cases i with
  | none =>
    apply (m.implication ..).mpr
    intro premise
    apply rest w locals
    intro x mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact premise
    · exact facts x old
  | some i =>
    apply (m.universal ..).mpr
    intro v h
    obtain ⟨l,r⟩ := fresh i a p shape w v h locals facts
    refine rest v ?_ r
    intro x mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact m.bound w i a v h
    · exact l x old

-- spec: logic.strategy.steps
theorem sound (f : Frame) (step : Step P) (proof : Proof P) (fresh : Fresh m f)
    (callbacks : Valid m step) (accepted : run s f step = some proof) : Proves m f := by
  have ok := (returns ..).mp accepted
  cases step with
  | intro rest =>
    obtain ⟨i,a,p,shape,u,ext,v,h,_⟩ := ok
    obtain rfl := (extended ..).mpr ext
    exact introduction m f i a p shape fresh (callbacks _ v h)
  | both l r =>
    obtain ⟨a,b,shape,x,y,yes,no,_⟩ := ok
    intro w locals facts
    rw [shape,m.conjunction]
    exact ⟨callbacks.1 _ x yes w locals facts,callbacks.2 _ y no w locals facts⟩
  | byCases how yes no =>
    obtain ⟨p,h,x,y,l,r,_⟩ := ok
    intro w locals
    exact BranchGoals.both (m.model w) f.goal how p ((BranchGoals.planned ..).mpr h)
      (callbacks.1 _ x l w locals) (callbacks.2 _ y r w locals)

end Reference.Validity.PartSound

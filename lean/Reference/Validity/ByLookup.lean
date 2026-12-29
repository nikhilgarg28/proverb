import Reference.Validity.ByArgument

/-! Name resolution has already selected any binding visible before the
prelude. A written strategy name receives the same goal as a method
call. An implicit request uses the ordinary check answer directly,
without looking up the name or running a metered strategy. -/
namespace Reference.Validity.ByLookup
open ByArgument StrategyEvent StrategyGoal StrategyDemand DueUse StrategyStore
variable {N P : Type}

-- spec: logic.prove.strategy logic.strategy.steps
structure Library (N P : Type) where
  check : Goal → Work × Option P
  compute : Goal → Work × Option P
  linear : Goal → Work × Option P
  search : Goal → List N → Work × Option P

-- spec: logic.prove.strategy logic.strategy.steps
def method (lib : Library N P) (g : Goal) : Finisher → Work × Option P
  | .check => lib.check g
  | .compute => lib.compute g
  | .linear => lib.linear g
  | .search => lib.search g []

-- spec: logic.prove.strategy logic.strategy.steps
def finish (k : Finisher) (g : Goal) (r : Work × Option P) : Program P :=
  .more (.builtin r.1 (some (k,g))) (fun _ => .done r.2)

-- spec: logic.prove.strategy logic.strategy.steps
def standard (lib : Library N P) (k : Finisher) : StrategyRun.Code N P :=
  fun g _ => finish k g (method lib g k)

-- spec: logic.prove.strategy
inductive Origin where
  | moduleDecl | parameter | localBinding

-- spec: logic.prove.strategy
abbrev Scope (N P : Type) := Finisher → Option (Origin × Typed N P)

-- spec: logic.prove.strategy
inductive Omission where
  | hole | prove | operation | call

-- spec: logic.prove.strategy
inductive Request (N P : Type) where
  | implicitCheck (whereAt : Omission)
  | expression (s : Input N P)
  | name (pos : Position) (k : Finisher)

-- spec: logic.prove.strategy logic.strategy.run
def ordinary (lib : Library N P) (b : Builder P) : Proof :=
  fun g => (lib.check g).2.bind ((kernel b).build g)

-- spec: logic.prove.strategy
def lookup (lib : Library N P) (scope : Scope N P) (k : Finisher) : Typed N P :=
  match scope k with
  | some (_,v) => v
  | none => .logical [.goal] .optionProof (standard lib k)

-- spec: logic.prove.strategy
def resolve (lib : Library N P) (scope : Scope N P) (b : Builder P) :
    Request N P → Except Unit (Argument N P)
  | .implicitCheck _ => .ok (.proof (ordinary lib b))
  | .expression s => choose s
  | .name pos k => choose ⟨pos,.postfix,lookup lib scope k⟩

-- spec: logic.prove.strategy
def Valid (lib : Library N P) (scope : Scope N P) (b : Builder P)
    (r : Request N P) (a : Argument N P) : Prop :=
  match r with
  | .implicitCheck _ => a = .proof (ordinary lib b)
  | .expression s => ByArgument.Valid s a
  | .name pos k =>
    (scope k = none ∧ a = .strategy (standard lib k)) ∨
    ∃ source v, scope k = some (source,v) ∧ ByArgument.Valid ⟨pos,.postfix,v⟩ a

-- spec: logic.prove.strategy
theorem resolved (lib : Library N P) (scope : Scope N P) (b : Builder P)
    (r : Request N P) (a : Argument N P) :
    resolve lib scope b r = .ok a ↔ Valid lib scope b r a := by
  cases r with
  | implicitCheck => simp [resolve,Valid,eq_comm]
  | expression => exact chosen ..
  | name pos k =>
    simp only [resolve,Valid,lookup]
    cases h : scope k with
    | none => cases pos <;> simp [choose,eq_comm]
    | some pair =>
      rcases pair with ⟨src,v⟩
      simp [chosen,and_assoc]

-- spec: logic.prove.strategy
def stage (lib : Library N P) (scope : Scope N P) (b : Builder P) :
    Stage (Request N P) (Argument N P) Unit :=
  Stage.ofDecision (resolve lib scope b) (Valid lib scope b) (resolved lib scope b)

-- spec: logic.prove.strategy
theorem shadow (lib : Library N P) (scope : Scope N P) (b : Builder P)
    (pos : Position) (k : Finisher) (src : Origin) (v : Typed N P)
    (visible : scope k = some (src,v)) :
    resolve lib scope b (.name pos k) = choose ⟨pos,.postfix,v⟩ := by
  simp only [resolve,lookup,visible]

-- spec: logic.prove.strategy logic.strategy.steps
theorem builtin (lib : Library N P) (scope : Scope N P) (b : Builder P)
    (pos : Position) (k : Finisher) (free : scope k = none) :
    resolve lib scope b (.name pos k) = .ok (.strategy (standard lib k)) :=
  (resolved ..).mpr (.inl ⟨free,rfl⟩)

-- spec: logic.prove.strategy logic.strategy.steps
theorem empty (lib : Library N P) (g : Goal) (names : List N) :
    standard lib .search g names = finish .search g (lib.search g []) := rfl

-- spec: logic.prove.strategy logic.strategy.run
theorem implicit_only (lib : Library N P) (scope : Scope N P) (b : Builder P)
    (site : Omission) :
    resolve lib scope b (.implicitCheck site) = .ok (.proof (ordinary lib b)) := rfl

end Reference.Validity.ByLookup

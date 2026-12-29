import Reference.Validity.LoopExitOrder

/-! Cases with one proof source, the negated guard. Breaks retain
their own path conditions and current assignment facts. Neither is
silently rewritten to the negation before the join. -/
namespace Reference.Validity.LoopExitCases
open LoopExitGuard LoopExitUse JoinFactExamples JoinFactWhile JoinFactFresh JoinFactMerge JoinFactPath

-- spec: logic.facts.loop-exit
def a := Guard.atom (name 1)
-- spec: logic.facts.loop-exit
def b := Guard.atom (name 2)
-- spec: logic.facts.loop-exit
def c := Guard.atom (name 3)
-- spec: logic.facts.loop-exit
def ab := Guard.both a b
-- spec: logic.facts.loop-exit
def disj := Guard.either a b
-- spec: logic.facts.loop-exit
def abc := Guard.either ab c
-- spec: logic.facts.loop-exit
def side := Guard.either (.neg a) (.neg b)
-- spec: logic.facts.loop-exit
def pair := Guard.both (.neg a) (.neg b)
-- spec: logic.facts.loop-exit
def nested := Guard.both side (.neg c)
-- spec: logic.facts.loop-exit
def below := Guard.atom (both 20 (name 4) (.rigid 7))
-- spec: logic.facts.loop-exit
def mixed := Guard.both a below
-- spec: logic.facts.loop-exit
def sideBound := Guard.either (.neg a) (.neg below)

-- spec: logic.facts.loop-exit
def writing (ids : List Nat) : List Action :=
  ids.flatMap fun n => [.learn .currentValue (both 30 (name n) (.rigid 0)),.write (place n)]

-- spec: logic.facts.loop-exit
def edge (p : Guard) (kind : End) (ids : List Nat) : Edge :=
  match kind with
  | .back => ⟨.back,ids.map fun n => .write (place n)⟩
  | _ => ⟨kind,writing ids ++ [.learn .condition (tree p)]⟩

-- spec: logic.facts.loop-exit
def run (p q : Guard) (kind : End) (ids : List Nat) (later : List Nat := []) :=
  useAt anyScope p ⟨[falseEdge (tree p) [],edge p kind ids],later.map place,q⟩

-- spec: logic.facts.loop-exit logic.hole.fact
theorem negative_or : run disj pair .back [1,2] = .ok () := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem inverted_or :
    useAt anyScope (.neg disj) ⟨[falseEdge (tree (.neg disj)) [],
      ⟨.back,[.learn .currentValue (both 30 (name 1) (.rigid 1)),.write (place 1)]⟩],[],disj⟩
      = .ok () := rfl

-- spec: logic.facts.loop-exit logic.hole.fact
theorem nested_goal : run abc nested .back [1,3] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem right : run ab (.neg b) .back [1] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit
theorem lose_pair : run disj pair .broken [1,2] = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.version
theorem overwrite : run ab side .back [1] [1,2] = .error .stale := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem left : run ab (.neg a) .back [1] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem with_number : run mixed sideBound .back [1] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit
theorem lose_inverted :
    useAt anyScope (.neg disj) ⟨[falseEdge (tree (.neg disj)) [],
      ⟨.broken,[.learn .currentValue (both 30 (name 1) (.rigid 1)),.write (place 1)]⟩],[],disj⟩
      = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem no_cases : run ab side .back [1] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit
theorem lose_side : run ab side .broken [1] = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem not_both : run ab pair .back [1] = .error .unsupported := rfl
-- spec: logic.facts.loop-exit
theorem lose_nested : run abc nested .broken [1,3] = .error .unavailable := rfl
-- spec: logic.facts.loop-exit
theorem lose_number : run mixed sideBound .broken [1] = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.hole.fact
theorem no_split :
    run ab (.neg ab) .back [1] = .ok () ∧ run ab side .back [1] = .error .unsupported :=
  ⟨rfl,rfl⟩

-- spec: logic.facts.loop-exit logic.facts.flow
theorem inner : run a (.neg a) .back [1] = .ok () := rfl
-- spec: logic.facts.loop-exit logic.facts.flow
theorem early :
    useAt anyScope a ⟨[falseEdge (tree a) [],⟨.returned,[]⟩,edge a .back [1]],[],.neg a⟩
      = .ok () := rfl
-- spec: logic.facts.loop-exit logic.facts.flow
theorem surrounding :
    let xs := [falseEdge (tree a) [],edge a .back [1]]
    useAt anyScope a ⟨xs,[],.neg a⟩ = .ok () ∧
    JoinFactPath.query ⟨[],[],[]⟩ (negated (tree a)) [.learn .localStatement (name 4),
      .learn .condition (negated (tree a))] = true := ⟨rfl,rfl⟩

-- spec: logic.facts.loop-exit logic.facts.flow
theorem assigned_break : run a (.neg a) .broken [1] = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.facts.flow
theorem conditional_break :
    useAt anyScope a ⟨[falseEdge (tree a) [],edge a .broken [],edge a .back [1]],[],.neg a⟩
      = .error .unavailable := rfl
-- spec: logic.facts.loop-exit logic.facts.flow logic.version
theorem replaced : run a (.neg a) .back [1] [1] = .error .stale := rfl

-- spec: logic.facts.loop-exit ops.loop
theorem generic :
    run a (.neg a) .back [1] = .ok () ∧
    LoopExitOrder.compareAt false .lt .ge = .ok () ∧
    LoopExitOrder.compareAt false .gt .le = .ok () ∧
    LoopExitOrder.compareAt false .le .gt = .ok () ∧
    LoopExitOrder.compareAt false .ge .lt = .ok () ∧
    run (.neg a) a .back [1] = .ok () ∧
    LoopExitOrder.compareAt false .ne .eq = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.facts.loop-exit
theorem always :
    let truth := Guard.atom (.rigid 1)
    useAt anyScope truth ⟨[edge truth .broken []],[],.neg truth⟩ = .error .unavailable := rfl

-- spec: logic.facts.loop-exit
def within := Guard.atom (both 20 (name 1) (name 2))
-- spec: logic.facts.loop-exit
def matchesKey := Guard.atom (both 25 (both 32 (name 2) (name 1)) (name 3))
-- spec: logic.facts.loop-exit
def looking := Guard.both within (.neg matchesKey)

-- spec: logic.facts.loop-exit logic.hole.fact
theorem find (ρ : Fact → Bool) (stop : value ρ looking = false)
    (h : value ρ within = true) :
    run looking (.neg looking) .back [1] = .ok () ∧ value ρ matchesKey = true :=
  ⟨rfl,LoopExitGoal.remaining ρ stop h⟩

-- spec: logic.facts.loop-exit logic.hole.fact
theorem missing_side :
    run (.both within c) (.neg c) .back [1] = .error .unsupported := rfl

end Reference.Validity.LoopExitCases

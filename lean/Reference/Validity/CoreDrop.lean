import Reference.Validity.DropStatus

/-! The Core primitive, after ordinary operand access checks.
A resolved dictionary key denotes the entry chosen by trait resolution
at compilation. Its call judgment specializes to the given contract
and value, including the check of the actual needs at this point. -/
namespace Reference.Validity.CoreDrop
open ScopeEnd DropStatus

-- spec: core.ctx.drop values.drop.param
inductive Source where
  | plain
  | declaredLinear
  | linearInstance
  | concrete (origin : Origin) (method : Option Contract)
  | unmarked (key : Nat)
  | marked (key : Nat) (bound : Option Contract)

-- spec: core.ctx.drop values.drop.param
inductive Route where
  | written (c : Contract)
  | supplied (c : Contract)
  | dictionary (key : Nat) (c : Contract)

-- spec: core.ctx.drop values.drop.discard
def empty : Contract := ⟨[],[],true⟩

-- spec: core.ctx.drop values.drop.param
inductive Selects : Source → Route → Prop where
  | written : Selects (.concrete .written (some c)) (.written c)
  | supplied : Selects (.concrete .derived (some c)) (.supplied c)
  | defaultBound : Selects (.unmarked k) (.dictionary k empty)
  | explicitBound : Selects (.marked k (some c)) (.dictionary k c)

-- spec: core.ctx.drop values.drop.param
def select : Source → Option Route
  | .concrete .written (some c) => some (.written c)
  | .concrete .derived (some c) => some (.supplied c)
  | .unmarked k => some (.dictionary k empty)
  | .marked k (some c) => some (.dictionary k c)
  | _ => none

-- spec: core.ctx.drop values.drop.param
theorem selected (src : Source) (r : Route) : select src = some r ↔ Selects src r := by
  constructor
  · intro h
    cases src with
    | concrete o c => cases o <;> cases c <;> cases h <;> constructor
    | marked k c => cases c <;> cases h; exact .explicitBound
    | unmarked => cases h; exact .defaultBound
    | _ => cases h
  · intro h; cases h <;> rfl

-- spec: core.ctx.drop values.drop.discard
theorem default_needs (key : Nat) :
    select (.unmarked key) = some (.dictionary key empty) ∧
    classify (some empty) = .discard := ⟨rfl,rfl⟩

-- spec: core.ctx.drop
def kind : Route → Duty
  | .written _ => .own
  | .supplied _ | .dictionary .. => .supplied

variable {V S : Type}

-- spec: core.ctx.drop
structure Result (V S : Type) where
  route : Route
  value : V
  rest : Tree V
  state : S

-- spec: core.ctx.drop values.drop.call
abbrev Invoke (V S : Type) := Route → V → Stage S S Unit

variable (invoke : Invoke V S) (s : S)

-- spec: core.ctx.drop values.drop.call
def applyCall (r : Route) (d : Duty) (v : V) : Except Unit (Result V S) :=
  if d = kind r then ((invoke r v).check s).map fun u => ⟨r,v,.moved,u⟩
  else .error ()

-- spec: core.ctx.drop values.drop.call
theorem called (r : Route) (d : Duty) (v : V) (o : Result V S) :
    applyCall invoke s r d v = .ok o ↔
    d = kind r ∧ o.route = r ∧ o.value = v ∧ o.rest = .moved ∧
      (invoke r v).valid s o.state := by
  unfold applyCall
  rw [← (invoke r v).accepts]
  rcases o with ⟨route,value,rest,state⟩
  split
  · rename_i eq
    cases (invoke r v).check s <;> simp [Except.map,eq,eq_comm]
  · rename_i ne
    exact iff_of_false (by intro h; cases h) (fun h => ne h.1)

-- spec: core.ctx.drop values.drop.call
def execute (src : Source) (t : Tree V) : Except Unit (Result V S) :=
  match select src, t with
  | some r, .whole d v => applyCall invoke s r d v
  | _,_ => .error ()

-- spec: core.ctx.drop values.drop.call
def Executes (src : Source) (t : Tree V) (o : Result V S) :=
  Selects src o.route ∧ t = .whole (kind o.route) o.value ∧ o.rest = .moved ∧
    (invoke o.route o.value).valid s o.state

-- spec: core.ctx.drop values.drop.call
theorem executed (src : Source) (t : Tree V) (o : Result V S) :
    execute invoke s src t = .ok o ↔ Executes invoke s src t o := by
  unfold execute Executes
  rw [← selected]
  cases select src with
  | none => simp
  | some r =>
    cases t with
    | moved | opened => simp
    | whole d v =>
      dsimp only
      rw [called]
      constructor
      · rintro ⟨eq,hr,hv,rest,ok⟩
        rw [← hr] at eq ok
        rw [← hv] at ok
        exact ⟨congrArg some hr.symm,by rw [eq,hv],rest,ok⟩
      · rintro ⟨h,he,rest,ok⟩
        obtain rfl := Option.some.inj h
        cases he
        exact ⟨rfl,rfl,rfl,rest,ok⟩

-- spec: core.ctx.drop values.drop.call
def stage (src : Source) : Stage (Tree V) (Result V S) Unit :=
  Stage.ofDecision (execute invoke s src) (Executes invoke s src) (executed invoke s src)

-- spec: core.ctx.drop values.drop.param
theorem required (k : Nat) (c : Contract) (v : V) :
    (∃ o, execute invoke s (.marked k (some c)) (.whole .supplied v) = .ok o) ↔
    ∃ u, (invoke (.dictionary k c) v).valid s u := by
  simp only [executed,Executes,← selected,select]
  constructor
  · rintro ⟨o,eq,h,_,ok⟩
    have ev := (Tree.whole.inj h).2
    rw [← Option.some.inj eq,← ev] at ok
    exact ⟨_,ok⟩
  · rintro ⟨u,h⟩
    exact ⟨⟨_,v,.moved,u⟩,rfl,rfl,rfl,h⟩

-- spec: core.ctx.drop
theorem once {src : Source} {t : Tree V} (ok : execute invoke s src t = .ok o) :
    o.rest = .moved ∧ Clean o.rest ∧ execute invoke o.state src o.rest = .error () := by
  have moved := ((executed ..).mp ok).2.2.1
  rw [moved]
  exact ⟨rfl,.moved,by unfold execute; cases select src <;> rfl⟩

-- spec: core.ctx.drop values.drop.param
theorem absent (src : Source) (t : Tree V)
    (h : select src = none) : execute invoke s src t = .error () := by
  unfold execute
  rw [h]

end Reference.Validity.CoreDrop

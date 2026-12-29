import Reference.Validity.NameList
import Reference.Validity.StrategyOpen

/-! Each admitted name has its own arity. Match applications in the
ordinary environment of that name, and record the instantiated equation
only on an actual match. The list of static body dependencies exists
even for names never tried. -/
namespace Reference.Validity.NameEffect
open NameGrant StrategyEquation EquationPattern

-- spec: logic.strategy.names logic.strategy.equation
def arity : Grant → Nat
  | .lemma _ s => s.arity
  | .definition _ b => b.arity

-- spec: logic.strategy.names logic.strategy.equation
def rule (u : Grant) : Name (arity u) :=
  match u with
  | .lemma _ s => .lemma s.result s.needs
  | .definition id b => .definition id b.method b.rhs

-- spec: logic.strategy.names logic.strategy.equation
abbrev Environment := (u : Grant) → Context (arity u)

-- spec: logic.strategy.names logic.unfold.dependencies
structure Instance where
  owner : Nat
  body : Option (Nat × Nat)
  equation : Equation

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
def use (env : Environment) (u : Grant) (t : Expr) : Option Instance :=
  (equation (env u) (rule u) t).map fun e => ⟨key u,dependency u,e⟩

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
def Justified (env : Environment) (u : Grant) (t : Expr) (i : Instance) :=
  Gives (env u) (rule u) t i.equation ∧ i.owner = key u ∧ i.body = dependency u

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
theorem used (env : Environment) (u : Grant) (t : Expr) (i : Instance) :
    use env u t = some i ↔ Justified env u t i := by
  rcases i with ⟨id,b,e⟩
  simp [use,Justified,← gives,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨e,h,rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.equation
theorem skip (env : Environment) (u : Grant) (t : Expr) :
    use env u t = none ↔ ¬ ∃ e, Gives (env u) (rule u) t e := by
  simp [use,missing]

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
def stage (env : Environment) (u : Grant) : Stage Expr (Option Instance) Empty :=
  ⟨fun t result => match result with
    | none => ¬ ∃ e, Gives (env u) (rule u) t e
    | some i => Justified env u t i,
    fun _ _ => False,fun t => .ok (use env u t),
    fun t out => by
      cases out with
      | none => rw [Except.ok.injEq]; exact skip env u t
      | some i => rw [Except.ok.injEq]; exact used env u t i,
    fun _ e => nomatch e⟩

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
theorem opened (env : Environment) (id : Nat) (b : Body) (t : Expr) (i : Instance) :
    use env (.definition id b) t = some i ↔
      let g := env (.definition id b)
      (∃ a, fill a (head b.arity id) = t ∧ g.application a = true ∧
        Ready g a b.method ∧ i.equation = ⟨t,fill a b.rhs⟩) ∧
      i.owner = id ∧ i.body = some (id,b.version) :=
  used ..

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
theorem sound {V : Type} (m : EquationLaw.Meaning V) (env : Environment) (u : Grant)
    (valid : EquationLaw.Valid m (env u) (rule u))
    (checks : ∀ p, (env u).check p = true → m.holds p)
    (t : Expr) (i : Instance) (yes : use env u t = some i) :
    i.equation.left = t ∧ m.eval i.equation.left = m.eval i.equation.right :=
  EquationLaw.sound m (env u) (rule u) valid checks t _ ((gives ..).mpr ((used ..).mp yes).1)

-- spec: logic.strategy.names logic.unfold.dependencies
def bodies (us : List Grant) : List (Nat × Nat) := us.filterMap dependency

-- spec: logic.strategy.names logic.unfold.dependencies
theorem body_iff (c : OpeningAccess.Caller) (ps : List Path) (us : List Grant)
    (ok : NameList.Ordered c ps us) (id v : Nat) :
    (id,v) ∈ bodies us ↔ ∃ p ∈ ps, id = p.key ∧
      ∃ t b, p.subject = .definition t (some b) ∧ OpeningAccess.Allowed c t ∧ b.version = v := by
  induction ok with
  | empty => simp [bodies]
  | @next p u ps us yes _ ih =>
    simp only [bodies,List.mem_filterMap] at ih ⊢
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [records c p u yes,ih]

-- spec: logic.strategy.names logic.strategy.steps logic.strategy.equation
def step (p : StrategyOpen.Presentation) (env : Environment) (u : Grant) :=
  StrategyOpen.lookup p (env u) (rule u)

-- spec: logic.strategy.names logic.strategy.steps logic.strategy.equation
theorem offered (p : StrategyOpen.Presentation) (env : Environment) (u : Grant)
    (t : StrategyTerm.Source) (e : StrategySwap.Equation) :
    step p env u t = some e ↔
      ∃ i, use env u (p.encode t) = some i ∧
        ∃ rhs, p.encode rhs = i.equation.right ∧ e = ⟨t,rhs⟩ := by
  rw [step,StrategyOpen.offered]
  constructor
  · rintro ⟨eq,ok,rest⟩
    exact ⟨⟨key u,dependency u,eq⟩,(used ..).mpr ⟨ok,rfl,rfl⟩,rest⟩
  · rintro ⟨i,ok,rest⟩
    exact ⟨i.equation,((used ..).mp ok).1,rest⟩

-- spec: logic.strategy.names logic.strategy.steps
theorem passed (p : StrategyOpen.Presentation) (env : Environment) (u : Grant)
    (us : List Grant) (g : StrategyGoal.Goal)
    (none : ∀ t ∈ StrategyFind.order g.proposition, use env u (p.encode t) = Option.none) :
    StrategyOpen.openNames ((u::us).map (step p env)) g =
      StrategyOpen.openNames (us.map (step p env)) g := by
  have quiet : StrategyOpen.applyName (step p env u) g.proposition = g.proposition := by
    apply (StrategyOpen.once ..).mpr
    apply StrategyOpen.Once.absent
    intro t mem
    cases h : step p env u t with
    | none => rfl
    | some e =>
      obtain ⟨i,eq,_⟩ := (offered ..).mp h
      rw [none t mem] at eq
      contradiction
  simp [StrategyOpen.openNames,StrategyOpen.run,quiet]

end Reference.Validity.NameEffect

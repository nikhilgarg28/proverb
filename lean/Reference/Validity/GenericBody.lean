import Reference.Validity.DefaultAccess

/-! At an ordinarily resolved generic call the abstract receiver
and trait arguments are normalized in the declaration environment.
The slot assignment includes type, logical and captured arguments.
Obligations are the residual parameter evidence used in this
derivation, after ordinary entailment (including supertraits).
Only this evidence must be among the declared hypotheses. -/
namespace Reference.Validity.GenericBody
open OpeningAccess OpeningRecord EquationPattern DefaultAccess

-- spec: logic.unfold.generic
structure Environment where
  abstractHead : Expr
  declared : List Expr

-- spec: logic.unfold.generic
structure Instance where
  code : NameGrant.Body
  pattern : Pattern code.arity
  obligations : List (Pattern code.arity)
  args : Args code.arity
  context : StrategyEquation.Context code.arity

-- spec: logic.unfold.generic
def Established (env : Environment) (i : Instance) :=
  fill i.args i.pattern = env.abstractHead ∧
  ∀ q ∈ i.obligations, fill i.args q ∈ env.declared

-- spec: logic.unfold.generic
def matchesHead (env : Environment) (i : Instance) :=
  decide (fill i.args i.pattern = env.abstractHead) &&
    i.obligations.all fun q => env.declared.any fun b => decide (fill i.args q = b)

-- spec: logic.unfold.generic
theorem established (env : Environment) (i : Instance) :
    matchesHead env i = true ↔ Established env i := by
  simp [matchesHead,Established]

-- spec: logic.unfold.generic logic.unfold.defaults
structure Candidate where
  key : Nat
  origin : Source
  checked : Option Instance

-- spec: logic.unfold.generic logic.unfold.defaults
def request (k : Nat) (t : Target) (i : Instance) : Request :=
  ⟨k,t,i.code,i.context,i.args⟩

-- spec: logic.unfold.generic logic.unfold.defaults
def resolve (env : Environment) (c : Candidate) : Option Request :=
  match owner c.origin,c.checked with
  | some t,some i => if matchesHead env i then some (request c.key t i) else none
  | _,_ => none

-- spec: logic.unfold.generic logic.unfold.defaults
def Selects (env : Environment) (c : Candidate) (r : Request) :=
  ∃ t i, Supplies c.origin t ∧ c.checked = some i ∧ Established env i ∧
    r = request c.key t i

-- spec: logic.unfold.generic logic.unfold.defaults
theorem resolved (env : Environment) (c : Candidate) (r : Request) :
    resolve env c = some r ↔ Selects env c r := by
  simp only [resolve,Selects,← supplied,← established]
  cases owner c.origin <;> cases c.checked <;> simp
  exact fun _ => eq_comm

-- spec: logic.unfold.generic logic.unfold.defaults
theorem unavailable (env : Environment) (c : Candidate) :
    resolve env c = none ↔ ¬ ∃ r, Selects env c r := by
  simp only [← resolved]
  cases resolve env c <;> simp

-- spec: logic.unfold.generic logic.unfold.defaults
def stage (env : Environment) : Stage Candidate (Option Request) Empty :=
  ⟨fun c out => match out with
    | some r => Selects env c r
    | none => ¬ ∃ r, Selects env c r,
    fun _ _ => False,fun c => .ok (resolve env c),by
      intro c out; cases out <;> simp [resolved,unavailable],fun _ e => nomatch e⟩

-- spec: logic.unfold.generic logic.unfold.defaults
theorem hidden (env : Environment) (k d : Nat) (body : Option Instance) :
    resolve env ⟨k,.evidence,body⟩ = none ∧
    resolve env ⟨k,.inherited d,body⟩ = none := ⟨rfl,rfl⟩

-- spec: logic.unfold.generic
theorem specialized (env : Environment) (k : Nat) (s : Source) (i : Instance)
    (rigid : fill i.args i.pattern ≠ env.abstractHead) :
    resolve env ⟨k,s,some i⟩ = none := by
  apply (unavailable ..).mpr
  rintro ⟨_,_,j,_,h,ok,_⟩
  cases h
  exact rigid ok.1

-- spec: logic.unfold.generic
theorem missing_bound (env : Environment) (k : Nat) (s : Source) (i : Instance)
    (q : Pattern i.code.arity) (mem : q ∈ i.obligations)
    (missing : fill i.args q ∉ env.declared) :
    resolve env ⟨k,s,some i⟩ = none := by
  apply (unavailable ..).mpr
  rintro ⟨_,_,j,_,h,ok,_⟩
  cases h
  exact missing (ok.2 _ mem)

end Reference.Validity.GenericBody

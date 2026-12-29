import Reference.Validity.ScopeTupleTree

/-! The evidence table contains the candidate for the shared bound at each atomic type, including those supplied by bounds. An ordinary Scope and a ScopeMut on the same type are compatible. Only the shared Scope can discharge the component bound of a tuple. -/
namespace Reference.Validity.ScopeTupleDerive
open ScopeTupleTree EntryMethod

-- spec: gen.scope.tuple
structure Instance where
  id : Nat
  decl : Decl
  deriving DecidableEq

-- spec: gen.scope.tuple
abbrev Table := Nat → Option Instance

variable (env : Table)

-- spec: gen.scope.tuple
def Supplies (ty : Nat) (d : Instance) :=
  env ty = some d ∧ d.decl.type = ty ∧ d.decl.kind = .scope

-- spec: gen.scope.tuple
def has (ty : Nat) := ∃ d, Supplies env ty d

-- spec: gen.scope.tuple
def available (ty : Nat) : Bool :=
  match env ty with
  | none => false
  | some d => decide (d.decl.type = ty ∧ d.decl.kind = .scope)

-- spec: gen.scope.tuple
theorem found (ty : Nat) : available env ty = true ↔ has env ty := by
  cases h : env ty <;> simp [available,has,Supplies,h]

/-- The guard proves that every visited lookup succeeded. -/
-- spec: gen.scope.tuple
def evidence (ty : Nat) : Instance := (env ty).getD ⟨0,⟨ty,.scope,0,0,0⟩⟩

-- spec: gen.scope.tuple
theorem supplied (h : has env ty) : Supplies env ty (evidence env ty) := by
  obtain ⟨d,ok⟩ := h
  simpa [evidence,ok.1] using ok

-- spec: gen.scope.tuple
def Valid (t : Tree Nat) (d : Tree Instance) :=
  Shaped (has env) t ∧ d = project (evidence env) t

-- spec: gen.scope.tuple
def inferScope (t : Tree Nat) : Except Unit (Tree Instance) :=
  if permits (available env) t then .ok (project (evidence env) t) else .error ()

-- spec: gen.scope.tuple
theorem inferred (t : Tree Nat) (d : Tree Instance) :
    inferScope env t = .ok d ↔ Valid env t d := by
  rw [inferScope,guard_success,allowed _ _ (found env),Except.ok.injEq,eq_comm (b := d)]
  rfl

-- spec: gen.scope.tuple
def stage := Stage.ofDecision (inferScope env) (Valid env) (inferred env)

-- spec: gen.scope.tuple
theorem component (h : Valid env t d) (pos : At t path ty) :
    ∃ selected, At d path selected ∧ Supplies env ty selected := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨_,position _ pos,supplied _ ?_⟩
  induction pos with
  | here => cases v; assumption
  | child m _ ih =>
    cases v with
    | tuple _ sub => exact ih (sub _ (List.mem_of_getElem? m))

-- spec: gen.scope.tuple
theorem tuple (xs : List (Tree Nat)) :
    (∃ d, Valid env (.tuple xs) d) ↔ 2 ≤ xs.length ∧
      ∀ x ∈ xs, ∃ d, Valid env x d := by
  simp only [Valid,exists_eq_right]
  constructor
  · intro h; cases h with | tuple n all => exact ⟨n,all⟩
  · exact fun h => .tuple h.1 h.2

-- spec: gen.scope.tuple
inductive Request where
  | bound (mode : YieldBase.Loan)
  | user (mode : YieldBase.Loan)
  deriving DecidableEq

-- spec: gen.scope.tuple
def BuiltIn (xs : List (Tree Nat)) (q : Request) (d : Tree Instance) :=
  q = .bound .shared ∧ Valid env (.tuple xs) d

-- spec: gen.scope.tuple
def solve (xs : List (Tree Nat)) : Request → Except Unit (Tree Instance)
  | .bound .shared => inferScope env (.tuple xs)
  | _ => .error ()

-- spec: gen.scope.tuple
theorem solved (xs : List (Tree Nat)) (q : Request) (d : Tree Instance) :
    solve env xs q = .ok d ↔ BuiltIn env xs q d := by
  rcases q with (_|_)|m <;> simp [solve,inferred,BuiltIn]

-- spec: gen.scope.tuple
def builtin (xs : List (Tree Nat)) :=
  Stage.ofDecision (solve env xs) (BuiltIn env xs) (solved env xs)

-- spec: gen.scope.tuple
theorem reserved (xs : List (Tree Nat)) (mode : YieldBase.Loan) :
    (builtin env xs).check (.user mode) = .error () ∧
    (builtin env xs).check (.bound .exclusive) = .error () := ⟨rfl,rfl⟩

-- spec: gen.scope.tuple
theorem absent (atLeaf : At t path ty) (none : ¬ has env ty) :
    (stage env).check t = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  obtain ⟨d,_,s⟩ := component _ ok atLeaf
  exact none ⟨d,s⟩

end Reference.Validity.ScopeTupleDerive

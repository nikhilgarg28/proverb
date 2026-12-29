import Reference.Validity.LogicalPlan

/-! Compose checked logical implementations, including explicit
conditional implementations. A key identifies the applicable head
after ordinary resolution. Children include every required component. -/
namespace Reference.Validity.LogicalEntry
open LogicalLift LogicalPlan

variable {m a b : Model} {g : Level} {n : Nat}

-- spec: gen.std.logical
def missing (m : Model) (g : Level) : Plan m g :=
  ⟨.missing,fun h => nomatch h⟩

-- spec: gen.std.logical
def supplied (key : Nat) (h : Laws m g) : Plan m g :=
  ⟨.node key (n := 0) Fin.elim0,fun _ => h⟩

-- spec: gen.std.logical
def compound (key : Nat) (parts : Fin n → Model) (children : ∀ i, Plan (parts i) g)
    (check : (∀ i, Laws (parts i) g) → Laws m g) : Plan m g :=
  ⟨.node key (fun i => (children i).tree),by
    intro ok
    cases ok with
    | here _ each => exact check fun i => (children i).establish (each i)⟩

-- spec: gen.std.logical
theorem children (env : Env) (key : Nat) (parts : Fin n → Model)
    (ps : ∀ i, Plan (parts i) g) (check : (∀ i, Laws (parts i) g) → Laws m g) :
    Available env (compound key parts ps check).tree ↔
      env key = true ∧ ∀ i, Available env (ps i).tree := by
  constructor
  · intro h; cases h with | here seen each => exact ⟨seen,each⟩
  · exact fun ⟨seen,each⟩ => .here seen each

-- spec: gen.std.logical
def unary (key : Nat) (p : Plan a g) (h : Laws a g → Laws m g) : Plan m g :=
  compound key (n := 1) (fun _ => a) (fun _ => p) (fun l => h (l 0))

-- spec: gen.std.logical
theorem unary_ready (env : Env) (key : Nat) (p : Plan a g) (h : Laws a g → Laws m g) :
    Available env (unary key p h).tree ↔ env key = true ∧ Available env p.tree := by
  rw [unary,children]
  exact and_congr_right fun _ => ⟨fun all => all 0,fun one _ => one⟩

-- spec: gen.std.logical
def seq (key : Nat) (p : Plan m g) : Plan (sequence m) g :=
  unary key p sequence_laws

-- spec: gen.std.logical
def option (key : Nat) (p : Plan m g) : Plan (optional m) g :=
  unary key p option_laws

-- spec: gen.std.logical
def result (key : Nat) (l : Plan a g) (r : Plan b g) : Plan (either a b) g :=
  let cs : Fin 2 → Tree := Fin.cases l.tree (fun _ => r.tree)
  ⟨.node key cs,by
    intro ok
    cases ok with
    | here _ each => exact sum_laws (l.establish (each 0)) (r.establish (each 1))⟩

-- spec: gen.std.logical
theorem result_ready (env : Env) (key : Nat) (l : Plan a g) (r : Plan b g) :
    Available env (result key l r).tree ↔
      env key = true ∧ Available env l.tree ∧ Available env r.tree := by
  constructor
  · intro h
    cases h with | here seen each => exact ⟨seen,each 0,each 1⟩
  · rintro ⟨seen,x,y⟩
    exact .here seen (Fin.cases x (fun _ => y))

variable (fields : Fin n → Model) (entries : ∀ i, Plan (fields i) g)

-- spec: gen.std.logical gen.std.tuple-impl
def tuple (key : Nat) : Plan (product fields) g :=
  if n ≤ 12 then compound key fields entries (product_laws fields)
  else missing _ _

-- spec: gen.std.logical gen.std.tuple-impl
theorem tuple_ready (env : Env) (key : Nat) :
    Available env (tuple fields entries key).tree ↔
      n ≤ 12 ∧ env key = true ∧ ∀ i, Available env (entries i).tree := by
  unfold tuple
  split
  · rename_i yes
    rw [children,and_iff_right yes]
  · rename_i no
    exact iff_of_false (fun h => nomatch h) (fun h => no h.1)

-- spec: gen.std.logical gen.std.tuple-impl
theorem tuple_selected (env : Env) (key : Nat) (out : Entry (product fields) g) :
    lookup (tuple fields entries key) env = .ok out ↔
      (n ≤ 12 ∧ env key = true ∧ ∀ i, Available env (entries i).tree) ∧
        out.tree = .node key (fun i => (entries i).tree) := by
  rw [found,tuple_ready]
  refine and_congr_right fun h => ?_
  rw [tuple,ite_eq_left h.1]
  rfl

-- spec: gen.std.logical gen.std.tuple-impl
theorem wide (env : Env) (key : Nat) (h : 12 < n) :
    lookup (tuple fields entries key) env = .error () := by
  rw [tuple,ite_eq_right (Nat.not_le_of_lt h)]
  exact (denied ..).mpr .missing

end Reference.Validity.LogicalEntry

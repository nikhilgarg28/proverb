import Reference.Validity.Stage

/-! Static dependencies include suspended alternatives. A cycle with
a naming or running edge consists of that edge and any path back,
including the empty path. Call-only recursion belongs to totality. -/
namespace Reference.Validity.StrategyCycle

-- spec: logic.strategy.names
inductive Kind where
  | call | opening | name | run

-- spec: logic.strategy.names
structure Edge where
  source : Nat
  target : Nat
  kind : Kind

-- spec: logic.strategy.names
def marked : Kind → Bool
  | .name | .run => true
  | .call | .opening => false

-- spec: logic.strategy.names
inductive Walk (graph : List Edge) (allowed : List Nat) : Nat → Nat → Prop where
  | same : Walk graph allowed x x
  | step : e ∈ graph → e.source ∈ allowed → Walk graph allowed e.target y →
      Walk graph allowed e.source y

-- spec: logic.strategy.names
def remove (xs : List Nat) (x : Nat) := xs.filter fun y => decide (x ≠ y)

-- spec: logic.strategy.names
theorem fewer (xs : List Nat) (x : Nat) (mem : x ∈ xs) : (remove xs x).length < xs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x,mem,by simp⟩

-- spec: logic.strategy.names
theorem lift (graph : List Edge) (xs : List Nat) (x a b : Nat)
    (path : Walk graph (remove xs x) a b) : Walk graph xs a b := by
  induction path with
  | same => exact .same
  | step edge mem _ ih => exact .step edge (List.mem_filter.mp mem).1 ih

-- spec: logic.strategy.names
theorem suffix (graph : List Edge) (xs : List Nat) (x a b : Nat)
    (path : Walk graph xs a b) :
    Walk graph (remove xs x) a b ∨
    ∃ e ∈ graph, x = e.source ∧ Walk graph (remove xs x) e.target b := by
  induction path with
  | same => exact .inl .same
  | @step e _ edge mem _ ih =>
    rcases ih with rest|hit
    · by_cases h : x = e.source
      · exact .inr ⟨e,edge,h,rest⟩
      · exact .inl (.step edge (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩) rest)
    · exact .inr hit

-- spec: logic.strategy.names
def visit (graph : List Edge) (dest : Nat) : Nat → List Nat → Nat → Bool
  | 0,_,x => decide (x = dest)
  | fuel+1,xs,x =>
    decide (x = dest) || (xs.any (fun y => decide (y = x)) && graph.any (fun e =>
      decide (x = e.source) && visit graph dest fuel (remove xs x) e.target))

-- spec: logic.strategy.names
theorem visited (graph : List Edge) (dest fuel : Nat) (xs : List Nat) (x : Nat)
    (enough : xs.length ≤ fuel) : visit graph dest fuel xs x = true ↔ Walk graph xs x dest := by
  induction fuel generalizing xs x with
  | zero =>
    simp only [visit,decide_eq_true_eq]
    constructor
    · rintro rfl; exact .same
    · intro h
      cases h with
      | same => rfl
      | step _ mem _ => cases xs <;> simp_all
  | succ fuel ih =>
    simp only [visit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    simp only [exists_eq_right]
    have smaller (x : Nat) (has : x ∈ xs) : (remove xs x).length ≤ fuel :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (fewer xs x has) enough)
    constructor
    · rintro (rfl|⟨has,e,edge,eq,more⟩)
      · exact .same
      · subst x
        exact .step edge has (lift _ _ _ _ _ ((ih _ _ (smaller _ has)).mp more))
    · intro h
      cases h with
      | same => exact .inl rfl
      | @step e _ edge mem path =>
        refine .inr ⟨mem,?_⟩
        rcases suffix graph xs e.source _ _ path with rest|⟨t,ht,eq,rest⟩
        · exact ⟨e,edge,rfl,(ih _ _ (smaller _ mem)).mpr rest⟩
        · exact ⟨t,ht,eq,(ih _ _ (smaller _ mem)).mpr rest⟩

-- spec: logic.strategy.names
def Cycle (graph : List Edge) :=
  ∃ e ∈ graph, (e.kind = .name ∨ e.kind = .run) ∧
    Walk graph (graph.map Edge.source) e.target e.source

-- spec: logic.strategy.names
def cyclic (graph : List Edge) :=
  graph.any (fun e => marked e.kind &&
    visit graph e.source graph.length (graph.map Edge.source) e.target)

-- spec: logic.strategy.names
theorem detected (graph : List Edge) : cyclic graph = true ↔ Cycle graph := by
  have kind (k : Kind) : marked k = true ↔ k = .name ∨ k = .run := by
    cases k <;> simp [marked]
  simp only [cyclic,List.any_eq_true,Bool.and_eq_true,kind,Cycle,
    visited graph _ graph.length (graph.map Edge.source) _ (by simp)]

-- spec: logic.strategy.names
def stage : Stage (List Edge) (List Edge) Unit :=
  ⟨fun graph out => ¬ Cycle graph ∧ graph = out,fun graph _ => Cycle graph,
    fun graph => if cyclic graph then .error () else .ok graph,
    fun graph out => by rw [← detected]; cases cyclic graph <;> simp,
    fun graph _ => by rw [← detected]; cases cyclic graph <;> simp⟩

-- spec: logic.strategy.names logic.strategy.run
theorem self (graph : List Edge) (id : Nat) (runs : ⟨id,id,.run⟩ ∈ graph) : cyclic graph = true :=
  (detected graph).mpr ⟨_,runs,.inr rfl,.same⟩

-- spec: logic.strategy.names
theorem calls (graph : List Edge) (ordinary : ∀ e ∈ graph, e.kind = .call) :
    cyclic graph = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨e,mem,h,_⟩ := (detected graph).mp yes
  simp [ordinary e mem] at h

end Reference.Validity.StrategyCycle

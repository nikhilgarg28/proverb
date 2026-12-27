import Proverb.GenericHead

/-! Concrete witnesses in the free algebra of finite structural heads.
Each declaration has its own environment. A repeated variable in one
declaration must have the same tree at all its occurrences. -/
namespace Reference.Validity.HeadInstance
open Proverb.GenericHead

-- spec: core.check.trait
inductive Tree where
  | node (name : String) (children : List Tree)

mutual
-- spec: core.check.trait
def instanceOf (env : Nat → Tree) : Pattern → Tree
  | .variable n => env n
  | .node name children => .node name (instances env children)

-- spec: core.check.trait
def instances (env : Nat → Tree) : List Pattern → List Tree
  | [] => []
  | p :: ps => instanceOf env p :: instances env ps
end

-- spec: core.check.trait gen.impl.no-specialization
def Common (left right : List Pattern) : Prop :=
  ∃ l r, instances l left = instances r right

-- spec: core.check.trait
def Satisfies (env : Nat → Tree) (eqs : List (Pattern × Pattern)) : Prop :=
  ∀ e ∈ eqs, instanceOf env e.1 = instanceOf env e.2

-- spec: core.check.trait
theorem arguments (env : Nat → Tree) (xs ys : List Pattern) :
    instances env xs = instances env ys ↔ xs.length = ys.length ∧ Satisfies env (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [instances, Satisfies]
  | cons x xs ih =>
    cases ys with
    | nil => simp [instances, Satisfies]
    | cons y ys =>
      simp [instances, ih, Satisfies, and_assoc, and_left_comm, and_comm]

/-- Decomposing an equation preserves all and only its satisfying
environments. Both constructor identity and arity are necessary. -/
-- spec: core.check.trait
theorem decompose (env : Nat → Tree) (f g : String) (xs ys : List Pattern)
    (rest : List (Pattern × Pattern)) :
    Satisfies env ((.node f xs, .node g ys) :: rest) ↔
      f = g ∧ xs.length = ys.length ∧ Satisfies env (xs.zip ys ++ rest) := by
  have both : Satisfies env (xs.zip ys ++ rest) ↔ Satisfies env (xs.zip ys) ∧ Satisfies env rest := by
    constructor
    · intro h
      exact ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
    · rintro ⟨first, last⟩ e m
      exact (List.mem_append.mp m).elim (first e) (last e)
  rw [both]
  change (∀ e ∈ ((Pattern.node f xs, Pattern.node g ys) :: rest), instanceOf env e.1 = instanceOf env e.2) ↔ _
  rw [List.forall_mem_cons]
  change (Tree.node f (instances env xs) = Tree.node g (instances env ys) ∧ Satisfies env rest) ↔ _
  simp only [Tree.node.injEq, arguments, and_assoc]

-- spec: core.check.trait gen.impl.no-specialization
theorem repeated (x : Nat) (p q : Pattern) :
    Common [.variable x, .variable x] [p, q] ↔ ∃ env, instanceOf env p = instanceOf env q := by
  constructor
  · rintro ⟨l, r, h⟩
    obtain ⟨hp, hq⟩ : l x = instanceOf r p ∧ l x = instanceOf r q := by
      simpa [instances, instanceOf] using h
    exact ⟨r, hp.symm.trans hq⟩
  · rintro ⟨r, h⟩
    exact ⟨fun _ => instanceOf r p, r, by simp [instances, instanceOf, h]⟩

mutual
-- spec: core.check.trait
theorem substitute_tree (f : Nat → Pattern) (old newEnv : Nat → Tree)
    (preserves : ∀ x, instanceOf newEnv (f x) = old x) (p : Pattern) :
    instanceOf newEnv (substitute f p) = instanceOf old p := by
  cases p with
  | «variable» n => simpa only [instanceOf, substitute] using preserves n
  | node key children =>
    simpa only [instanceOf, substitute] using
      congrArg (Tree.node key) (substitute_forest f old newEnv preserves children)

-- spec: core.check.trait
theorem substitute_forest (f : Nat → Pattern) (old newEnv : Nat → Tree)
    (preserves : ∀ x, instanceOf newEnv (f x) = old x) (ps : List Pattern) :
    instances newEnv (substituteArgs f ps) = instances old ps := by
  cases ps with
  | nil => simp [substituteArgs, instances]
  | cons p ps =>
    simp only [substituteArgs, instances, List.cons.injEq]
    exact ⟨substitute_tree f old newEnv preserves p, substitute_forest f old newEnv preserves ps⟩
end

-- spec: core.check.trait
theorem rename_forest (side : Nat) (old newEnv : Nat → Tree)
    (preserves : ∀ x, newEnv (2 * x + side) = old x) (ps : List Pattern) :
    instances newEnv (renameArgs side ps) = instances old ps :=
  substitute_forest _ old newEnv (fun x => by simpa only [instanceOf] using preserves x) ps

-- spec: core.check.trait
private theorem sub_length (f : Nat → Pattern) (ps : List Pattern) :
    (substituteArgs f ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [substituteArgs, List.length_cons, ih]

-- spec: core.check.trait
private theorem rename_length (side : Nat) (ps : List Pattern) :
    (renameArgs side ps).length = ps.length := sub_length _ ps

/-- The exact equations passed to the source unifier represent a common
instance iff their arities agree and one environment satisfies them.
Even and odd variable slots keep the two declarations independent. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem renamed (left right : List Pattern) :
    Common left right ↔ left.length = right.length ∧
      ∃ env, Satisfies env ((renameArgs 0 left).zip (renameArgs 1 right)) := by
  constructor
  · rintro ⟨l, r, h⟩
    let both := fun n : Nat => if n % 2 = 0 then l (n / 2) else r (n / 2)
    have hl (x : Nat) : both (2 * x + 0) = l x := by
      dsimp only [both]
      rw [ite_eq_left (by omega), show (2 * x + 0) / 2 = x by omega]
    have hr (x : Nat) : both (2 * x + 1) = r x := by
      dsimp only [both]
      rw [ite_eq_right (by omega), show (2 * x + 1) / 2 = x by omega]
    have eq := (rename_forest 0 l both hl left).trans (h.trans (rename_forest 1 r both hr right).symm)
    obtain ⟨arity, eqs⟩ := (arguments both _ _).mp eq
    exact ⟨by simpa only [rename_length] using arity, both, eqs⟩
  · rintro ⟨arity, env, eqs⟩
    have eq := (arguments env (renameArgs 0 left) (renameArgs 1 right)).mpr
      ⟨by simpa only [rename_length] using arity, eqs⟩
    let l := fun x => env (2 * x + 0)
    let r := fun x => env (2 * x + 1)
    exact ⟨l, r, (rename_forest 0 l env (fun _ => rfl) left).symm.trans
      (eq.trans (rename_forest 1 r env (fun _ => rfl) right))⟩

-- spec: core.check.trait
private def updateAt (env : Nat → Tree) (v : Nat) (value : Tree) (x : Nat) : Tree :=
  if v = x then value else env x

mutual
-- spec: core.check.trait
private theorem unchanged (env : Nat → Tree) (v : Nat) (value : Tree) (p : Pattern)
    (fresh : occurs v p = false) : instanceOf (updateAt env v value) p = instanceOf env p := by
  cases p with
  | «variable» n =>
    have ne : v ≠ n := by simpa [occurs] using fresh
    simp [instanceOf, updateAt, ne]
  | node name ps =>
    simpa only [instanceOf] using
      congrArg (Tree.node name) (unchanged_args env v value ps (by simpa only [occurs] using fresh))

-- spec: core.check.trait
private theorem unchanged_args (env : Nat → Tree) (v : Nat) (value : Tree) (ps : List Pattern)
    (fresh : occursInArgs v ps = false) : instances (updateAt env v value) ps = instances env ps := by
  cases ps with
  | nil => simp [instances]
  | cons p ps =>
    have ok : occurs v p = false ∧ occursInArgs v ps = false := by simpa [occursInArgs] using fresh
    simp only [instances, List.cons.injEq]
    exact ⟨unchanged env v value p ok.1, unchanged_args env v value ps ok.2⟩
end

-- spec: core.check.trait
private theorem replace_tree (env : Nat → Tree) (v : Nat) (t p : Pattern) :
    instanceOf env (replace v t p) = instanceOf (updateAt env v (instanceOf env t)) p := by
  unfold replace
  apply substitute_tree
  intro x
  by_cases h : v = x <;> simp [h, updateAt, instanceOf]

-- spec: core.check.trait
private theorem propagated (env : Nat → Tree) (v : Nat) (t : Pattern) (rest : List (Pattern × Pattern)) :
    Satisfies env (propagate v t rest) ↔ Satisfies (updateAt env v (instanceOf env t)) rest := by
  unfold Satisfies propagate
  rw [List.forall_mem_map]
  simp only [replace_tree]

/-- Binding a variable to a term that omits it preserves satisfiability
of the remaining equations in both directions. The reverse direction
constructs the missing variable's interpretation. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem eliminate (v : Nat) (t : Pattern) (rest : List (Pattern × Pattern))
    (fresh : occurs v t = false) :
    (∃ env, Satisfies env ((.variable v, t) :: rest)) ↔
      ∃ env, Satisfies env (propagate v t rest) := by
  constructor
  · rintro ⟨env, ok⟩
    have bound : env v = instanceOf env t := ok _ List.mem_cons_self
    have same : updateAt env v (instanceOf env t) = env := by
      funext x
      by_cases h : v = x
      · subst x
        simpa [updateAt] using bound.symm
      · simp [updateAt, h]
    refine ⟨env, (propagated ..).mpr ?_⟩
    rw [same]
    exact fun e he => ok e (List.mem_cons_of_mem _ he)
  · rintro ⟨env, reduced⟩
    refine ⟨updateAt env v (instanceOf env t), ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · change updateAt env v (instanceOf env t) v = instanceOf (updateAt env v (instanceOf env t)) t
      rw [unchanged env v _ t fresh]
      simp [updateAt]
    · exact (propagated env v t rest).mp reduced e later

mutual
-- spec: core.check.trait
private def nodes : Tree → Nat
  | .node _ children => 1 + forestNodes children

-- spec: core.check.trait
private def forestNodes : List Tree → Nat
  | [] => 0
  | x :: xs => nodes x + forestNodes xs
end

mutual
-- spec: core.check.trait
private theorem occurs_bound (env : Nat → Tree) (v : Nat) (p : Pattern)
    (found : occurs v p = true) : nodes (env v) ≤ nodes (instanceOf env p) := by
  cases p with
  | «variable» n =>
    have eq : v = n := by simpa [occurs] using found
    subst n
    simp [instanceOf]
  | node key ps =>
    have child := occurs_bound_args env v ps (by simpa only [occurs] using found)
    simp only [instanceOf, nodes]
    omega

-- spec: core.check.trait
private theorem occurs_bound_args (env : Nat → Tree) (v : Nat) (ps : List Pattern)
    (found : occursInArgs v ps = true) : nodes (env v) ≤ forestNodes (instances env ps) := by
  cases ps with
  | nil => simp [occursInArgs] at found
  | cons p ps =>
    have hit : occurs v p = true ∨ occursInArgs v ps = true := by simpa [occursInArgs] using found
    simp only [instances, forestNodes]
    rcases hit with h | h
    · have head := occurs_bound env v p h
      omega
    · have tail := occurs_bound_args env v ps h
      omega
end

/-- A variable under a constructor cannot denote that whole finite tree.
This supplies the rejecting side of the unifier's occurs check. -/
-- spec: core.check.trait gen.impl.no-specialization
theorem cyclic (env : Nat → Tree) (v : Nat) (key : String) (ps : List Pattern)
    (found : occurs v (.node key ps) = true) :
    env v ≠ instanceOf env (.node key ps) := by
  have smaller := occurs_bound_args env v ps (by simpa only [occurs] using found)
  intro eq
  have same := congrArg nodes eq
  simp only [instanceOf, nodes] at same
  omega

end Reference.Validity.HeadInstance

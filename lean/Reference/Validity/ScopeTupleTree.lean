import Reference.Validity.EntryRecord

/-! Arbitrary tuple arities, keeping a node at each tuple boundary. The leaves carry the inputs to one judgment per component. Every internal node must have at least two children. A leaf can also stand for an abstract parameter with a Scope bound. -/
namespace Reference.Validity.ScopeTupleTree
-- spec: gen.scope.tuple core.check.enter.tuple
inductive Tree (A : Type) where
  | leaf (value : A)
  | tuple (children : List (Tree A))

variable {A B C : Type}

-- spec: gen.scope.tuple core.check.enter.tuple
def project (f : A → B) : Tree A → Tree B
  | .leaf a => .leaf (f a)
  | .tuple xs => .tuple (xs.map (project f))

-- spec: gen.scope.tuple core.check.enter.tuple
def leaves : Tree A → List A
  | .leaf a => [a]
  | .tuple xs => (xs.map leaves).flatten

-- spec: gen.scope.tuple core.check.enter.tuple
theorem projected (f : A → B) (t : Tree A) :
    leaves (project f t) = (leaves t).map f := by
  induction t using Tree.rec (motive_2 := fun xs =>
      (xs.map (fun x => leaves (project f x))).flatten = (xs.map leaves).flatten.map f) with
  | leaf => simp [project,leaves]
  | tuple _ ih => simpa [project,leaves,List.map_map,Function.comp_def] using ih
  | nil => rfl
  | cons x xs ih tail => simp only [List.map_cons,List.flatten_cons,List.map_append,ih,tail]

-- spec: gen.scope.tuple core.check.enter.tuple
theorem compose (g : B → C) (f : A → B) (t : Tree A) :
    project g (project f t) = project (g ∘ f) t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      (xs.map (project f)).map (project g) = xs.map (project (g ∘ f))) with
  | leaf => simp [project]
  | tuple _ ih => rw [project,project,project,ih]
  | nil => rfl
  | cons x xs ih tail => simp only [List.map_cons,ih,tail]

-- spec: gen.scope.tuple core.check.enter.tuple
inductive At : Tree A → List Nat → A → Prop where
  | here : At (.leaf a) [] a
  | child : children[i]? = some t → At t path a → At (.tuple children) (i :: path) a

-- spec: gen.scope.tuple core.check.enter.tuple
theorem position (f : A → B) (h : At t ns a) : At (project f t) ns (f a) := by
  induction h with
  | here => rw [project]; exact .here
  | @child xs i x _ _ m _ ih =>
    rw [project]
    exact .child (by rw [List.getElem?_map,m]; rfl) ih

-- spec: gen.scope.tuple core.check.enter.tuple
theorem unique (x : At t ns a) (y : At t ns b) : a = b := by
  induction x with
  | here => cases y; rfl
  | child m _ ih =>
    cases y with
    | child n z => cases Option.some.inj (m.symm.trans n); exact ih z

-- spec: gen.scope.tuple core.check.enter.tuple
inductive Shaped (P : A → Prop) : Tree A → Prop where
  | leaf : P a → Shaped P (.leaf a)
  | tuple : 2 ≤ xs.length → (∀ x ∈ xs, Shaped P x) → Shaped P (.tuple xs)

-- spec: gen.scope.tuple core.check.enter.tuple
def permits (p : A → Bool) : Tree A → Bool
  | .leaf a => p a
  | .tuple xs => decide (2 ≤ xs.length) && (xs.map (permits p)).all id

-- spec: gen.scope.tuple core.check.enter.tuple
theorem allowed (p : A → Bool) (P : A → Prop) (ok : ∀ a, p a = true ↔ P a) (t : Tree A) :
    permits p t = true ↔ Shaped P t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      (xs.map (permits p)).all id = true ↔ ∀ x ∈ xs, Shaped P x) with
  | leaf a =>
    rw [permits,ok]; exact ⟨.leaf,fun h => by cases h; assumption⟩
  | tuple xs ih =>
    rw [permits,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun h => .tuple h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩
  | nil => simp
  | cons x xs ih tail => simp only [List.map_cons,List.all_cons,Bool.and_eq_true,id_eq,ih,tail,List.forall_mem_cons]

-- spec: gen.scope.tuple core.check.enter.tuple
theorem member (v : Shaped P t) (m : a ∈ leaves t) : P a := by
  induction v with
  | leaf h => rw [leaves,List.mem_singleton] at m; exact m.symm ▸ h
  | tuple _ _ ih =>
    rw [leaves,List.mem_flatten] at m
    obtain ⟨ys,src,h⟩ := m
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp src
    exact ih x i h

end Reference.Validity.ScopeTupleTree

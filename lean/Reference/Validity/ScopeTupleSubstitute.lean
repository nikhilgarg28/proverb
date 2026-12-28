import Reference.Validity.ScopeTupleDerive

/-! A generic component can itself be instantiated with a tuple. Expanding a successful abstract derivation with the actual implementations gives precisely the same witness as inferring the bound on the expanded type. -/
namespace Reference.Validity.ScopeTupleSubstitute
open ScopeTupleTree ScopeTupleDerive

variable {A B C : Type}

-- spec: gen.scope.tuple
def graft (f : A → Tree B) : Tree A → Tree B
  | .leaf x => f x
  | .tuple xs => .tuple (xs.map (graft f))

-- spec: gen.scope.tuple
theorem closed (P : B → Prop) (f : A → Tree B) (t : Tree A) :
    Shaped P (graft f t) ↔ Shaped (fun x => Shaped P (f x)) t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      (∀ y ∈ xs.map (graft f), Shaped P y) ↔ ∀ x ∈ xs, Shaped (fun a => Shaped P (f a)) x) with
  | leaf =>
    rw [graft]
    exact ⟨fun v => .leaf v,fun h => by cases h; assumption⟩
  | tuple xs ih =>
    rw [graft]
    constructor
    · intro h; cases h with
      | tuple size all => exact .tuple (by simpa using size) (ih.mp all)
    · intro h; cases h with
      | tuple size all => exact .tuple (by simpa using size) (ih.mpr all)
  | nil => simp
  | cons _ _ ih tail => simp only [List.map_cons,List.forall_mem_cons,ih,tail]

-- spec: gen.scope.tuple
theorem project_graft (g : B → C) (f : A → Tree B) (t : Tree A) :
    project g (graft f t) = graft (project g ∘ f) t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      (xs.map (graft f)).map (project g) = xs.map (graft (project g ∘ f))) with
  | leaf => rw [graft,graft]; rfl
  | tuple _ ih => rw [graft,project,graft,ih]
  | nil => rfl
  | cons x xs ih tail => simp only [List.map_cons,ih,tail]

-- spec: gen.scope.tuple
theorem generic (env : Table) (types : A → Tree Nat) (impls : A → Tree Instance)
    (t : Tree A) (ok : Shaped (fun a => Valid env (types a) (impls a)) t) :
    (stage env).check (graft types t) = .ok (graft impls t) := by
  rw [Stage.accepts]
  change Valid env (graft types t) (graft impls t)
  induction ok with
  | leaf h => rw [graft,graft]; exact h
  | @tuple xs arity _ ih =>
    rw [graft,graft]
    refine ⟨.tuple (by simpa using arity) ?_,?_⟩
    · intro y m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact (ih _ h).1
    · rw [project,List.map_map]
      exact congrArg Tree.tuple (List.map_congr_left (fun x h => (ih _ h).2))

-- spec: gen.scope.tuple
theorem same (env : Table) (types : A → Tree Nat) (impls : A → Tree Instance)
    (t : Tree A) (ok : Shaped (fun a => Valid env (types a) (impls a)) t)
    (direct : Valid env (graft types t) d) : d = graft impls t :=
  (stage env).unique direct ((Stage.accepts ..).mp (generic env types impls t ok))

end Reference.Validity.ScopeTupleSubstitute

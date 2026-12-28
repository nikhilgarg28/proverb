import Reference.Validity.ScopeTupleLocate
import Reference.Validity.ScopeTupleSubstitute

/-! A leaf describes one instantiated call, including names for the pre-call receiver and runtime result. Project the very same tree to each associated family. The key used to type a result is the key in that slot. No flattening occurs in the returned types. -/
namespace Reference.Validity.ScopeTupleResults
open ScopeTupleTree EntryMethod

-- spec: gen.scope.tuple core.check.enter.tuple
structure Part where
  id : Nat
  key : Key
  self : Nat
  value : Nat

-- spec: gen.scope.tuple core.check.enter.tuple
structure Result where
  keyType : Tree Nat
  keys : Tree Key
  inside : Tree Nat
  values : Tree Nat
  held : Tree Nat
  facts : Tree EntryOpen.Binding

-- spec: gen.scope.tuple core.check.enter.tuple
def fact (p : Part) : EntryOpen.Binding := .entered p.id p.key p.self p.value

variable (e : Env)

-- spec: gen.scope.tuple core.check.enter.tuple
def inside (p : Part) := e.inside p.id p.key
-- spec: gen.scope.tuple core.check.enter.tuple
def held (p : Part) := e.held p.id p.key

-- spec: gen.scope.tuple core.check.enter.tuple
def bind (t : Tree Part) : Result :=
  ⟨project (fun p => p.key.type) t,project Part.key t,project (inside e) t,
    project Part.value t,project (held e) t,project fact t⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def Valid (t : Tree Part) (o : Result) :=
  o.keyType = project Key.type o.keys ∧ o.keys = project Part.key t ∧
  o.inside = project (inside e) t ∧ o.values = project Part.value t ∧
  o.held = project (held e) t ∧ o.facts = project fact t

-- spec: gen.scope.tuple core.check.enter.tuple
theorem bound (t : Tree Part) (o : Result) : bind e t = o ↔ Valid e t o := by
  constructor
  · rintro rfl
    exact ⟨(compose Key.type Part.key t).symm,rfl,rfl,rfl,rfl,rfl⟩
  · rcases o with ⟨_,_,_,_,_,_⟩
    simp only [Valid]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [compose]; rfl

-- spec: gen.scope.tuple core.check.enter.tuple
def stage : Stage (Tree Part) Result Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (bind e t)) (Valid e)
    (fun t out => by rw [Except.ok.injEq,bound])

-- spec: gen.scope.tuple core.check.enter.tuple
theorem at_slot (h : Valid e t o) (m : At t ns p) :
    At o.keyType ns p.key.type ∧ At o.keys ns p.key ∧
    At o.inside ns (e.inside p.id p.key) ∧ At o.values ns p.value ∧
    At o.held ns (e.held p.id p.key) ∧ At o.facts ns (.entered p.id p.key p.self p.value) := by
  cases (bound ..).mpr h
  exact ⟨position (fun p : Part => p.key.type) m,position Part.key m,position (inside e) m,
    position Part.value m,position (held e) m,position fact m⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def Entered (predicate : Part → Prop) (t : Tree Part) := ∀ p ∈ leaves t, predicate p

-- spec: gen.scope.tuple core.check.enter.tuple
theorem all_entered (predicate : Part → Prop) (ts : List (Tree Part)) :
    Entered predicate (.tuple ts) ↔ ∀ x ∈ ts, Entered predicate x := by
  simp [Entered,leaves]
  exact ⟨fun h x m p n => h p x m n,fun h p x m n => h x m p n⟩

-- spec: gen.scope.tuple core.check.enter.tuple
theorem ordered (h : Valid e t o) :
    leaves o.keys = (leaves t).map Part.key ∧ leaves o.values = (leaves t).map Part.value ∧
    leaves o.held = (leaves t).map (held e) ∧ leaves o.facts = (leaves t).map fact := by
  cases (bound ..).mpr h
  exact ⟨projected ..,projected ..,projected ..,projected ..⟩

-- spec: gen.scope.tuple perm.tuple
theorem fungible {A V : Type} (t : Tree A) (part : A → Part) (snap : Nat → Nat → V)
    (a b : A → Nat) (same : ∀ p ∈ leaves t, snap (held e (part p)) (a p) = snap (held e (part p)) (b p)) :
    project (fun p => snap (held e (part p)) (a p)) t =
      project (fun p => snap (held e (part p)) (b p)) t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, (∀ p ∈ leaves x, snap (held e (part p)) (a p) = snap (held e (part p)) (b p)) →
        project (fun p => snap (held e (part p)) (a p)) x =
          project (fun p => snap (held e (part p)) (b p)) x) with
  | nil _ h => cases h
  | cons _ _ ih tail x h each =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ih each
    · exact tail x m each
  | leaf p =>
    rw [project,project,same p (by simp [leaves])]
  | tuple xs ih =>
    rw [project,project]
    refine congrArg Tree.tuple (List.map_congr_left fun x m => ih x m ?_)
    exact fun p mem => same p (by rw [leaves]; exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,mem⟩)

end Reference.Validity.ScopeTupleResults

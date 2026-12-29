import Reference.Validity.ScopeTupleTree

/-! Locate calls below a single held tuple. The path has one field index per tuple node, including nodes reached through a generic parameter. Two equal types or even equal keys in different positions still identify different calls. -/
namespace Reference.Validity.ScopeTupleLocate
open ScopeTupleTree

variable {A : Type}

-- spec: gen.scope.tuple core.check.enter.tuple
def walk : Tree A → List (List Nat × A)
  | .leaf a => [([],a)]
  | .tuple xs =>
    (xs.map walk).zipIdx.flatMap fun block =>
      block.1.map fun q => (block.2 :: q.1,q.2)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem located (t : Tree A) (ns : List Nat) (v : A) :
    (ns,v) ∈ walk t ↔ At t ns v := by
  induction t using Tree.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, ∀ ns, (ns,v) ∈ walk x ↔ At x ns v) generalizing ns with
  | nil _ m => cases m
  | cons _ _ ih tail x m =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ih _
    · exact tail x h _
  | leaf a =>
    rw [walk,List.mem_singleton]
    constructor
    · intro h; cases h; exact .here
    · intro h; cases h; rfl
  | tuple xs ih =>
    rw [walk,List.mem_flatMap]
    constructor
    · rintro ⟨⟨block,i⟩,idx,m⟩
      have e := List.mem_zipIdx_iff_getElem?.mp idx
      simp only [List.getElem?_map] at e
      obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨⟨path,b⟩,mem,eq⟩ := List.mem_map.mp m
      cases eq
      exact .child h ((ih x (List.mem_of_getElem? h) _).mp mem)
    · intro pos
      cases pos with
      | @child _ i x path _ idx atX =>
        refine ⟨(walk x,i),List.mem_zipIdx_iff_getElem?.mpr ?_,
          List.mem_map.mpr ⟨(path,v),(ih x (List.mem_of_getElem? idx) _).mpr atX,rfl⟩⟩
        simp [idx]

-- spec: gen.scope.tuple core.check.enter.tuple
theorem order (t : Tree A) : (walk t).map Prod.snd = leaves t := by
  induction t using Tree.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, (walk x).map Prod.snd = leaves x) with
  | leaf => rw [walk,leaves]; rfl
  | tuple xs ih =>
    rw [walk,leaves,List.map_flatMap]
    simp only [List.map_map,Function.comp_def]
    have eq : (xs.map walk).zipIdx.map (fun block => block.1.map Prod.snd) =
        xs.map leaves := by
      rw [show (fun block : List (List Nat × A) × Nat => block.1.map Prod.snd) =
        (fun ys => List.map Prod.snd ys) ∘ Prod.fst from rfl,← List.map_map,List.zipIdx_map_fst,
        List.map_map]
      exact List.map_congr_left (fun x m => ih x m)
    exact congrArg List.flatten eq
  | nil _ h => cases h
  | cons _ _ ih tail _ m =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ih
    · exact tail _ h

-- spec: gen.scope.tuple core.check.enter.tuple
theorem same_slot (h : (ns,a) ∈ walk t) (k : (ns,b) ∈ walk t) : a = b :=
  unique ((located ..).mp h) ((located ..).mp k)

-- spec: gen.scope.tuple core.check.enter.tuple
def place (root : SepPath.Place) (ns : List Nat) : SepPath.Place :=
  ⟨root.root,root.path ++ ns.map SepPath.Step.field⟩

-- spec: gen.scope.tuple core.check.enter.tuple
theorem different (root : SepPath.Place) (ne : p ≠ q) : place root p ≠ place root q := by
  intro eq
  have fields := List.append_cancel_left (congrArg SepPath.Place.path eq)
  let index : SepPath.Step → Nat := fun | .field i => i | _ => 0
  apply ne
  have inv : index ∘ SepPath.Step.field = id := rfl
  simpa only [List.map_map,inv,List.map_id] using congrArg (List.map index) fields

end Reference.Validity.ScopeTupleLocate

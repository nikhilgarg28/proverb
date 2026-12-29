import Reference.Validity.SepPair

/-! Generate exactly the required goals in a given pair
order. A permutation is useful for reasoning about coverage and
safety. An explicit proof list is always checked at its own order. -/
namespace Reference.Validity.SepPlan
open SepPath SepPair SepFootprint

-- spec: core.check.apart values.exclusive.elements elab.element
inductive Demands : List Pair → List Goal → Prop where
  | nil : Demands [] []
  | cons : Requires p q → Demands ps gs → Demands (p :: ps) (q.toList ++ gs)

-- spec: core.check.apart values.exclusive.elements elab.element
def run : List Pair → Except Unit (List Goal)
  | [] => .ok []
  | p :: ps => do
    let q ← resolve p
    return q.toList ++ (← run ps)

-- spec: core.check.apart values.exclusive.elements elab.element
theorem planned (ps : List Pair) (gs : List Goal) :
    run ps = .ok gs ↔ Demands ps gs := by
  constructor
  · induction ps generalizing gs with
    | nil => intro h; cases h; exact .nil
    | cons p ps ih =>
      simp only [run,bind_ok,resolved,pure,Except.pure,Except.ok.injEq]
      rintro ⟨_,a,_,b,rfl⟩; exact .cons a (ih _ b)
  · intro h
    induction h with
    | nil => rfl
    | cons a _ ih => rw [run,(resolved ..).mpr a,ih]; rfl

-- spec: core.check.apart values.exclusive.elements elab.element
def stage := Stage.ofDecision run Demands planned

-- spec: core.check.apart
theorem concatenate (left : Demands ps gs) (right : Demands qs hs) :
    Demands (ps ++ qs) (gs ++ hs) := by
  induction left with
  | nil => exact right
  | cons p _ ih => rw [List.cons_append,List.append_assoc]; exact .cons p ih

-- spec: core.check.apart
theorem split (h : Demands (ps ++ qs) gs) :
    ∃ xs ys, Demands ps xs ∧ Demands qs ys ∧ gs = xs ++ ys := by
  induction ps generalizing gs with
  | nil => exact ⟨[],_,.nil,h,rfl⟩
  | cons p ps ih =>
    cases h with
    | cons a b =>
      obtain ⟨_,_,l,r,rfl⟩ := ih b
      exact ⟨_,_,.cons a l,r,(List.append_assoc ..).symm⟩

-- spec: core.check.apart values.exclusive.elements elab.element
theorem position (h : Demands (ps ++ p :: qs) gs) :
    ∃ xs q ys, Demands ps xs ∧ Requires p q ∧ Demands qs ys ∧
      gs = xs ++ (q.toList ++ ys) := by
  obtain ⟨_,_,l,r,rfl⟩ := split h
  cases r with | cons a b => exact ⟨_,_,_,l,a,b,rfl⟩

-- spec: core.check.apart
theorem reorder (perm : List.Perm ps qs) (h : Demands ps gs) :
    ∃ hs, Demands qs hs ∧ List.Perm gs hs := by
  induction perm generalizing gs with
  | nil => exact ⟨_,h,.refl _⟩
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      obtain ⟨_,ok,p⟩ := ih b
      exact ⟨_,.cons a ok,p.append_left _⟩
  | swap =>
    cases h with
    | cons a b =>
      cases b with
      | cons c d =>
        exact ⟨_,.cons c (.cons a d),List.perm_append_comm_assoc ..⟩
  | trans _ _ l r =>
    obtain ⟨_,g,p⟩ := l h
    obtain ⟨_,ok,q⟩ := r g
    exact ⟨_,ok,p.trans q⟩

-- spec: core.check.apart
theorem denied (perm : List.Perm ps qs) (h : stage.check ps = .error ()) :
    stage.check qs = .error () := by
  rw [Stage.errors] at *
  rintro ⟨_,ok⟩
  obtain ⟨_,p,_⟩ := reorder perm.symm ok
  exact h ⟨_,p⟩

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields values.exclusive
theorem safe (v : Valuation) (h : Demands ps gs) (trueGoals : ∀ g ∈ gs, Holds v g)
    (m : p ∈ ps) (touch : Share v p.1.place p.2.place) : Shared p := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem m
  obtain ⟨_,q,_,_,req,_,rfl⟩ := position h
  apply protected_pair v req _ touch
  intro g member
  apply trueGoals
  exact List.mem_append_right _ (List.mem_append_left _ (by cases q <;> simp_all))

end Reference.Validity.SepPlan

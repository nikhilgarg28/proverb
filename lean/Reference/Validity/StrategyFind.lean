import Reference.Validity.StrategyTerm

/-! The first successful application of a supplied function. An if
exposes its condition, yes branch and no branch in that order. This
is ordinary find. The special condition priority of split is separate. -/
namespace Reference.Validity.StrategyFind
open StrategyTerm
variable {A B R : Type}

-- spec: logic.strategy.steps
def order : Tree A B → List (Tree A B)
  | .leaf a => [.leaf a]
  | .pair op l r => .pair op l r :: (order l ++ order r)
  | .fork k c a b => .fork k c a b :: (order c ++ order a ++ order b)

-- spec: logic.strategy.steps
inductive First (f : A → Option R) : List A → Option R → Prop where
  | empty : First f [] none
  | found : f a = some r → First f (a :: xs) (some r)
  | skip : f a = none → First f xs r → First f (a :: xs) r

-- spec: logic.strategy.steps
def next (a : Option R) (b : Unit → Option R) : Option R :=
  match a with
  | some r => some r
  | none => b ()

-- spec: logic.strategy.steps
theorem append (f : A → Option R) (xs ys : List A) (x y : Option R)
    (l : First f xs x) (r : First f ys y) : First f (xs ++ ys) (next x (fun _ => y)) := by
  induction l with
  | empty => exact r
  | found h => exact .found h
  | skip no _ ih => exact .skip no ih

-- spec: logic.strategy.steps
theorem root (f : A → Option R) (a : A) (xs : List A) (more : Unit → Option R)
    (h : First f xs (more ())) : First f (a :: xs) (next (f a) more) := by
  cases eq : f a with
  | none => exact .skip eq h
  | some => exact .found eq

-- spec: logic.strategy.steps
theorem unique (f : A → Option R) (xs : List A) (x y : Option R)
    (l : First f xs x) (r : First f xs y) : x = y := by
  induction l generalizing y with
  | empty => cases r; rfl
  | found h => cases r <;> simp_all
  | skip no _ ih =>
    cases r with
    | found h => rw [no] at h; contradiction
    | skip _ r => exact ih _ r

-- spec: logic.strategy.steps
def seek (f : Tree A B → Option R) : Tree A B → Option R
  | .leaf a => f (.leaf a)
  | .pair op l r => next (f (.pair op l r)) fun _ => next (seek f l) fun _ => seek f r
  | .fork k c a b => next (f (.fork k c a b)) fun _ =>
      next (seek f c) fun _ => next (seek f a) fun _ => seek f b

-- spec: logic.strategy.steps
theorem first (f : Tree A B → Option R) (t : Tree A B) :
    First f (order t) (seek f t) := by
  induction t with
  | leaf a =>
    rw [order,seek]
    cases h : f (.leaf a) with
    | none => exact .skip h .empty
    | some => exact .found h
  | pair op l r left right =>
    rw [order,seek]
    exact root _ _ _ _ (append _ _ _ _ _ left right)
  | fork k c a b hc ha hb =>
    rw [order,seek,List.append_assoc]
    exact root _ _ _ _ (append _ _ _ _ _ hc (append _ _ _ _ _ ha hb))

-- spec: logic.strategy.steps
theorem found (f : Tree A B → Option R) (t : Tree A B) (out : Option R) :
    seek f t = out ↔ First f (order t) out :=
  ⟨fun h => h ▸ first f t,unique _ _ _ _ (first f t)⟩

-- spec: logic.strategy.steps
theorem none_iff (f : Tree A B → Option R) (t : Tree A B) :
    seek f t = none ↔ ∀ a ∈ order t, f a = none := by
  rw [found]
  generalize order t = xs
  induction xs with
  | nil => exact ⟨fun _ _ m => by contradiction,fun _ => .empty⟩
  | cons a xs ih =>
    simp only [List.forall_mem_cons,← ih]
    constructor
    · intro h; cases h with | skip no rest => exact ⟨no,rest⟩
    · exact fun h => .skip h.1 h.2

-- spec: logic.strategy.steps
theorem origin (f : Tree A B → Option R) (t : Tree A B) (r : R) (h : seek f t = some r) :
    ∃ a ∈ order t, f a = some r := by
  rw [found] at h
  generalize order t = xs at *
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases h with
    | found yes => exact ⟨a,.head _,yes⟩
    | skip _ more =>
      obtain ⟨b,mem,eq⟩ := ih more
      exact ⟨b,.tail _ mem,eq⟩

-- spec: logic.strategy.steps
def stage (f : Tree A B → Option R) : Stage (Tree A B) (Option R) Empty :=
  ⟨fun t => First f (order t),fun _ _ => False,fun t => .ok (seek f t),
    fun t out => by simp only [Except.ok.injEq,found],fun _ e => nomatch e⟩

end Reference.Validity.StrategyFind

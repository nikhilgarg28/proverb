import Reference.Validity.VersionPath

/-! An expression spine retains all resolved nonlocal syntax as rigid
nodes. Each read of a free local carries its full field path. No
simplification or proof search takes place during substitution. -/
namespace Reference.Validity.VersionRead
open VersionPath

-- spec: logic.version fn.capture.about fn.capture.fact
inductive Tree (A : Type) where
  | rigid (key : Nat)
  | ref (a : A)
  | app (left right : Tree A)
  deriving DecidableEq

variable {A B C : Type}

-- spec: logic.version fn.capture.about fn.capture.fact
def refs : Tree A → List A
  | .rigid _ => []
  | .ref a => [a]
  | .app f x => refs f ++ refs x

-- spec: logic.version fn.capture.about fn.capture.fact
def subst (f : A → B) : Tree A → Tree B
  | .rigid i => .rigid i
  | .ref a => .ref (f a)
  | .app l r => .app (subst f l) (subst f r)

-- spec: logic.version fn.capture.about fn.capture.fact
theorem agree (f g : A → B) (x : Tree A) :
    subst f x = subst g x ↔ ∀ p ∈ refs x, f p = g p := by
  induction x with
  | rigid | ref => simp [subst,refs]
  | app _ _ l r => rw [subst,subst,Tree.app.injEq,l,r,refs,List.forall_mem_append]

-- spec: fn.capture.about fn.capture.fact
theorem compose (f : A → B) (g : B → C) (x : Tree A) :
    subst g (subst f x) = subst (g ∘ f) x := by
  induction x <;> simp_all only [subst,Function.comp_apply]

-- spec: logic.version fn.capture.fact
abbrev Statement := Tree (Place × Nat)

-- spec: logic.version fn.capture.fact
def read (v : Versions) (x : Tree Place) := subst (fun p => (p,v p)) x

-- spec: logic.version fn.capture.fact
theorem current (old now : Versions) (x : Tree Place) :
    read old x = read now x ↔ ∀ p ∈ refs x, old p = now p := by
  simp only [read,agree,Prod.mk.injEq,true_and]

-- spec: logic.version fn.capture.fact
theorem survives (v : Versions) (ws : List Place) (x : Tree Place) :
    read (run v ws) x = read v x ↔ ∀ p ∈ refs x, ∀ w ∈ ws, ¬Overlap w p := by
  simp only [current,unchanged]

-- spec: logic.version
theorem across_paths (v : Versions) (paths : List (List Place)) (x : Tree Place) :
    (∀ ws ∈ paths, read (run v ws) x = read v x) ↔
      ∀ w ∈ paths.flatten, ∀ p ∈ refs x, ¬Overlap w p := by
  constructor
  · intro h w m p occurs
    obtain ⟨ws,f,g⟩ := List.mem_flatten.mp m
    exact (survives ..).mp (h ws f) p occurs w g
  · intro h ws m
    exact (survives ..).mpr (fun p g w f => h w (List.mem_flatten.mpr ⟨_,m,f⟩) p g)

-- spec: logic.version
theorem sibling_history (v : Versions) (i : Nat) (base : List Nat) (diff : a ≠ b)
    (paths : List (List Place)) (x : Tree Place)
    (writes : ∀ w ∈ paths.flatten, ∃ s, w = ⟨i,base ++ a :: s⟩)
    (reads : ∀ p ∈ refs x, ∃ s, p = ⟨i,base ++ b :: s⟩) :
    ∀ ws ∈ paths, read (run v ws) x = read v x := by
  apply (across_paths ..).mpr
  intro w m p r
  obtain ⟨s,rfl⟩ := writes w m
  obtain ⟨t,rfl⟩ := reads p r
  exact sibling base s t diff i

end Reference.Validity.VersionRead

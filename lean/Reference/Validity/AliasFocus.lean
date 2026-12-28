import Reference.Validity.AliasGuard

/-! A typed projection into storage. The equations say that putting a value at the focus reads it back, that writing back the same value is inert and that only the last put matters. Two projections can be independent, or one can be a part of the other. -/
namespace Reference.Validity.AliasFocus
-- spec: values.alias values.alias.fixed
structure Lens (S T : Type) where
  get : S → T
  put : S → T → S
  written : ∀ s x, get (put s x) = x
  same : ∀ s, put s (get s) = s
  last : ∀ s x y, put (put s x) y = put s y

variable {S T U : Type}

-- spec: values.alias values.alias.fixed
def whole (S : Type) : Lens S S := ⟨id,fun _ x => x,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

-- spec: values.alias values.alias.fixed
def first (S T : Type) : Lens (S × T) S :=
  ⟨Prod.fst,fun s x => (x,s.2),fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

-- spec: values.alias values.alias.fixed
def second (S T : Type) : Lens (S × T) T :=
  ⟨Prod.snd,fun s x => (s.1,x),fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

-- spec: values.alias values.alias.fixed
def part (parent : Lens S T) (child : Lens T U) : Lens S U where
  get s := child.get (parent.get s)
  put s x := parent.put s (child.put (parent.get s) x)
  written s x := by rw [parent.written,child.written]
  same s := by rw [child.same,parent.same]
  last s x y := by rw [parent.written,child.last,parent.last]

-- spec: values.alias values.alias.fixed core.check.hold
theorem write_through (parent : Lens S T) (child : Lens T U) (s : S) (x : U) :
    (part parent child).put s x = parent.put s (child.put (parent.get s) x) ∧
    parent.get ((part parent child).put s x) = child.put (parent.get s) x :=
  ⟨rfl,parent.written ..⟩

-- spec: values.alias values.alias.fixed
def Independent (p : Lens S T) (q : Lens S U) := ∀ s x, q.get (p.put s x) = q.get s

-- spec: values.alias values.alias.fixed
theorem siblings (S T : Type) : Independent (first S T) (second S T) ∧
    Independent (second S T) (first S T) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

-- spec: values.alias values.alias.fixed core.check.hold
theorem nested (p : Lens S T) (q : Lens T U) (r : Lens S W)
    (h : Independent p r) : Independent (part p q) r := fun _ _ => h _ _

end Reference.Validity.AliasFocus

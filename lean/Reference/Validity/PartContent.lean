import Reference.Validity.PartCover

/-! Snapshot expressions keep update, splice and projection distinct.
A read of a field of a record update reduces to the new value or the
unchanged sibling. Projection through a symbolic list update is a
separate equality obligation, even at the same symbolic index. -/
namespace Reference.Validity.PartContent
open BundleIndex PartCover
open BundleAlias (Length)

-- spec: core.check.call.part core.check.element
inductive Expr where
  | var (name : Nat)
  | field (p : Expr) (f : Nat)
  | elements (p : Expr)
  | index (xs : Expr) (i : Term)
  | interval (xs : Expr) (a b : Term)
  | put (p : Expr) (f : Nat) (val : Expr)
  | set (p : Expr) (i : Term) (val : Expr)
  | splice (p : Expr) (a b : Term) (val : Expr)

-- spec: core.check.call.part
def field : Expr → Nat → Expr
  | .put p f y,g => if f = g then y else field p g
  | x,g => .field x g

-- spec: core.check.call.part
theorem changed (p y : Expr) (f : Nat) : field (.put p f y) f = y := by
  simp [field]

-- spec: core.check.call.part
theorem sibling (p y : Expr) (f g : Nat) (ne : f ≠ g) :
    field (.put p f y) g = field p g := by simp [field,ne]

-- spec: core.check.call.part core.check.element
def list (n : Option Length) (p : Expr) : Expr :=
  if n.isSome then .elements p else p

-- spec: core.check.call.part core.check.element
def range (n : Option Length) (p : Expr) (a b : Term) : Expr :=
  if covers n a b then list n p else .interval (list n p) a b

-- spec: core.check.call.part core.check.element
theorem whole {n : Option Length} (p : Expr) {a b : Term} (h : Whole n a b) :
    range n p a b = .elements p := by
  rw [range,ite_eq_left ((covering ..).mpr h)]
  obtain ⟨_,rfl,_⟩ := h
  rfl

-- spec: core.check.call.part core.check.element
theorem ordinary {n : Option Length} (p : Expr) {a b : Term} (h : ¬ Whole n a b) :
    range n p a b = .interval (list n p) a b := by
  simp [range,covering,h]

-- spec: core.check.element core.check.call.part
theorem direct (p : Expr) (n : Length) :
    range (some n) p (.literal 0) (BundleAlias.upper n) = .elements p :=
  whole p ⟨n,rfl,rfl,rfl⟩

-- spec: core.check.element core.check.call.part
theorem nested (p : Expr) (n : Length) (a b : Term) :
    range none (range (some n) p (.literal 0) (BundleAlias.upper n)) a b =
      .interval (.elements p) a b := by rw [direct]; rfl

-- spec: core.check.element core.check.call.part
def instantiate (f : Term → Term) : Expr → Expr
  | .var i => .var i
  | .field p i => .field (instantiate f p) i
  | .elements p => .elements (instantiate f p)
  | .index p i => .index (instantiate f p) (f i)
  | .interval p a b => .interval (instantiate f p) (f a) (f b)
  | .put p i v => .put (instantiate f p) i (instantiate f v)
  | .set p i v => .set (instantiate f p) (f i) (instantiate f v)
  | .splice p a b v => .splice (instantiate f p) (f a) (f b) (instantiate f v)

-- spec: core.check.element core.check.call.part
theorem once (n : Option Length) (a b : Term) (p : Expr) (f : Term → Term)
    (no : ¬ Whole n a b) :
    instantiate f (range n p a b) = .interval (list n (instantiate f p)) (f a) (f b) := by
  rw [ordinary _ no]
  cases n <;> rfl

-- spec: core.check.element core.check.call.part
theorem after_substitution (n : Nat) (k : Nat) (p : Expr) :
    let f : Term → Term := fun t => if t = .other k then .literal n else t
    instantiate f (range (some (.literal n)) p (.literal 0) (.other k)) ≠
      range (some (.literal n)) (instantiate f p) (.literal 0) (.literal n) := by
  intro f
  rw [once _ _ _ _ _ (by simp [Whole,BundleAlias.upper]),whole _ (a := .literal 0) (b := .literal n)
    (n := some (.literal n)) ⟨_,rfl,rfl,rfl⟩]
  intro h; cases h

end Reference.Validity.PartContent

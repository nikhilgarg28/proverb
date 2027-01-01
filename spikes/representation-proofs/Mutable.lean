import Structural
/- Mutable projections, composition, and structural recovery. -/
namespace Repr
open Proverb.Machine Proverb.Machine.Transport
variable {R : Type} {a b c : Code R}

/-- The source may be a refinement of the original source (the values
    from which this particular loan can start or resume). -/
structure Lens (a b : Code R) where
  get : a.X → b.X
  put : a.X → b.X → a.X
  image : ∀ x, a.mask x = b.mask (get x)
  keeps : ∀ x, a.parts x = b.parts (get x)
  unchanged : ∀ x, put x (get x) = x
  readback : ∀ x y, get (put x y) = y
  last : ∀ x y z, put (put x y) z = put x z

namespace Lens
theorem forward (v : Lens a b) (x : a.X) : Maps a b x (v.get x) :=
  ⟨by rw [v.image]; exact fun _ h => h,v.keeps x⟩
theorem backward (v : Lens a b) (x : a.X) (y : b.X) : Maps b a y (v.put x y) := by
  constructor
  · rw [v.image,v.readback]; exact fun _ h => h
  · rw [v.keeps,v.readback]

def compose (v : Lens a b) (u : Lens b c) : Lens a c where
  get x := u.get (v.get x)
  put x z := v.put x (u.put (v.get x) z)
  image x := (v.image x).trans (u.image _)
  keeps x := (v.keeps x).trans (u.keeps _)
  unchanged x := by rw [u.unchanged,v.unchanged]
  readback x z := by rw [v.readback,u.readback]
  last x y z := by rw [v.readback,u.last,v.last]

/-- The unchanged metadata from the underlying object survives every edit. -/
def hide (a : Code R) (X : Type) : Lens (a.pair (.pureField X)) a where
  get x := x.1
  put x y := (y,x.2)
  image _ := List.append_nil _
  keeps _ := List.append_nil _
  unchanged _ := rfl
  readback _ _ := rfl
  last _ _ _ := rfl

/-- Arbitrary finite edit traces, even when y changes protected parts. -/
theorem edits (v : Lens a b) (x : a.X) (ys : List b.X) (y : b.X) :
    (ys ++ [y]).foldl v.put x = v.put x y := by
  induction ys generalizing x with
  | nil => rfl
  | cons z zs ih => simp only [List.cons_append,List.foldl_cons,ih,v.last]

/-- Turn the lens into the exact whole-value replacement condition for
    the Proverb machine. The default is unreachable for a well-typed y. -/
theorem writable {K : Type} [DecidableEq K] (t : Table K R) (i j : K)
    (F : Family) (stake : R → Holding F) (cs : ∀ n, Corp t.machine F n)
    (v : Lens (t.code i) (t.code j)) (x : (t.code i).X) :
    ∃ put, CanWrite (t.policy F stake cs) i j (fun a => Sigma.mk i a) (Sigma.mk i x) put ∧
      ∀ y, put (Sigma.mk i x) (Sigma.mk j y) = v.put x y := by
  let back := fun (_ : t.Val) (y : t.Val) =>
    if h : y.1 = j then v.put x (h ▸ y.2) else x
  refine ⟨back,?_,fun y => by simp [back]⟩
  rintro ⟨k,y⟩ (eq : k = j)
  subst k
  have maps := v.forward (v.put x y)
  rw [v.readback] at maps
  have g := (t.bridge F stake cs i j _ _).mp maps
  have e : back (Sigma.mk i x) (Sigma.mk j y) = v.put x y := by simp [back]
  rw [e]
  exact ⟨g, congrArg sparse ((v.image (v.put x y)).trans (congrArg (t.code j).mask (v.readback x y)))⟩

/-- The two orders give the same owner snapshot. An edit of either field
    may replace its own permissions but cannot take the other field's. -/
def left (v : Lens a (b.pair c)) (x : a.X) (y : b.X) :=
  v.put x (y,(v.get x).2)
def right (v : Lens a (b.pair c)) (x : a.X) (z : c.X) :=
  v.put x ((v.get x).1,z)
theorem commute (v : Lens a (b.pair c)) (x : a.X) (y : b.X) (z : c.X) :
    v.left (v.right x z) y = v.right (v.left x y) z := by
  simp only [left,right,v.readback,v.last]

/-- The immutable remainder is carried in the owner, even after a sequence
    of projected replacements. -/
theorem leftParts (v : Lens a (b.pair c)) (x : a.X) (y : b.X) :
    a.parts (v.left x y) = b.parts y ++ c.parts (v.get x).2 := by
  rw [v.keeps,left,v.readback]
end Lens

namespace BasisKit
open Proverb.Coerce
variable {B : Basis} {src dst : Shape B} {n : Nat}
abbrev Eligible (src dst : Shape B) (n : Nat) :=
  {x : atCount src n // Takes src dst x.val}
def eligible (k : BasisKit B R) (src dst : Shape B) (n : Nat) :=
  (k.run src n).refine (fun x => Takes src dst x.val)

/-- 'takes' supplies a unique target at the same logical extent. -/
theorem viewExists (x : Eligible src dst n) :
    ∃ y : atCount dst n, Same src dst x.val.val y.val := by
  obtain ⟨y,h⟩ := x.property
  exact ⟨⟨y,(congrArg List.length h).symm.trans x.val.property⟩,h⟩

/-- 'returns' is only required at a reachable extent. -/
theorem putExists (ret : ReturnsAt src dst) (seed : Eligible src dst n)
    (y : atCount dst n) : ∃ x : Eligible src dst n, Same src dst x.val.val y.val := by
  obtain ⟨x,h⟩ := ret y.val ⟨seed.val.val,seed.val.property.trans y.property.symm⟩
  exact ⟨⟨⟨x,(congrArg List.length h).trans y.property⟩,y.val,h⟩,h⟩

noncomputable def structural (k : BasisKit B R) (ret : ReturnsAt src dst)
    (seed : Eligible src dst n) : Lens (k.eligible src dst n) (k.run dst n) := by
  let g := fun x : Eligible src dst n => (viewExists x).choose
  let p := fun y : atCount dst n => (putExists ret seed y).choose
  have hg : ∀ x : Eligible src dst n, Same src dst x.val.val (g x).val :=
    fun x => (viewExists x).choose_spec
  have hp : ∀ y : atCount dst n, Same src dst (p y).val.val y.val :=
    fun y => (putExists ret seed y).choose_spec
  exact {
    get := g
    put := fun _ y => p y
    image := fun x => congrArg (List.flatMap k.pattern) (hg x)
    keeps := fun x => congrArg (List.flatMap k.parts) (hg x)
    unchanged := fun x => Subtype.ext (Subtype.ext (src.inj _ _ ((hp (g x)).trans (hg x).symm)))
    readback := fun _ y => Subtype.ext (parts_one (hg (p y)) (hp y))
    last := fun _ _ _ => rfl
  }
end BasisKit
end Repr

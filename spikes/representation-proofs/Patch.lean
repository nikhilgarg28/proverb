import Mutable

namespace Repr
open Proverb.Machine
variable {R : Type} {a l f r : Code R} {V : Values}

/-- One contiguous projection, with typed left and right frames. The
    owner type can change boundaries through a composed lens. -/
abbrev Field (a l f r : Code R) := Lens a (l.pair (f.pair r))
def edit (v : Field a l f r) (x : a.X) (y : f.X) :=
  v.put x ((v.get x).1,y,(v.get x).2.2)

theorem partsFlow (v : Field a l f r) (x : a.X) (y : f.X) :
    a.parts x = l.parts (v.get x).1 ++ (f.parts (v.get x).2.1 ++ r.parts (v.get x).2.2) ∧
    a.parts (edit v x y) = l.parts (v.get x).1 ++ (f.parts y ++ r.parts (v.get x).2.2) := by
  exact ⟨v.keeps x, (v.keeps _).trans (congrArg (l.pair (f.pair r)).parts (v.readback x _))⟩

theorem outside (b : Block V) (p k n : Nat) (bs : Image)
    (sep : k+n ≤ p ∨ p + bs.length ≤ k) :
    (b.poke p bs).read k n = b.read k n := by
  apply List.ext_getElem (by simp [Block.read_length])
  intro i _ hi
  rw [Block.read_length] at hi
  rw [Block.read_get,Block.read_get]
  exact Block.poke_outside _ _ _ _ (by omega)

/-- Decompose at physical boundaries, retaining the actual bytes,
    including arbitrary padding, in both untouched pieces. -/
theorem segments (b : Block V) (off : Nat) (p q : Mask) :
    Fits (p ++ q) (b.read off (p.length + q.length)) ↔
    Fits p (b.read off p.length) ∧ Fits q (b.read (off + p.length) q.length) := by
  rw [Block.read_append, split]
  have e := Block.read_length b off p.length
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),List.nil_append]

theorem triple (b : Block V) (off : Nat) (l f r : Code R)
    (x : l.X) (z : f.X) (w : r.X) :
    Fits (l.mask x ++ (f.mask z ++ r.mask w)) (b.read off (l.n + (f.n + r.n))) ↔
    Fits (l.mask x) (b.read off l.n) ∧
    Fits (f.mask z) (b.read (off + l.n) f.n) ∧
    Fits (r.mask w) (b.read (off + l.n + f.n) r.n) := by
  have h := segments b off (l.mask x) (f.mask z ++ r.mask w)
  have k := segments b (off + l.n) (f.mask z) (r.mask w)
  simp only [List.length_append,l.width,f.width,r.width] at h k
  rw [h,k]

theorem editFits (v : Field a l f r) (x : a.X) (y : f.X) (b : Block V)
    (off : Nat) (h : Fits (a.mask x) (b.read off a.n)) (bs : Image) (ok : Fits (f.mask y) bs) :
    Fits (a.mask (edit v x y)) ((b.poke (off+l.n) bs).read off a.n) := by
  have width : a.n = l.n + (f.n + r.n) := (v.forward x).size
  have n : bs.length = f.n := (length ok).symm.trans (f.width y)
  rw [v.image,width] at h
  obtain ⟨before,_,after⟩ := (triple b off l f r _ _ _).mp h
  rw [v.image, edit, v.readback, width]
  apply (triple _ off l f r (v.get x).1 y (v.get x).2.2).mpr
  rw [outside b _ off l.n bs (.inl (Nat.le_refl _)),
      outside b _ (off+l.n+f.n) r.n bs (.inr (by omega))]
  exact ⟨before, by rw [← n,Block.read_poke]; exact ok, after⟩

theorem editStep (v : Field a l f r) (x : a.X) (y : f.X)
    {m : Mem V} {b : Block V} {i off : Nat} (live : m.live i = some b)
    (bounds : off + a.n ≤ b.size) (h : Fits (a.mask x) (b.read off a.n))
    (bs : Image) (ok : Fits (f.mask y) bs) :
    let p := off + l.n
    let b' := b.poke p bs
    Raw.Step m.raw (.write ⟨i,p⟩ bs 1) .unit (m.set i b').raw ∧
    Fits (a.mask (edit v x y)) (b'.read off a.n) ∧
    (∀ j, j < p ∨ p + f.n ≤ j → b'.bytes j = b.bytes j) ∧
    v.get (edit v x y) = ((v.get x).1,y,(v.get x).2.2) := by
  have n : bs.length = f.n := (length ok).symm.trans (f.width y)
  have sz : a.n = l.n + (f.n + r.n) := (v.forward x).size
  exact ⟨Block.poke_step live (by omega), editFits v x y b off h bs ok,
    fun j hj => Block.poke_outside _ _ _ j (by rw [n]; exact hj), v.readback _ _⟩

/-- Physical disjointness and logical disjointness are distinct. The
    second interval counts protected occurrences even at zero byte size. -/
structure Span where
  off : Nat
  bytes : Nat
  first : Nat
  count : Nat
def Apart (p q : Span) :=
  (p.off+p.bytes ≤ q.off ∨ q.off+q.bytes ≤ p.off) ∧
  (p.first+p.count ≤ q.first ∨ q.first+q.count ≤ p.first)
theorem noAlias (p : Span) (h : p.bytes > 0 ∨ p.count > 0) : ¬ Apart p p := by
  unfold Apart
  omega
theorem physicallyIndependent {p q : Span} (apart : Apart p q) (b : Block V)
    (x y : Image) (hx : x.length = p.bytes) (hy : y.length = q.bytes) :
    (b.poke p.off x).poke q.off y = (b.poke q.off y).poke p.off x :=
  b.poke_comm _ _ _ _ (by rw [hx,hy]; exact apart.1)
end Repr

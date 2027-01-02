import Proverb.Coerce
import Proverb.CoreSpec.ImagePieces

/-!
Coercion requires more than directional image proofs. A visible record
presents a single canonical product of its field parts. This module
constructs the old Coerce.Ty and derives its laws from two independently
given presentations of that product. Empty arrays still use Coerce.arr.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine

/-- A record has a construction for every combination of field parts.
The round trips forbid throwing away an arbitrary history. -/
structure Whole (A K : Type) where
  key : A → K
  build : K → A
  value : ∀ x, build (key x) = x
  complete : ∀ k, key (build k) = k

variable {A B K U V : Type} {S : Setting} {D : Type}

def Whole.identity (A : Type) : Whole A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Whole.fields (a : Whole A K) (b : Whole B U) : Whole (A × B) (K × U) where
  key x := (a.key x.1, b.key x.2)
  build k := (a.build k.1, b.build k.2)
  value x := by simp [a.value, b.value]
  complete k := by simp [a.complete, b.complete]

theorem Whole.injective (a : Whole A K) (x y : A) (eq : a.key x = a.key y) : x = y :=
  (a.value x).symm.trans ((congrArg a.build eq).trans (a.value y))

theorem Whole.history (v : V) (a : Whole (V × Nat) V) (erase : ∀ x, a.key x = x.1) : False := by
  have same := a.injective (v,0) (v,1) (by rw [erase, erase])
  have : (0 : Nat) = 1 := congrArg Prod.snd same
  contradiction

/-- Equality of the canonical parts only implies image preservation
after both projections have been certified against the same storage
interpretation. An arbitrary bijection cannot establish this premise. -/
structure Presents (a : Whole A K) (storage : A → Piece S D) (part : K → Piece S D) : Prop where
  forward : ∀ x, PieceProof (storage x) (part (a.key x))
  backward : ∀ x, PieceProof (part (a.key x)) (storage x)

variable {a : Whole A K} {b : Whole B K} {left : A → Piece S D}
  {right : B → Piece S D} {part : K → Piece S D}

theorem Presents.identity (storage : A → Piece S D) :
    Presents (Whole.identity A) storage storage :=
  ⟨fun _ => .identity _, fun _ => .identity _⟩

theorem Presents.fields {c : Whole B U} {other : U → Piece S D}
    (x : Presents a left part) (y : Presents c right other) :
    Presents (a.fields c) (fun v => (left v.1).join (right v.2))
      (fun k => (part k.1).join (other k.2)) :=
  ⟨fun v => (x.forward v.1).fields (y.forward v.2),
   fun v => (x.backward v.1).fields (y.backward v.2)⟩

/-- The length stays in the type, including for arrays of zero-sized
owners. Both maps act on actual elements, never on byte extents. -/
abbrev Fixed (A : Type) (n : Nat) := {xs : List A // xs.length = n}

def Whole.array (src : Whole A K) (n : Nat) : Whole (Fixed A n) (Fixed K n) where
  key xs := ⟨xs.val.map src.key, by simp [xs.property]⟩
  build ks := ⟨ks.val.map src.build, by simp [ks.property]⟩
  value xs := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def, src.value]
  complete ks := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def, src.complete]

private theorem mapPieces {f g : A → Piece S D} (step : ∀ x, PieceProof (f x) (g x))
    (xs : List A) : PerElement (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (step x) ih

/-- Lifting needs a presentation at the element type even at length
zero. No equality of strides, or alignment for a borrow, follows from
an empty pack. Those checks remain separate. -/
theorem Presents.array (src : Presents a left part) (n : Nat) :
    Presents (a.array n)
      (fun xs => Piece.pack (xs.val.map left))
      (fun ks => Piece.pack (ks.val.map part)) := by
  constructor
  · intro xs
    simp only [Whole.array, List.map_map]
    exact (PieceProof.repeat (mapPieces (g := part ∘ a.key) src.forward xs.val)).2
  · intro xs
    simp only [Whole.array, List.map_map]
    exact (PieceProof.repeat (mapPieces (f := part ∘ a.key) src.backward xs.val)).2

/-- A slice packages its count with exactly that many elements.
The count is independent of stride and survives even at zero width. -/
abbrev Counted (A : Type) := Σ n, Fixed A n

def Whole.slice (src : Whole A K) : Whole (Counted A) (Counted K) where
  key xs := ⟨xs.1, (src.array xs.1).key xs.2⟩
  build ks := ⟨ks.1, (src.array ks.1).build ks.2⟩
  value xs := by rw [(src.array xs.1).value]
  complete ks := by rw [(src.array ks.1).complete]

theorem Whole.slice_count (src : Whole A K) (xs : Counted A) :
    (src.slice.key xs).1 = xs.1 := rfl

theorem Presents.slice (src : Presents a left part) :
    Presents a.slice
      (fun xs => Piece.pack (xs.2.val.map left))
      (fun ks => Piece.pack (ks.2.val.map part)) :=
  ⟨fun xs => (src.array xs.1).forward xs.2, fun xs => (src.array xs.1).backward xs.2⟩

/-- Use the source as the key of the destination, as required by
Foundation's coerce_with. Each endpoint knows only its own presentation. -/
def Whole.via (src : Whole A K) (dst : Whole B K) : Whole B A where
  key y := src.build (dst.key y)
  build x := dst.build (src.key x)
  value y := by rw [src.complete, dst.value]
  complete x := by rw [dst.complete, src.value]

/-- The result is unique at a fixed common key. This does not assert
that two arbitrary presentations of the same type are interchangeable. -/
theorem Whole.via_unique (src : Whole A K) (dst : Whole B K) (x : A) (y : B) :
    y = (src.via dst).build x ↔ src.key x = dst.key y := by
  change y = dst.build (src.key x) ↔ _
  constructor
  · rintro rfl
    exact (dst.complete _).symm
  · intro h
    rw [h, dst.value]

/-- Both image proofs must pass through exactly the same middle piece.
The round trips alone would not justify either step. -/
theorem Presents.via (src : Presents a left part) (dst : Presents b right part) :
    Presents (a.via b) right left := by
  constructor
  · intro y
    change PieceProof (right y) (left (a.build (b.key y)))
    have h := src.backward (a.build (b.key y))
    rw [a.complete] at h
    exact (dst.forward y).trans h
  · intro y
    change PieceProof (left (a.build (b.key y))) (right y)
    have h := src.forward (a.build (b.key y))
    rw [a.complete] at h
    exact h.trans (dst.backward y)

variable {basis : Coerce.Basis} {tag : basis.B}

def Whole.recordTy (a : Whole A (basis.Val tag)) : Coerce.Ty basis where
  Val := A
  part := .base tag
  parts x := [⟨.base tag, a.key x⟩]
  tags := by simp
  inj x y h := a.injective x y (eq_of_heq (Sigma.mk.inj (List.cons.inj h).1).2)
  count := 1
  pos := Nat.one_pos
  len _ := rfl
  size := basis.size tag
  align := basis.align tag
  size_eq := by simp [Coerce.Part.size]
  align_eq := rfl

variable (l : Whole A (basis.Val tag)) (r : Whole B (basis.Val tag))

theorem Whole.same (x : A) (y : B) :
    Coerce.Same l.recordTy.toShape r.recordTy.toShape x y ↔ l.key x = r.key y := by
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj (List.cons.inj h).1).2
  · intro h
    simp [Coerce.Same, Whole.recordTy, h]

theorem Whole.laws :
    Coerce.Coerces l.recordTy r.recordTy ∧
    (∀ x, Coerce.Takes l.recordTy.toShape r.recordTy.toShape x) ∧
    Coerce.Returns l.recordTy.toShape r.recordTy.toShape := by
  exact ⟨⟨rfl,rfl⟩,
    fun x => ⟨r.build (l.key x), (l.same r _ _).mpr (r.complete _).symm⟩,
    fun y => ⟨l.build (r.key y), (l.same r _ _).mpr (l.complete _)⟩⟩

theorem Presents.same {storage : basis.Val tag → Piece S D}
    (src : Presents l left storage) (dst : Presents r right storage)
    {x : A} {y : B} (h : Coerce.Same l.recordTy.toShape r.recordTy.toShape x y) :
    PieceProof (left x) (right y) := by
  apply (src.forward x).trans
  rw [(l.same r x y).mp h]
  exact dst.backward y

end Proverb.CoreSpec.Kernel.Protection

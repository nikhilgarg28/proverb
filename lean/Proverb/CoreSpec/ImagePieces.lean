import Proverb.CoreSpec.RepresentationImage

/-!
Local introduction rules for RFC 0187. An image is a condition on the
original bytes, indexed by the starting offset, plus its ordered duties.
A record can be split only by its own decoder/translation law. The two
sides never get a premise about each other's decoder. A proof of a child
can be passed in without opening it here.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {S : Setting} {D : Type} {P : Program}

structure Piece (S : Setting) (D : Type) where
  width : Nat
  reads : List AByte → Nat → Prop
  parts : List (Occurrence S D)

def Piece.gap (n : Nat) : Piece S D := ⟨n, fun _ _ => True, []⟩

def Piece.bytes (ds : List UInt8) : Piece S D :=
  ⟨ds.length, fun bs i => (bs.drop i).take ds.length = ds.map AByte.data, []⟩

/-- Even a width-zero leaf is a whole occurrence. -/
def Piece.intact (q : Occurrence S D) (ty : S.Vs.Ty) : Piece S D :=
  ⟨S.Vs.size ty, fun bs i =>
    S.Vs.decode ty ((bs.drop i).take (S.Vs.size ty)) (S.Vs.ghost q.value) = some q.value, [q]⟩

def Piece.join (a b : Piece S D) : Piece S D :=
  ⟨a.width + b.width, fun bs i => a.reads bs i ∧ b.reads bs (i + a.width),
    a.parts ++ b.parts⟩

def Piece.pack : List (Piece S D) → Piece S D
  | [] => .gap 0
  | x :: xs => x.join (.pack xs)

structure PieceProof (a b : Piece S D) : Prop where
  width : a.width = b.width
  reads : ∀ bs i, a.reads bs i → b.reads bs i
  parts : a.parts = b.parts

variable {a b c d : Piece S D}

theorem PieceProof.identity (a : Piece S D) : PieceProof a a :=
  ⟨rfl, fun _ _ h => h, rfl⟩

theorem PieceProof.trans (ab : PieceProof a b) (bc : PieceProof b c) : PieceProof a c :=
  ⟨ab.width.trans bc.width, fun bs i h => bc.reads bs i (ab.reads bs i h),
    ab.parts.trans bc.parts⟩

/-- Pair contiguous fields, including any intervening gaps as explicit
pieces. Equal widths in the prefix establish equal offsets in the tail. -/
theorem PieceProof.fields (ab : PieceProof a b) (cd : PieceProof c d) :
    PieceProof (a.join c) (b.join d) := by
  refine ⟨by simp [Piece.join, ab.width, cd.width], ?_, by simp [Piece.join, ab.parts, cd.parts]⟩
  intro bs i h
  refine ⟨ab.reads bs i h.1, cd.reads bs _ ?_⟩
  rw [← ab.width]
  exact h.2

inductive PerElement : List (Piece S D) → List (Piece S D) → Prop
  | nil : PerElement [] []
  | cons {x y xs ys} : PieceProof x y → PerElement xs ys → PerElement (x :: xs) (y :: ys)

/-- Array and slice metadata remains observable even at stride zero.
An element proof is required for each pair, in index order. The caller
separately checks the *element layouts* even at count zero. -/
theorem PieceProof.repeat {xs ys : List (Piece S D)}
    (hs : PerElement xs ys) :
    xs.length = ys.length ∧ PieceProof (.pack xs) (.pack ys) := by
  induction hs with
  | nil => exact ⟨rfl, .identity _⟩
  | cons h _ ih => exact ⟨congrArg Nat.succ ih.1, h.fields ih.2⟩

/-- A pure witness has already been constructed at the target type.
The classifier and absence of duties are obligations of the translation.
Width zero by itself is deliberately insufficient. -/
structure PureField (a : Piece S D) : Prop where
  width : a.width = 0
  neutral : ∀ bs i, a.reads bs i
  parts : a.parts = []

theorem PieceProof.pure (w : PureField b) :
    PieceProof a (a.join b) ∧ PieceProof (a.join b) a := by
  have width : (a.join b).width = a.width := by simp [Piece.join, w.width]
  have parts : (a.join b).parts = a.parts := by simp [Piece.join, w.parts]
  exact ⟨⟨width.symm, fun bs i h => ⟨h, w.neutral bs _⟩, parts.symm⟩,
    ⟨width, fun _ _ h => h.1, parts⟩⟩

theorem PieceProof.forget (ds : List UInt8) :
    PieceProof (S := S) (D := D) (.bytes ds) (.gap ds.length) :=
  ⟨rfl, fun _ _ _ => trivial, rfl⟩

theorem PieceProof.no_loss (q : Occurrence S D) (t : S.Vs.Ty) (n : Nat) :
    ¬ PieceProof (.intact q t) (.gap n) := by
  intro h
  have : [q] = [] := h.parts
  contradiction

theorem PieceProof.no_fill (v : UInt8) :
    ¬ PieceProof (S := S) (D := D) (.gap 1) (.bytes [v]) := by
  intro h
  have : [AByte.uninit] = [AByte.data v] := h.reads [.uninit] 0 trivial
  simp at this

variable {lower : Ty → S.Vs.Ty} {caller : Option String}
    {x y : Endpoint P S D lower caller}

/-- The ordinary field translation (including WellFormed), constructor
authority, and recursive fit checks are still required at each endpoint. -/
structure Describes (x : Endpoint P S D lower caller) (a : Piece S D) : Prop where
  width : S.Vs.size (lower x.ty) = a.width
  reads : ∀ bs, x.admits bs ↔ bs.length = a.width ∧ a.reads bs 0
  parts : issued x.repr.read x.plan = a.parts

theorem PieceProof.transport (ab : PieceProof a b)
    (src : Describes x a) (dst : Describes y b) (typed : S.Vs.hasTy x.val (lower x.ty)) :
    Transport x y := by
  refine ⟨typed, src.width.trans (ab.width.trans dst.width.symm), ?_,
    src.parts.trans (ab.parts.trans dst.parts.symm)⟩
  intro bs ok
  obtain ⟨len, h⟩ := (src.reads bs).mp ok
  exact (dst.reads bs).mpr ⟨len.trans ab.width, ab.reads bs 0 h⟩

end Proverb.CoreSpec.Kernel.Protection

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

/-- A generic certificate transports fit forward. Guarding a proof by
both endpoints separately would allow a non-fitting intermediate to
make both sides of a composition vacuous. The fit propositions stand
for the recursive layout checks at this instantiation. -/
def Uniform {A B : Prop} (src : A → Piece S D) (dst : B → Piece S D) : Prop :=
  ∀ ha, ∃ hb, PieceProof (src ha) (dst hb)

theorem Uniform.identity {A : Prop} (src : A → Piece S D) : Uniform src src :=
  fun ha => ⟨ha, .identity _⟩

theorem Uniform.trans {A B C : Prop} {src : A → Piece S D} {mid : B → Piece S D}
    {dst : C → Piece S D} (ab : Uniform src mid) (bc : Uniform mid dst) : Uniform src dst := by
  intro ha
  obtain ⟨hb, first⟩ := ab ha
  obtain ⟨hc, second⟩ := bc hb
  exact ⟨hc, first.trans second⟩

theorem Uniform.no_empty_middle {src : True → Piece S D} {mid : False → Piece S D} :
    ¬ Uniform src mid := by
  intro h
  obtain ⟨impossible,_⟩ := h trivial
  exact impossible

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

/-- Whole-value decoder laws by themselves say nothing about how a
piece behaves at a nonzero offset. A field description additionally
relates every window of the enclosing storage to that same decoder. -/
def LocalDescription (x : Endpoint P S D lower caller) (a : Piece S D) : Prop :=
  ∀ bs i, a.reads bs i ↔ x.admits ((bs.drop i).take a.width)

/-- A supplied child proof can move under any record prefix, including
one whose width is still symbolic. This does not assume adjacent bytes
are initialized. -/
theorem PieceProof.embed (h : Transport x y) (src : Describes x a) (dst : Describes y b)
    (left : LocalDescription x a) (right : LocalDescription y b) : PieceProof a b := by
  have width := src.width.symm.trans (h.extent.trans dst.width)
  refine ⟨width, ?_, src.parts.symm.trans (h.parts.trans dst.parts)⟩
  intro bs i ok
  apply (right bs i).mpr
  rw [← width]
  exact h.accepts _ ((left bs i).mp ok)

theorem PieceProof.transport (ab : PieceProof a b)
    (src : Describes x a) (dst : Describes y b) (typed : S.Vs.hasTy x.val (lower x.ty)) :
    Transport x y := by
  refine ⟨typed, src.width.trans (ab.width.trans dst.width.symm), ?_,
    src.parts.trans (ab.parts.trans dst.parts.symm)⟩
  intro bs ok
  obtain ⟨len, h⟩ := (src.reads bs).mp ok
  exact (dst.reads bs).mpr ⟨len.trans ab.width, ab.reads bs 0 h⟩


/-- The parent may describe a visible field by the child's own endpoint.
This constructor includes every actual duty of the child. A field with a
separate nominal seal, a destructor or a different value cannot match it. -/
def Endpoint.asField (x : Endpoint P S D lower caller) : Occurrence S D :=
  ⟨x.ty, x.val, (allFields x.repr.read 0 x.repr.fields).flatMap Occurrence.duties⟩

/-- A fold of local, caller-authorized openings. Even a child with no
issued parts has to justify its actual holdings and duties. -/
inductive Expand (P : Program) (lower : Ty → S.Vs.Ty) (caller : Option String) :
    List (Occurrence S D) → List (Occurrence S D) → Prop where
  | intact (xs) : Expand P lower caller xs xs
  | field (child : Endpoint P S D lower caller) {xs ys zs} :
      Expand P lower caller (issued child.repr.read child.plan) xs →
      Expand P lower caller ys zs →
      Expand P lower caller (child.asField :: ys) (xs ++ zs)
  | keep (q : Occurrence S D) {xs ys} : Expand P lower caller xs ys →
      Expand P lower caller (q :: xs) (q :: ys)

theorem Expand.keeps {xs ys : List (Occurrence S D)} (h : Expand P lower caller xs ys) :
    big xs Occurrence.stakes = big ys Occurrence.stakes ∧
    xs.flatMap Occurrence.duties = ys.flatMap Occurrence.duties := by
  induction h with
  | intact => exact ⟨rfl,rfl⟩
  | keep q _ tail =>
    simp only [List.flatMap_cons, big_cons, tail.1, tail.2, and_self]
  | field child _ _ piece tail =>
    obtain ⟨stake, duties⟩ := child.repr.keeps child.checked
    have head : child.asField.stakes = big (issued child.repr.read child.plan) Occurrence.stakes :=
      stake
    have marks : child.asField.duties =
        (issued child.repr.read child.plan).flatMap Occurrence.duties := duties
    simp only [List.flatMap_cons, List.flatMap_append, big_cons, big_append,
      head, marks, piece.1, piece.2, tail.1, tail.2, and_self]

/-- Conservation for nested constructors, including one-sided opening of
a transparent newtype. Exact matching of the expanded leaves is required
in addition to successful decoding. -/
theorem PieceProof.nested {xs ys : List (Occurrence S D)} (h : PieceProof a b)
    (src : Expand P lower caller (issued x.repr.read x.plan) xs)
    (dst : Expand P lower caller (issued y.repr.read y.plan) ys)
    (left : xs = a.parts) (right : ys = b.parts)
    (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost x.val)) frame⟩) :
    Inv S ⟨mem, join (S.gst (S.Vs.ghost y.val)) frame⟩ ∧
    x.asField.duties = y.asField.duties := by
  have same := left.trans (h.parts.trans right.symm)
  obtain ⟨sa, da⟩ := x.repr.keeps x.checked
  obtain ⟨sb, db⟩ := y.repr.keeps y.checked
  have stake := sa.trans (src.keeps.1.trans ((congrArg (fun l => big l Occurrence.stakes) same).trans
    (dst.keeps.1.symm.trans sb.symm)))
  rw [← stake]
  refine ⟨inv, ?_⟩
  exact da.trans (src.keeps.2.trans ((congrArg (fun l => l.flatMap Occurrence.duties) same).trans
    (dst.keeps.2.symm.trans db.symm)))

end Proverb.CoreSpec.Kernel.Protection

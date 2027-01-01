import Proverb.Machine.ByteViews
import Proverb.Machine.GhostCast
import Proverb.Machine.Coerce

/- A design experiment outside the production model.
   The policy of protected parts and the compiler's per-type layout laws
   are explicit parameters. A program cannot choose a Policy to authorize a cast. -/
namespace Proverb.Machine.Transport
open Charter

variable {V : Values} {s d u : V.Ty} {x y z : V.V}

/-- A view uses its own logical witness. The underlying image is unchanged.
    AByte distinguishes data from uninitialized bytes and pointer fragments. -/
def ReadsAs (V : Values) (s d : V.Ty) (x y : V.V) : Prop :=
  ∀ bs, V.decode s bs (V.ghost x) = some x → V.decode d bs (V.ghost y) = some y

theorem old_iff (ty : V.hasTy x s) :
    GhostCast.Accepts V s d x y ↔ ReadsAs V s d x y ∧ V.ghost x = V.ghost y := by
  constructor
  · intro h
    have g := (V.decode_ghost _ _ _ _ (h _ _ (V.roundtrip _ _ ty))).symm
    exact ⟨fun bs r => by rw [← g]; exact h _ _ r, g⟩
  · rintro ⟨h,g⟩ bs extra r
    have e := V.decode_ghost _ _ _ _ r
    subst extra
    exact g.symm ▸ h bs r

/-- Compiler-selected opaque ownership obligations. Equality of their lists
    preserves occurrences, including any which contribute no Corp stake.
    Accounting is necessary. Completeness for source-level effects, privacy,
    lifetimes and destruction is a separate obligation on the compiler. -/
structure Policy (S : Setting) where
  Atom : Type
  tokens : S.Vs.Ty → S.Vs.V → List Atom
  stake : Atom → Holding S.F
  accounts : ∀ t x, S.Vs.hasTy x t → S.gst (S.Vs.ghost x) = big (tokens t x) stake

structure Carries {S : Setting} (P : Policy S) (s d : S.Vs.Ty) (x y : S.Vs.V) : Prop where
  typed : S.Vs.hasTy x s
  size : S.Vs.size d = S.Vs.size s
  image : ReadsAs S.Vs s d x y
  kept : P.tokens s x = P.tokens d y

section
variable {S : Setting} {P : Policy S} {s d u : S.Vs.Ty} {x y z : S.Vs.V}

theorem Carries.target (h : Carries P s d x y) : S.Vs.hasTy y d :=
  S.Vs.decode_ty _ _ _ _ (h.image _ (S.Vs.roundtrip _ _ h.typed))

theorem Carries.refl (P : Policy S) (t : S.Vs.hasTy x s) : Carries P s s x x :=
  ⟨t, rfl, fun _ r => r, rfl⟩

theorem Carries.trans (h : Carries P s d x y) (k : Carries P d u y z) : Carries P s u x z :=
  ⟨h.typed, k.size.trans h.size, fun b r => k.image b (h.image b r), h.kept.trans k.kept⟩

theorem Carries.holdings (h : Carries P s d x y) :
    S.gst (S.Vs.ghost x) = S.gst (S.Vs.ghost y) := by
  rw [P.accounts s x h.typed, P.accounts d y h.target, h.kept]

/-- The source is consumed. The frame may include any other holdings. -/
theorem Carries.move (h : Carries P s d x y) (m : Mem S.Vs) (frame : Holding S.F)
    (ok : Inv S ⟨m, join (S.gst (S.Vs.ghost x)) frame⟩) :
    Inv S ⟨m, join (S.gst (S.Vs.ghost y)) frame⟩ := by
  rw [← h.holdings]
  exact ok

/-- A logical observation through the source place. The record is consulted
    as the source type; the view has no new entry in the store. -/
def ViewAt (m : Mem S.Vs) (s d : S.Vs.Ty) (l : Loc) (x y : S.Vs.V) : Prop :=
  observe m s l = some x ∧
  ∃ b, m.live l.addr.blk = some b ∧ fits b d l.addr.off ∧
    S.Vs.decode d (b.read l.addr.off (S.Vs.size d)) (S.Vs.ghost y) = some y

theorem Carries.read {m : Mem S.Vs} {l : Loc}
    (h : Carries P s d x y) (read : observe m s l = some x)
    (aligned : ∀ b, m.live l.addr.blk = some b → fits b d l.addr.off) :
    ViewAt (S := S) m s d l x y := by
  obtain ⟨b,live,obs⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,_,dec⟩ := observe_parts obs
  refine ⟨read,b,live,aligned b live,?_⟩
  rw [h.size]
  exact h.image _ (by rw [S.Vs.decode_ghost _ _ _ _ dec]; exact dec)

/-- Operational shared read. Only the original typed place needs a
    permission. The observed bytes admit the separate target witness.
    No target-typed cell is installed and ownership is unchanged. -/
theorem viaBorrow {c : Nat} {l : Loc} {Q : Type} {w : World S}
    (inv : Inv S w) (I : PlaceImpl S c s l Q) (p : Q) (ready : I.ready p)
    (frame : Holding S.F) (own : w.own = join (I.stakes p) frame)
    (aligned : ∀ b, w.mem.live l.addr.blk = some b → fits b d l.addr.off)
    (h : Carries P s d (I.value p ready) y) :
    observe w.mem s l = some (I.value p ready) ∧
    ∃ bs, Raw.Step w.mem.raw (.read l.addr (S.Vs.size d) (S.Vs.align d))
      (.bytes bs) w.mem.raw ∧ S.Vs.decode d bs (S.Vs.ghost y) = some y := by
  obtain ⟨src,b,live,fit,dec⟩ := h.read (via_read inv I ready own) aligned
  exact ⟨src,_,.read _ _ _ _ _ (Mem.raw_live live) fit,dec⟩

/-- A sufficient rule for whole-value writes. old is allowed to contain
    context (e.g. an origin) hidden from the view. Matching encodings
    justify the same canonical write in this machine. -/
def CanWrite (P : Policy S) (s d : S.Vs.Ty) {A : Type} (repr : A → S.Vs.V)
    (old : S.Vs.V) (put : S.Vs.V → S.Vs.V → A) : Prop :=
  ∀ y, S.Vs.hasTy y d →
    Carries P s d (repr (put old y)) y ∧ S.Vs.encode (repr (put old y)) = S.Vs.encode y

/-- A whole-place replacement, via the *original* place implementation.
    The old value's holdings come out. Incoming holdings move into the
    record. No Copy assumption. No unrelated holding changes. -/
theorem replace {c : Nat} {l : Loc} {A Q : Type}
    {w : World S} (inv : Inv S w) (I : TypedPlaceMut S c s l A Q)
    (p : Q) (ready : I.read.ready p) (old y : S.Vs.V)
    (aligned : ∀ b, w.mem.live l.addr.blk = some b → fits b d l.addr.off)
    (valid : Carries P s d (I.read.value p ready) old)
    (put : S.Vs.V → S.Vs.V → A)
    (safe : CanWrite P s d I.repr (I.read.value p ready) put)
    (ty : S.Vs.hasTy y d) (frame : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost y)) frame)) :
    ViewAt (S := S) w.mem s d l (I.read.value p ready) old ∧
    let a := put (I.read.value p ready) y
    ∃ m, Replace w.mem s l (I.repr a) (I.read.value p ready) m ∧
      Inv S ⟨m, join (I.read.stakes (I.set p a)) (join (S.gst (S.Vs.ghost old)) frame)⟩ ∧
      observe m s l = some (I.repr a) ∧ Carries P s d (I.repr a) y ∧
      S.Vs.encode (I.repr a) = S.Vs.encode y := by
  have view := valid.read (via_read inv I.read ready own) aligned
  obtain ⟨back, enc⟩ := safe y ty
  rw [← back.holdings] at own
  obtain ⟨⟨m,st⟩,post⟩ := via_write_typed inv I p _ ready frame own
  obtain ⟨_,ok,obs⟩ := post _ _ st
  rw [← valid.holdings]
  exact ⟨view,m,st,ok,obs,back,enc⟩
end

end Proverb.Machine.Transport

namespace Proverb.Machine.Transport
open Proverb.Coerce

section
variable {S : Setting} {s d : S.Vs.Ty} {P : Policy S}

/-- The existing Writer / Reader conversion is an instance when both
    representations are authorized as free of protected parts. -/
theorem fromBytes {A B : Type} (w : Writer S.Vs s A) (r : Reader S.Vs d B)
    (x : A) (y : B) (size : S.Vs.size d = S.Vs.size s)
    (ok : r.read (S.Vs.encode (w.repr x)) = some y)
    (a : P.tokens s (w.repr x) = []) (b : P.tokens d (r.repr y) = []) :
    Carries P s d (w.repr x) (r.repr y) := by
  refine ⟨w.typed x, size, ?_, a.trans b.symm⟩
  intro bs dec
  rw [w.canonical _ (w.typed x)] at dec
  obtain ⟨x', hx, e⟩ := w.of_decode dec
  have eq := w.exact _ _ hx
  rw [e] at eq
  rw [r.canonical _ (r.typed y), ← eq]
  exact r.decodes ok

/-- One relation and one list of protected obligations per base part.
    Each component image may include its own arbitrary padding. -/
structure BaseFacts (B : Basis) (P : Policy S) where
  allowed : (b : B.B) → B.Val b → List AByte → Prop
  obligations : (b : B.B) → B.Val b → List P.Atom

def chunksFit : List (List AByte → Prop) → List (List AByte) → Prop
  | [], [] => True
  | p :: ps, b :: bs => p b ∧ chunksFit ps bs
  | _, _ => False

def images {B : Basis} (f : BaseFacts B P) (A : Shape B) (a : A.Val) (bs : List AByte) : Prop :=
  ∃ chunks : List (List AByte), chunks.flatten = bs ∧
    chunksFit
      (fields (fun b v => [f.allowed b v]) A a) chunks

/-- Extra, per-type obligations for borrowing through coercions. In particular
    agreement only on canonical encodings is insufficient. -/
structure LayoutLaws {B : Basis} {e : PartEncoding B S.Vs} (f : BaseFacts B P)
    {A : Shape B} {t : S.Vs.Ty} (src : e.Realizes A t) : Prop where
  decode : ∀ a bs, S.Vs.decode t bs (S.Vs.ghost (src.repr a)) = some (src.repr a) ↔
    images f A a bs
  parts : ∀ a, P.tokens t (src.repr a) = fields f.obligations A a

variable {B : Basis} {e : PartEncoding B S.Vs} {f : BaseFacts B P}
    {A D : Shape B} {src : e.Realizes A s} {dst : e.Realizes D d}

/-- A structural proof supplies both directions on every actual image.
    No assumption that the elements are copyable, plain or have known sizes. -/
theorem ofSame (hs : LayoutLaws f src) (hd : LayoutLaws f dst)
    {a : A.Val} {b : D.Val} (h : Same A D a b) :
    Carries P s d (src.repr a) (dst.repr b) := by
  have eq := (PartEncoding.same_encoding src dst h).1
  refine ⟨src.typed a, ?_, ?_, ?_⟩
  · rw [← S.Vs.encode_len _ _ (dst.typed b), ← S.Vs.encode_len _ _ (src.typed a), eq]
  · intro bs dec
    apply (hd.decode _ _).mpr
    have im := (hs.decode a bs).mp dec
    unfold images at im ⊢
    rw [same_fields (fun b v => [f.allowed b v]) h] at im
    exact im
  · rw [hs.parts, hd.parts, same_fields _ h]

theorem ofReturns (hs : LayoutLaws f src) (hd : LayoutLaws f dst)
    (ret : Returns A D) (y : D.Val) :
    ∃ a, Same A D a y ∧ Carries P s d (src.repr a) (dst.repr y) ∧
      S.Vs.encode (src.repr a) = S.Vs.encode (dst.repr y) := by
  obtain ⟨a,h⟩ := ret y
  exact ⟨a,h,ofSame hs hd h,(PartEncoding.same_encoding src dst h).1⟩

theorem coerceWrites (hs : LayoutLaws f src) (hd : LayoutLaws f dst)
    (ret : Returns A D) (total : ∀ y, S.Vs.hasTy y d → ∃ b, dst.repr b = y)
    (initial : A.Val) :
    ∃ put, CanWrite P s d src.repr (src.repr initial) put := by
  classical
  have aux : ∀ y, ∃ a, S.Vs.hasTy y d →
      Carries P s d (src.repr a) y ∧ S.Vs.encode (src.repr a) = S.Vs.encode y := by
    intro y
    by_cases ty : S.Vs.hasTy y d
    · obtain ⟨b,rfl⟩ := total y ty
      obtain ⟨a,_,back,eq⟩ := ofReturns hs hd ret b
      exact ⟨a,fun _ => ⟨back,eq⟩⟩
    · exact ⟨initial,fun h => False.elim (ty h)⟩
  exact ⟨fun _ y => Classical.choose (aux y),fun y => Classical.choose_spec (aux y)⟩

/-- The generic array example from the coerce litmus suite. -/
theorem flattenSix (T : Ty B)
    {rows : e.Realizes (arr (arr T 3) 2).toShape s}
    {flat : e.Realizes (arr T 6).toShape d}
    (hs : LayoutLaws f rows) (hd : LayoutLaws f flat) (a : (arr (arr T 3) 2).Val) :
    ∃ b, Carries P s d (rows.repr a) (flat.repr b) ∧
      Carries P d s (flat.repr b) (rows.repr a) := by
  have take := (array_join_takes (T := T) (U := T) (m := 2) (n := 3) (k := 6)
    ⟨rfl,rfl⟩ (by decide) rfl a).mpr (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨b,h⟩ := take
  exact ⟨b,ofSame hs hd h,ofSame hd hs (parts_back h)⟩
end
end Proverb.Machine.Transport

namespace Proverb.Machine.Transport
open Proverb.Coerce GhostCast

/- The current per-type Realizes laws alone do not imply a shared
   storage interpretation, even when the abstract parts coincide.
   This is an independence result about the interface, not a claim
   about any concrete program emitted by the compiler. -/
def singletonBasis (n a : Nat) : Basis := ⟨Unit,fun _ => Unit,fun _ => n,fun _ => a⟩
def one (n a : Nat) := (atom (S := singletonBasis n a) ()).toShape

theorem encodingGap :
    ∃ V : Values.{0}, ∃ s d : V.Ty, ∃ e : PartEncoding (singletonBasis (V.size s) (V.align s)) V,
    ∃ src : e.Realizes (one (V.size s) (V.align s)) s,
    ∃ dst : e.Realizes (one (V.size s) (V.align s)) d,
    ∃ a b, Same (one (V.size s) (V.align s)) (one (V.size s) (V.align s)) a b ∧
      V.encode (src.repr a) = V.encode (dst.repr b) ∧
      V.ghost (src.repr a) = V.ghost (dst.repr b) ∧
      ¬ ReadsAs V s d (src.repr a) (dst.repr b) := by
  obtain ⟨V,s,d,x,y,h,fail⟩ := padding_counterexample
  have ghosts := V.decode_ghost _ _ _ _ h.target
  let e : PartEncoding (singletonBasis (V.size s) (V.align s)) V :=
    ⟨fun _ _ => V.encode x, fun _ _ => [], fun _ => V.ghost x⟩
  let src : e.Realizes (one (V.size s) (V.align s)) s :=
    ⟨fun _ => x, fun _ => h.source, fun _ => by simp [one,fields,fieldsOf,atom,e], fun _ => rfl⟩
  let dst : e.Realizes (one (V.size s) (V.align s)) d :=
    ⟨fun _ => y, fun _ => V.decode_ty _ _ _ _ h.target,
     fun _ => by simp [one,fields,fieldsOf,atom,e,h.exactBytes], fun _ => ghosts⟩
  exact ⟨V,s,d,e,src,dst,(),(),rfl,h.exactBytes.symm,ghosts.symm,
    fun bad => fail ((old_iff h.source).mpr ⟨bad,ghosts.symm⟩)⟩

namespace Example
open Charter

inductive Token where
  | grant (l : Loc)
  | ticket (id : Nat)

abbrev Extra := Nat × List Token
abbrev W := words Extra
noncomputable section
abbrev F := heapFamily W (fun _ => HStake W)

/-- One real Heap cell stake at Corp 1, or a protected object with no stake. -/
def value : Token → Holding F
  | .grant l => Holding.single 1 (cellS (Vs := W) Kind.u32 l PFrac.one none)
  | .ticket _ => empty

def params : HeapParams W (fun _ => HStake W) where
  gst g := big g.2 value
  gst_copy _ h := by cases h
  Cs := heapCorpSucc

abbrev S := heapSetting params

def policy : Policy S where
  Atom := Token
  tokens _ w := w.extra.2
  stake := value
  accounts _ _ _ := rfl

def src (w : UInt32) (n : Nat) (ts : List Token) : Word Extra := ⟨.u32,w,n,ts⟩
def dst (w : UInt32) (n : Nat) (ts : List Token) : Word Extra := ⟨.f32,w,n,ts⟩

theorem relabel (w : UInt32) (n m : Nat) (ts : List Token) :
    Carries policy Kind.u32 Kind.f32 (src w n ts) (dst w m ts) := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro bs h
  obtain ⟨z,read,he⟩ := Option.map_eq_some_iff.mp h
  have eq : z = w := congrArg Word.bits he
  subst z
  exact Option.map_eq_some_iff.mpr ⟨_,read,rfl⟩

theorem strict (w : UInt32) (l : Loc) :
    Carries policy Kind.u32 Kind.f32 (src w 0 [.grant l]) (dst w 1 [.grant l]) ∧
    ¬ Accepts W Kind.u32 Kind.f32 (src w 0 [.grant l]) (dst w 1 [.grant l]) := by
  refine ⟨relabel _ _ _ _,fun h => ?_⟩
  have e : (0 : Nat) = 1 := congrArg Prod.fst ((old_iff (V := W) (s := Kind.u32) (x := src w 0 [.grant l]) rfl).mp h).2
  cases e

theorem noDuplicate (l : Loc) (n m : Nat) (w : UInt32) :
    ¬ Carries policy Kind.u32 Kind.f32 (src w n [.grant l]) (dst w m [.grant l,.grant l]) := by
  intro h
  have bad : [Token.grant l] = [.grant l,.grant l] := h.kept
  cases bad

theorem noForge (l : Loc) (w : UInt32) :
    ¬ Carries policy Kind.u32 Kind.f32 (src w 0 []) (dst w 0 [.grant l]) := by
  intro h
  have bad : ([] : List Token) = [.grant l] := h.kept
  cases bad

theorem noLossEvenWithoutStake (w : UInt32) (i : Nat) :
    S.gst (W.ghost (src w 0 [.ticket i])) = S.gst (W.ghost (dst w 0 [])) ∧
    ReadsAs W Kind.u32 Kind.f32 (src w 0 [.ticket i]) (dst w 0 []) ∧
    ¬ Carries policy Kind.u32 Kind.f32 (src w 0 [.ticket i]) (dst w 0 []) := by
  refine ⟨?_,?_,fun h => ?_⟩
  · change join (empty : Holding F) empty = empty
    exact unit _
  · intro bs h
    obtain ⟨z,r,he⟩ := Option.map_eq_some_iff.mp h
    have eq : z = w := congrArg Word.bits he
    subst z
    exact Option.map_eq_some_iff.mpr ⟨_,r,rfl⟩
  · have bad : [Token.ticket i] = [] := h.kept
    cases bad

end
end Example
end Proverb.Machine.Transport

namespace Proverb.Machine.Transport.Example
open GhostCast
noncomputable section

/- A mutable example with genuinely different logical views. Both types
   have a 32-bit word, a natural and protected tokens. The visible Nat is
   the quotient by two. The original's private low bit stays with the owner.
   No machine instruction computes the quotient or remainder. -/
abbrev Edit := UInt32 × Extra
def original (a : Edit) := src a.1 a.2.1 a.2.2
def get (a : Edit) := dst a.1 (a.2.1 / 2) a.2.2
def put (old new : Word Extra) : Edit :=
  (new.bits, 2 * new.extra.1 + old.extra.1 % 2, new.extra.2)

theorem viewValid (a : Edit) :
    Carries policy Kind.u32 Kind.f32 (original a) (get a) := relabel _ _ _ _

theorem writeValid (a : Edit) :
    CanWrite policy Kind.u32 Kind.f32 original (original a) put := by
  rintro ⟨k,w,n,ts⟩ (h : k = Kind.f32)
  subst k
  exact ⟨relabel w _ _ ts,rfl⟩

theorem getPut (a : Edit) : put (original a) (get a) = a := by
  rcases a with ⟨w,n,ts⟩
  simp only [put,get,original,src,dst,Prod.mk.injEq]
  exact ⟨trivial,by omega,trivial⟩

theorem putGet (a : Edit) (y : Word Extra) (ty : y.kind = .f32) :
    get (put (original a) y) = y := by
  rcases y with ⟨k,w,n,ts⟩
  change k = Kind.f32 at ty
  subst k
  simp only [put,get,original,src,dst,Word.mk.injEq,Prod.mk.injEq]
  exact ⟨trivial,trivial,by omega,trivial⟩

theorem lastWrite (a : Edit) (y z : Word Extra) :
    put (original (put (original a) y)) z = put (original a) z := by
  simp only [put, original, src, Prod.mk.injEq]
  exact ⟨trivial,by omega,trivial⟩

/-- A forward conversion can always label the target 0. A fixed readback
    function returning 0 cannot support replacing the label with 1.
    This rules out a stateless mutable accessor with that get function. -/
def fixed (a : Edit) := dst a.1 0 a.2.2

theorem fixedRead (a : Edit) :
    Carries policy Kind.u32 Kind.f32 (original a) (fixed a) := relabel _ _ _ _

theorem fixedWriteImpossible :
    ¬ ∃ back : Word Extra → Edit, ∀ y : Word Extra, y.kind = .f32 → fixed (back y) = y := by
  rintro ⟨back,h⟩
  have bad := congrArg (fun v : Word Extra => v.extra.1) (h (dst 0 1 []) rfl)
  change (0 : Nat) = 1 at bad
  cases bad
end
end Proverb.Machine.Transport.Example

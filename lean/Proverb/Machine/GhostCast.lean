/-
Proof-directed reinterpretation. All predicates here are logical. A snapshot
describes a resource and does not grant its owner a second copy of it.
-/
import Proverb.Machine.RangeHeap

namespace Proverb.Machine.GhostCast
open Charter
variable {S : Setting}

/-- A by-value conversion with unchanged logical data. Exact re-encoding
    is an explicit obligation because the machine allows opaque layouts. -/
structure Cast (V : Values) (s d : V.Ty) (x y : V.V) : Prop where
  source : V.hasTy x s
  target : V.decode d (V.encode x) (V.ghost x) = some y
  exactBytes : V.encode y = V.encode x

theorem Cast.same {s d : S.Vs.Ty} {x y : S.Vs.V} (h : Cast S.Vs s d x y)
    (frame : Holding S.F) :
    S.Vs.hasTy y d ∧ S.Vs.size s = S.Vs.size d ∧
    S.Vs.decode s (S.Vs.encode y) (S.Vs.ghost y) = some x ∧
    join (S.gst (S.Vs.ghost y)) frame = join (S.gst (S.Vs.ghost x)) frame := by
  have ty := S.Vs.decode_ty _ _ _ _ h.target
  have g := S.Vs.decode_ghost _ _ _ _ h.target
  refine ⟨ty, ?_, ?_, by rw [g]⟩
  · rw [← S.Vs.encode_len _ _ h.source, ← S.Vs.encode_len _ _ ty, h.exactBytes]
  · rw [h.exactBytes, g]
    exact S.Vs.roundtrip _ _ h.source

theorem reject_change {V : Values} {s d : V.Ty} {x y : V.V}
    (different : V.ghost y ≠ V.ghost x) : ¬ Cast V s d x y :=
  fun h => different (V.decode_ghost _ _ _ _ h.target)

/-- The source implementation takes the old value, changes only the
    empty claim, then stores the converted value. The destination may
    use a different encoding. The converter passes on exactly the holdings
    it receives. The frame may contain other cells and claims in any Corp. -/
theorem convert_at {w : World S} (inv : Inv S w) {c : Nat} {a : Loc}
    {s d : S.Vs.Ty} {x y : S.Vs.V} {full vacant vacant' full' : S.F.S c}
    {frame : Holding S.F} (own : w.own = join (Holding.single c full) frame)
    (read : observe w.mem s a = some x)
    (take : Triple S c full (.take s a) (fun _ => vacant))
    (retype : ∀ v rest, (S.C c).books v (join vacant rest) →
      (S.C c).books v (join vacant' rest))
    (kept : S.gst (S.Vs.ghost x) = S.gst (S.Vs.ghost y))
    (init : Triple S c vacant' (.store d a y) (fun _ => full')) :
    ∃ mid last, Step w.mem (.take s a) (.val x) mid ∧
      Inv S ⟨mid, join (Holding.single c vacant) (join (S.gst (S.Vs.ghost x)) frame)⟩ ∧
      Step mid (.store d a y) .unit last ∧
      Inv S ⟨last, join (Holding.single c full') frame⟩ ∧
      observe last d a = some y := by
  obtain ⟨b, live, found⟩ := observe_live (S := S) read
  have moved := Step.take w.mem s a x b live found
  have out := (triple_step inv take (o := frame) (by simpa only [moveIn, unit_left] using own)).2 _ _ moved
  simp only [moveOut] at out
  have emptyDst := exchange_step out (o := join (S.gst (S.Vs.ghost x)) frame) rfl retype
  rw [kept] at emptyDst
  obtain ⟨safe, post⟩ := triple_step emptyDst init (o := frame) rfl
  obtain ⟨reply, last, write⟩ := Classical.byContradiction safe
  have done := post reply last write
  cases write with
  | store _ _ _ block ty present fit _ =>
    refine ⟨_, _, moved, out, .store _ _ _ _ block ty present fit (by assumption), ?_, ?_⟩
    · simpa only [moveOut, unit_left] using done
    · simp only [observe, Mem.live, Mem.set_blocks,
        (Mem.live_some present).2]
      exact observe_store fit ty rfl rfl rfl rfl

/-- An empty exclusive Heap cell can change its type without touching
    memory. Framed cells and the backing block token stay as they were. -/
theorem empty_cell {V : Values} {s d : V.Ty} (a : Loc)
    (size : V.size d = V.size s) (alignment : V.align d = V.align s)
    (v : View V) (rest : HStake V)
    (h : hbooks v (join (cellS s a PFrac.one none) rest)) :
    hbooks v (join (cellS d a PFrac.one none) rest) := by
  obtain ⟨a0, a1, b, hv, fit, clear⟩ := cell_at h
  have atA := h.1.2 a
  rw [join_cellS_at] at atA
  have rn := cell_whole atA
  obtain ⟨valid, recs, blocks, cells⟩ := h
  refine ⟨⟨fun i => ?_, fun l => ?_⟩, recs, fun i n al raw tok => ?_, fun l t f slot part => ?_⟩
  · have ok := valid.1 i
    rw [join_cellS_blk] at ok ⊢ <;> assumption
  · by_cases e : l = a
    · subst l
      rw [join_cellS_at, rn]
      show PFrac.one.q ≤ 1
      simp [PFrac.one]
    · have ok := valid.2 l
      rw [join_cellS_off _ e] at ok ⊢ <;> assumption
  · rw [join_cellS_blk] at tok
    obtain ⟨block, live, sz, al', bare⟩ := blocks i n al raw (by rw [join_cellS_blk]; exact tok)
    refine ⟨block, live, sz, al', fun r => ⟨(bare r).1, fun l hl => ?_⟩⟩
    have no := (bare r).2 l hl
    by_cases e : l = a
    · subst l
      rw [join_cellS_at, rn] at no
      cases no
    · rw [join_cellS_off _ e] at no ⊢ <;> assumption
  · by_cases e : l = a
    · subst l
      rw [join_cellS_at, rn] at part
      cases part
      refine ⟨a0, a1, b, hv, ?_, clear⟩
      unfold fits
      rw [size, alignment]
      exact fit
    · apply cells
      rw [join_cellS_off _ e] at part ⊢ <;> assumption

/-- In the concrete Heap, a whole initialized grant supplies the read,
    take and store obligations. A codec can reconstruct different proof
    fields, provided its result is well typed and preserves the holdings. -/
theorem heap_convert {V : Values} {R : Nat → Type _} [∀ i, Charter (R i)] (P : HeapParams V R)
    {w : World (heapSetting P)} (inv : Inv (heapSetting P) w)
    {s d : V.Ty} {a : Loc} {x y : V.V} {frame : Holding (heapFamily V R)}
    (own : w.own = join (Holding.single 0 (cellS s a PFrac.one (some x))) frame)
    (ty : V.hasTy y d) (size : V.size s = V.size d) (alignment : V.align d = V.align s)
    (kept : P.gst (V.ghost x) = P.gst (V.ghost y)) :
    ∃ mid last, Step w.mem (.take s a) (.val x) mid ∧ Step mid (.store d a y) .unit last ∧
      Inv (heapSetting P) ⟨last, join (Holding.single 0 (cellS d a PFrac.one (some y))) frame⟩ ∧
      observe last d a = some y := by
  have read := via_read inv (grantPlace P s a PFrac.one) (s := some x) rfl own
  obtain ⟨mid, last, take, _, put, ok, seen⟩ := convert_at inv own read
    (take_triple P s a x) (empty_cell a size.symm alignment)
    kept (init_triple P d a y ty)
  exact ⟨mid, last, take, put, ok, seen⟩

/-- A bit-preserving cast also preserves every foreign holding. -/
theorem Cast.heap_convert {V : Values} {R : Nat → Type _} [∀ i, Charter (R i)] (P : HeapParams V R)
    {w : World (heapSetting P)} (inv : Inv (heapSetting P) w)
    {s d : V.Ty} {a : Loc} {x y : V.V} {frame : Holding (heapFamily V R)}
    (own : w.own = join (Holding.single 0 (cellS s a PFrac.one (some x))) frame)
    (cast : Cast V s d x y) (alignment : V.align d = V.align s) :
    ∃ mid last, Step w.mem (.take s a) (.val x) mid ∧ Step mid (.store d a y) .unit last ∧
      Inv (heapSetting P) ⟨last, join (Holding.single 0 (cellS d a PFrac.one (some y))) frame⟩ ∧
      observe last d a = some y := by
  obtain ⟨ty, size, _, _⟩ := Cast.same (S := heapSetting P) cast frame
  exact GhostCast.heap_convert P inv own ty size alignment
    (congrArg P.gst (V.decode_ghost _ _ _ _ cast.target).symm)

/-- IEEE binary32 at the representation level. No arithmetic or NaN
    canonicalization. Keep all 32 bits, including NaN payloads. -/
inductive Kind where
  | u32 | f32
  deriving DecidableEq

def pack (w : UInt32) : List AByte :=
  [.data w.toUInt8, .data (w >>> 8).toUInt8, .data (w >>> 16).toUInt8, .data (w >>> 24).toUInt8]

def unpack : List AByte → Option UInt32
  | [.data a, .data b, .data c, .data d] =>
      some (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24))
  | _ => none

theorem unpack_pack (w : UInt32) : unpack (pack w) = some w := by
  simp only [pack,unpack]
  congr 1
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8]
  simp [hi]
  by_cases a : i < 8
  · simp [a,show i < 16 by omega,show i < 24 by omega]
  by_cases b : i < 16
  · simp [a,b,show i < 24 by omega,show i-8 < 8 by omega,show 8+(i-8) = i by omega,hi]
  by_cases c : i < 24
  · simp [a,b,c,show ¬ i-8 < 8 by omega,show i-16 < 8 by omega,show 16+(i-16) = i by omega,hi]
  simp [a,b,c,show ¬ i-8 < 8 by omega,show ¬ i-16 < 8 by omega,show i-24 < 8 by omega,show 24+(i-24) = i by omega,hi]

/-- An arbitrary logical payload. The same field can hold a predicate,
    a foreign permission descriptor, or both. -/
structure Word (G : Type) where
  kind : Kind
  bits : UInt32
  extra : G

def words (G : Type) : Values where
  Ty := Kind
  V := Word G
  G := G
  size _ := 4
  align _ := 4
  hasTy w t := w.kind = t
  encode w := pack w.bits
  ghost w := w.extra
  decode t bs g := (unpack bs).map fun w => ⟨t,w,g⟩
  copyable _ := False
  plain _ := none
  plain_copyable _ _ h := by cases h
  align_pos _ := by decide
  align_dvd_size _ := Nat.dvd_refl _
  encode_len _ _ _ := rfl
  roundtrip v t h := by simp [unpack_pack, ← h]
  decode_ty _ _ _ _ h := by obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  decode_ghost _ _ _ _ h := by obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem word_cast {G : Type} (w : UInt32) (g : G) :
    Cast (words G) Kind.u32 Kind.f32 (Word.mk .u32 w g) (Word.mk .f32 w g) :=
  ⟨rfl, by simp [words, unpack_pack], rfl⟩

/-- A dependent proof is built from the user's needs clause. It need
    not be a field of the source. -/
def refineWord {G : Type} (x : Word G) (P : UInt32 → G → Prop)
    (ok : P x.bits x.extra) : {y : Word G // P y.bits y.extra} :=
  ⟨⟨.f32,x.bits,x.extra⟩,ok⟩

theorem refine_cast {G : Type} (w : UInt32) (g : G) (P : UInt32 → G → Prop) (h : P w g) :
    Cast (words G) Kind.u32 Kind.f32 (Word.mk .u32 w g)
      (refineWord ⟨.u32,w,g⟩ P h).val := word_cast w g

theorem no_zero_nonzero {G : Type} (g : G) :
    ¬ ∃ y : {v : Word G // v.bits ≠ 0},
      Cast (words G) Kind.u32 Kind.f32 (Word.mk .u32 0 g) y.val := by
  rintro ⟨⟨v,hv⟩,h⟩
  have e : pack v.bits = pack 0 := h.exactBytes
  exact hv (by simpa only [unpack_pack,Option.some.injEq] using congrArg unpack e)

/-- Instantiate with a stake in any other Corp and an arbitrary predicate.
    The only output replaces the input under the very same ownership frame. -/
theorem foreign (F : Family) (k : Nat) (x : F.S k) (P : F.S k → Prop)
    (w : UInt32) (frame : Holding F) :
    let src := Word.mk .u32 w (P,x)
    ∃ dst : Word ((F.S k → Prop) × F.S k),
      Cast (words _) Kind.u32 Kind.f32 src dst ∧
      join (Holding.single k dst.extra.2) frame = join (Holding.single k x) frame :=
  ⟨⟨.f32,w,P,x⟩,word_cast w (P,x),rfl⟩

theorem no_forge_or_loss (F : Family) (w : UInt32) (x y : Holding F) (h : x ≠ y) :
    ¬ Cast (words (Holding F)) Kind.u32 Kind.f32 (Word.mk .u32 w x) (Word.mk .f32 w y) :=
  reject_change (fun e => h e.symm)

open RangeHeap RunCells
variable {V : Values} {i n a : Nat} {t : V.Ty} {b : Block V}

/-- This changes layer 1 only. It is not a normal typed load. -/
def retag (b : Block V) (d : V.Ty) : Block V :=
  { b with recs := b.recs.map fun r => { r with ty := d } }

theorem find_retag (b : Block V) (d : V.Ty) (off j : Nat) :
    (retag b d).find off j = (b.find off j).map fun r => {r with ty := d} := by
  unfold Block.find retag
  rw [List.find?_map]
  rfl

theorem holdings (S : Setting) (b : Block S.Vs) (d : S.Vs.Ty) (c : Nat) :
    blockRec S (retag b d) c = blockRec S b c := by
  unfold blockRec retag
  induction b.recs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,big_cons,ih]

theorem whole_intro {slots : Nat → Option V.V} (lay : Layout b t n) (al : b.align = a)
    (ok : ∀ j, j < n → cellOk b t (atIndex i (V.size t) j) (slots j)) :
    Accept i (whole t n a slots) (some b) := by
  refine ⟨⟨?_,?_⟩,.inr ⟨t,n,lay,.inr (by rw [lay.size,al]; rfl),?_⟩⟩
  · intro h; cases h
  · intro j
    rw [whole_cells]
    split
    · change (1 : Rat) ≤ 1; grind
    · trivial
  · intro j u f s h
    rw [whole_cells] at h
    split at h
    · cases h
      exact ⟨by assumption,rfl,ok j (by assumption)⟩
    · cases h

/-- An in-place view needs validity on the actual bytes. A padding
    byte need not survive a decode/encode cycle for an arbitrary type. -/
def Accepts (V : Values) (s d : V.Ty) (x y : V.V) : Prop :=
  ∀ bs g, V.decode s bs g = some x → V.decode d bs g = some y

/-- Chaining conversions reuses the original ghost. In particular a
    restored proof on the intermediate value cannot supply a new right. -/
theorem Cast.trans {s d u : V.Ty} {x y z : V.V}
    (h : Cast V s d x y) (k : Cast V d u y z) : Cast V s u x z := by
  have dz := k.target
  rw [h.exactBytes,V.decode_ghost _ _ _ _ h.target] at dz
  exact ⟨h.source,dz,k.exactBytes.trans h.exactBytes⟩

theorem Cast.symm {s d : V.Ty} {x y : V.V} (h : Cast V s d x y) : Cast V d s y x := by
  refine ⟨V.decode_ty _ _ _ _ h.target,?_,h.exactBytes.symm⟩
  rw [h.exactBytes,V.decode_ghost _ _ _ _ h.target]
  exact V.roundtrip _ _ h.source

/-- Installing the converted value in the new carve produces exactly the
    block obtained by installing the original and retagging the carve.
    This compares complete writes, including provenance and ghost records.
    It does not assume an arbitrary old block has canonical padding. -/
theorem retag_put {s d : V.Ty} {x y : V.V} (h : Cast V s d x y) (j : Nat) :
    retag (put b s j x) d = put (retag b d) d j y := by
  have size : V.size d = V.size s := by
    rw [← V.encode_len _ _ (V.decode_ty _ _ _ _ h.target),
        ← V.encode_len _ _ h.source,h.exactBytes]
  simp only [retag,put,List.map_cons,size,h.exactBytes,V.decode_ghost _ _ _ _ h.target]
  rfl

theorem Accepts.trans {s d u : V.Ty} {x y z : V.V}
    (h : Accepts V s d x y) (k : Accepts V d u y z) : Accepts V s u x z :=
  fun bs g read => k bs g (h bs g read)

/-- A cast suffices for an actual-byte view when the source decoder
    admits just one representation of this value. -/
theorem Cast.accepts {s d : V.Ty} {x y : V.V} (h : Cast V s d x y)
    (unique : ∀ bs g, V.decode s bs g = some x → bs = V.encode x) :
    Accepts V s d x y := by
  intro bs g read
  rw [unique bs g read,← V.decode_ghost _ _ _ _ read]
  exact h.target

/-- A two-byte layout where only the source (false) treats the final
    byte as padding. Its encoder happens to zero that byte. -/
private def padded : Values where
  Ty := Bool
  V := Bool
  G := Unit
  size _ := 2
  align _ := 1
  hasTy := Eq
  encode _ := [.data 1, .data 0]
  ghost _ := ()
  decode t bs _ :=
    if bs = [.data 1, .data 0] ∨ (t = false ∧ bs = [.data 1, .uninit])
    then some t else none
  copyable _ := True
  plain _ := some ()
  plain_copyable _ _ _ := trivial
  align_pos _ := by decide
  align_dvd_size _ := Nat.one_dvd _
  encode_len _ _ _ := rfl
  roundtrip _ _ h := by subst_vars; simp
  decode_ty _ _ _ _ h := by split at h <;> cases h; rfl
  decode_ghost _ _ _ _ _ := Subsingleton.elim _ _

/-- Even an exact by-value round trip cannot authorize reading padding
    from an existing allocation as initialized data. -/
theorem padding_counterexample :
    ∃ W : Values.{0}, ∃ s d x y, Cast W s d x y ∧ ¬ Accepts W s d x y := by
  refine ⟨padded,false,true,false,true,⟨rfl,rfl,rfl⟩,?_⟩
  intro accepts
  have bad := accepts [.data 1, .uninit] () rfl
  change (none : Option Bool) = some true at bad
  cases bad

/-- Borrowing keeps the source tag and reads the actual bytes, including
    any padding the encoder would have normalized. -/
def borrowed (m : Mem V) (d : V.Ty) (l : Loc) (y : V.V) : Prop :=
  ∃ block, m.live l.addr.blk = some block ∧ fits block d l.addr.off ∧
    ∃ r, block.find l.addr.off l.cell = some r ∧
      V.decode d (block.read l.addr.off (V.size d)) r.g = some y

theorem read_borrow {m : Mem V} {s d : V.Ty} {l : Loc} {x y : V.V}
    (read : observe m s l = some x) (size : V.size d = V.size s)
    (aligned : ∀ block, m.live l.addr.blk = some block → fits block d l.addr.off)
    (valid : Accepts V s d x y) :
    borrowed m d l y ∧ V.ghost y = V.ghost x := by
  obtain ⟨block,live,h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,r,found,dec⟩ := observe_parts h
  have dst := valid _ _ dec
  exact ⟨⟨block,live,aligned block live,r,found,by rw [size]; exact dst⟩,
    (V.decode_ghost _ _ _ _ dst).trans (V.decode_ghost _ _ _ _ dec).symm⟩

/-- Every replacement must restore a legal source value, including its
    dependent proofs. It must read back as the requested destination. -/
def Writable {A : Type} (V : Values) (s d : V.Ty) (repr : A → V.V) : Prop :=
  ∀ y, V.hasTy y d → ∃ x, Cast V s d (repr x) y ∧ Accepts V s d (repr x) y

/-- Consume the incoming holdings and return the old holdings while
    preserving the frame, without Copy assumptions on either value. -/
theorem replace_borrow {c : Nat} {s d : S.Vs.Ty} {l : Loc} {A P : Type}
    {w : World S} (inv : Inv S w) (I : TypedPlaceMut S c s l A P)
    (p : P) (ready : I.read.ready p) (old y : S.Vs.V)
    (size : S.Vs.size d = S.Vs.size s)
    (aligned : ∀ block, w.mem.live l.addr.blk = some block → fits block d l.addr.off)
    (valid : Accepts S.Vs s d (I.read.value p ready) old)
    (safe : Writable S.Vs s d I.repr) (ty : S.Vs.hasTy y d) (frame : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost y)) frame)) :
    borrowed w.mem d l old ∧ ∃ x m,
      Replace w.mem s l (I.repr x) (I.read.value p ready) m ∧
      Inv S ⟨m, join (I.read.stakes (I.set p x)) (join (S.gst (S.Vs.ghost old)) frame)⟩ ∧
      observe m s l = some (I.repr x) ∧ Cast S.Vs s d (I.repr x) y ∧
      Accepts S.Vs s d (I.repr x) y := by
  obtain ⟨view,g⟩ := read_borrow (via_read inv I.read ready own) size aligned valid
  obtain ⟨x,cast,back⟩ := safe y ty
  rw [S.Vs.decode_ghost _ _ _ _ cast.target] at own
  obtain ⟨⟨m,st⟩,post⟩ := via_write_typed inv I p x ready frame own
  obtain ⟨_,ok,obs⟩ := post _ _ st
  rw [g]
  exact ⟨view,x,m,st,ok,obs,cast,back⟩

theorem retype {s d : V.Ty} {src dst : Nat → Option V.V} {frame : Piece V}
    (old : Accept i (join frame (whole s n a src)) (some b))
    (size : V.size d = V.size s) (align : V.align d ∣ a)
    (validity : ∀ j, j < n → Option.Rel (Accepts V s d) (src j) (dst j)) :
    Accept i (join frame (whole d n a dst)) (some (retag b d)) := by
  obtain ⟨rfl,lay,al,ok⟩ := whole_spec old
  rw [unit_left]
  have newLayout : Layout (retag b d) d n := by
    refine ⟨by rw [size]; exact lay.size, by rw [← al] at align; exact align, ?_⟩
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,off,lt⟩ := lay.records q hq
    rw [size]
    exact ⟨rfl,off,lt⟩
  apply whole_intro newLayout al
  intro j hj
  have before := ok j hj
  have h := validity j hj
  generalize src j = x at before h
  generalize dst j = y at h ⊢
  cases h with
  | none =>
    simp only [cellOk,atIndex,size,find_retag] at *
    rw [before]; rfl
  | some h =>
    obtain ⟨_,r,find,read⟩ := observe_parts before
    have fit := fits_index newLayout hj
    rw [size] at fit
    simp only [atIndex] at find read
    simp only [cellOk,atIndex,Block.observe,fit,ite_true,find_retag,size,find,Option.map_some]
    exact h _ _ read

variable {G : Type}

theorem accepts_word (w : UInt32) (g : G) :
    Accepts (words G) Kind.u32 Kind.f32 (Word.mk .u32 w g) (Word.mk .f32 w g) := by
  intro bs extra h
  obtain ⟨_,hw,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact Option.map_eq_some_iff.mpr ⟨_,hw,rfl⟩

theorem writable_word (G : Type) :
    Writable (words G) Kind.u32 Kind.f32
      (fun x : UInt32 × G => Word.mk .u32 x.1 x.2) := by
  rintro ⟨k,w,g⟩ (h : k = Kind.f32)
  subst k
  exact ⟨(w,g),word_cast w g,accepts_word w g⟩

/-- Reading a nonzero word as bits is safe. Writing arbitrary bits back
    through that view would let zero violate the original refinement. -/
theorem reject_nonzero_write (g : G) :
    ¬ Writable (words G) Kind.u32 Kind.f32
      (fun x : {w : UInt32 // w ≠ 0} × G => Word.mk .u32 x.1.val x.2) := by
  intro safe
  obtain ⟨x,h,_⟩ := safe (Word.mk .f32 0 g) rfl
  have e : pack 0 = pack x.1.val := h.exactBytes
  exact x.1.property (by simpa only [unpack_pack,Option.some.injEq] using congrArg unpack e.symm)

/-- One constructor for both owners. A Box is a single initialized cell.
    A Vec holds an initialized prefix and an arbitrary number of holes. -/
def slots (k : Kind) (xs : List (UInt32 × G)) (j : Nat) : Option (Word G) :=
  xs[j]?.map fun p => ⟨k,p.1,p.2⟩

theorem vec {b : Block (words G)} {frame : Piece (words G)}
    (xs : List (UInt32 × G)) (capacity : xs.length ≤ n)
    (old : Accept i (join frame (whole (V := words G) Kind.u32 n a (slots .u32 xs))) (some b)) :
    let out := retag b Kind.f32
    out.toBlock = b.toBlock ∧ out.tag = b.tag ∧ xs.length ≤ n ∧
    Accept i (join frame (whole (V := words G) Kind.f32 n a (slots .f32 xs))) (some out) := by
  refine ⟨rfl,rfl,capacity,retype old rfl ?_ ?_⟩
  · obtain ⟨_,lay,al,_⟩ := whole_spec old
    rw [← al]
    exact lay.align
  · intro j _
    simp only [slots]
    cases xs[j]? with
    | none => exact .none
    | some p => exact .some (accepts_word p.1 p.2)

theorem box {b : Block (words G)} {frame : Piece (words G)}
    (x : UInt32 × G)
    (old : Accept i (join frame (whole (V := words G) Kind.u32 1 a (slots .u32 [x]))) (some b)) :
    Accept i (join frame (whole (V := words G) Kind.f32 1 a (slots .f32 [x])))
      (some (retag b Kind.f32)) :=
  (vec [x] (Nat.le_refl 1) old).2.2.2

theorem no_alias {s : Nat → Option V.V} {x : Piece V} (other : x ≠ empty) :
    ¬ Accept i (join x (whole t n a s)) (some b) :=
  fun h => other (whole_spec h).1

/-- Non-vacuity for every source length and capacity. Build the actual
    block by writing the live prefix, leaving spare cells uninitialized. -/
theorem source (xs : List (UInt32 × G)) (cap : xs.length ≤ n) (base : Nat) :
    ∃ b : Block (words G), b.live = true ∧ b.tag = 0 ∧
      Accept base (join empty (whole (V := words G) Kind.u32 n 4 (slots .u32 xs))) (some b) := by
  rw [← List.reverse_reverse xs] at cap ⊢
  generalize xs.reverse = ys at cap ⊢
  induction ys with
  | nil =>
    rw [List.reverse_nil]
    refine ⟨Block.fresh 0 (n * 4) 4,rfl,rfl,?_⟩
    rw [unit_left]
    apply whole_intro
    · exact ⟨rfl,Nat.dvd_refl 4,by simp [Block.fresh]⟩
    · rfl
    · intro j _
      simp only [slots,List.getElem?_nil,Option.map_none]
      rfl
  | cons x ys ih =>
    rw [List.reverse_cons] at cap ⊢
    generalize ys.reverse = xs at ih cap ⊢
    simp only [List.length_append,List.length_singleton] at cap
    obtain ⟨b,live,tag,h⟩ := ih (by omega)
    obtain ⟨_,lay,al,ok⟩ := whole_spec h
    let v := Word.mk .u32 x.1 x.2
    have ty : (words G).hasTy v Kind.u32 := rfl
    refine ⟨put b Kind.u32 xs.length v,live,tag,?_⟩
    rw [unit_left]
    apply whole_intro (put_layout lay cap v) al
    intro j hj
    by_cases eq : j = xs.length
    · subst j
      simp only [slots,List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero,Option.map_some,cellOk]
      exact observe_store (fits_index lay cap) ty rfl (L := b.recs) rfl rfl rfl
    · by_cases lt : j < xs.length
      · have hj' := ok j hj
        simp only [slots,List.getElem?_append_left lt,List.getElem?_eq_getElem lt,
          Option.map_some,cellOk] at hj' ⊢
        exact (put_other ty (Ne.symm eq)).trans hj'
      · have hj' := ok j hj
        have le : (xs ++ [x]).length ≤ j := by simp; omega
        simp only [slots,List.getElem?_eq_none le,List.getElem?_eq_none (Nat.le_of_not_gt lt),
          Option.map_none,cellOk] at hj' ⊢
        simpa [Block.find,put,Block.isAt,atIndex,Ne.symm eq] using hj'

theorem update_books {v : View (words G)} {b : Block (words G)} (seen : v i = some b)
    (xs : List (UInt32 × G)) (cap : xs.length ≤ n) (fr stored : Stake (words G))
    (old : books v (join (join fr (single i (whole (V := words G) Kind.u32 n a (slots .u32 xs)))) stored)) :
    books (v.put i (retag b Kind.f32))
      (join (join fr (single i (whole (V := words G) Kind.f32 n a (slots .f32 xs)))) stored) := by
  intro j
  have hj := old j
  change Accept j (join (join (fr j) (single i _ j)) (stored j)) _ at hj ⊢
  by_cases eq : j = i
  · subst j
    simp only [seen,View.put,single,ite_true] at hj ⊢
    rw [assoc,comm _ (stored i),← assoc] at hj ⊢
    exact (vec xs cap hj).2.2.2
  · simpa [single,View.put,eq] using hj

section WorldCast
variable {R : Nat → Type} [∀ j, Charter (R j)]
  (stake : G → Holding (family (words G) R))
  (others : ∀ j, Corp (words G) (family (words G) R) (j+1))

noncomputable def system : Setting where
  Vs := words G
  F := family (words G) R
  gst := stake
  gst_copy _ h := False.elim h
  C := fun | 0 => corp (words G) R | j+1 => others j

noncomputable def owner (R : Nat → Type) [∀ j, Charter (R j)]
    (i n a : Nat) (t : Kind) (xs : List (UInt32 × G)) : Holding (family (words G) R) :=
  Holding.single 0 (single i (whole (V := words G) t n a (slots t xs)))

/-- Proposed erased transition, independent of any backend. The rest
    includes the receipt and any foreign permissions outside this owner. -/
theorem world {m : Mem (words G)} {b : Block (words G)}
    (frame : Holding (family (words G) R)) (xs : List (UInt32 × G)) (cap : xs.length ≤ n)
    (live : m.live i = some b) (tag : b.tag = 0)
    (inv : Inv (system stake others) ⟨m,join frame (owner R i n a .u32 xs)⟩) :
    Inv (system stake others)
      ⟨m.set i (retag b Kind.f32),join frame (owner R i n a .f32 xs)⟩ := by
  let S := system stake others
  obtain ⟨at_i,alive⟩ := Mem.live_some live
  have lt : i < m.next := lt_next (S := S) inv.1 at_i
  refine ⟨⟨fun j hj => ?_,fun j z hz => ?_⟩,fun t => ?_⟩
  · change m.next ≤ j at hj
    have ne : j ≠ i := by omega
    rw [Mem.set_blocks,ite_eq_right ne]
    exact inv.1.1 j hj
  · rw [Mem.set_blocks] at hz
    split at hz
    · cases hz
      obtain ⟨keys,_⟩ := inv.1.2 i b at_i
      refine ⟨?_,fun h => by change b.live = false at h; cases alive.symm.trans h⟩
      unfold retag
      exact (List.map_map (l := b.recs) (g := Rec.key) (f := fun r => {r with ty := Kind.f32})).symm ▸ keys
    · exact inv.1.2 j z hz
  · obtain ⟨e,before,after⟩ := recTotal_split (m := m) (S := S) inv.1 at_i t
    have keep : recTotal S (m.set i (retag b Kind.f32)) t = recTotal S m t := by
      exact (after (retag b Kind.f32)).trans ((congrArg (fun z => join z e) (holdings S b Kind.f32 t)).trans before.symm)
    have books := inv.2 t
    dsimp only at books ⊢
    erw [keep,view_set (b2 := retag b Kind.f32) live alive rfl,tag]
    cases t with
    | succ j =>
      rw [ite_eq_right (Nat.zero_ne_add_one j)]
      exact books
    | zero =>
      have seen : m.view 0 i = some b := by simp [Mem.view,live,tag]
      exact update_books (a := a) seen xs cap (frame 0) (recTotal S m 0) books

end WorldCast
end Proverb.Machine.GhostCast

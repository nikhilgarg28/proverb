/-
The Heap's books with one claim per byte, so that a block can be split and
its pieces cut into cells of different types (RFC 0090 `heap.bytes`).
`std::heap` keeps these books. `RangeHeap.lean` is the case of a block that
is one run.

A stake has three parts. The block's token says its size and alignment, and
only who may retire the block needs it. Each byte is held by one owner, raw
or as part of a run of cells. Each cell is held as before, in fractions.

An empty block still has one claim, at its offset: without it a stake could
say nothing of the block, and the cells made from it could be made twice.
That claim says it stands on no byte, so it is never taken for a real one.

The books say two things. What each claim says is so (`books`), and the
claims that are out account for all of the Heap's memory (`Accounted`). The
second is what makes a claim linear in more than its type: no exchange can
turn the claim to a value into a claim to nothing (`never_lost`).
-/
import Proverb.Machine.Contiguous

namespace Proverb.Machine.ByteHeap
open Charter RunCells
variable {V : Values}

/-- A part with one owner. -/
inductive Own (α : Type _) where
  | none
  | held (a : α)
  | bad

namespace Own
variable {α : Type _}

def combine : Own α → Own α → Own α
  | .none, x => x
  | x, .none => x
  | _, _ => .bad

instance : Charter (Own α) where
  join := combine
  valid x := x ≠ .bad
  empty := .none
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b h := by cases a <;> cases b <;> simp_all [combine]
  valid_empty := by simp

theorem keep {x y : Own α} {a : α} (h : valid (join x y)) (e : x = .held a) :
    join x y = .held a := by
  subst e; cases y <;> simp_all [join, valid, combine]

theorem alone {x : Own α} {a : α} (h : valid (join x (.held a))) : x = .none := by
  cases x <;> simp_all [join, valid, combine]

end Own

/-- How a held byte is used: not yet, or in a run of `count` cells of `size`
    bytes from `base`. -/
inductive Carve where
  | raw
  | cells (base : Loc) (size count : Nat)

/-- What the owner of a byte knows: the alignment of its block, how many bytes
    are really there (one, or none for an empty block), and how it is used. -/
structure Held where
  align : Nat
  real : Nat
  use : Carve

@[ext] structure Stake (V : Values) where
  blk : Nat → Own (Nat × Nat)
  byte : Addr → Own Held
  cell : Loc → CellPart V

noncomputable instance : Charter (Stake V) where
  join x y := ⟨join x.blk y.blk, join x.byte y.byte, join x.cell y.cell⟩
  valid x := valid x.blk ∧ valid x.byte ∧ valid x.cell
  empty := ⟨empty, empty, empty⟩
  comm _ _ := Stake.ext (comm _ _) (comm _ _) (comm _ _)
  assoc a b c := by simp only [assoc]
  unit a := by simp only [unit]
  valid_part _ _ h := ⟨valid_part _ _ h.1, valid_part _ _ h.2.1, valid_part _ _ h.2.2⟩
  valid_empty := ⟨valid_empty, valid_empty, valid_empty⟩

/-- The claims a range of `w` bytes covers: one for each byte, or one for a
    range of none. -/
def span (w : Nat) : Nat := max w 1

def Spans (l : Loc) (w : Nat) (b : Addr) : Prop :=
  b.blk = l.addr.blk ∧ l.addr.off ≤ b.off ∧ b.off < l.addr.off + span w

instance (l : Loc) (w : Nat) (b : Addr) : Decidable (Spans l w b) := by
  unfold Spans; infer_instance

theorem spans_start (l : Loc) (w : Nat) : Spans l w l.addr :=
  ⟨rfl, Nat.le_refl _, by simp only [span]; omega⟩

/-- `l` is a cell of the run. -/
def InRun (l a : Loc) (size count : Nat) : Prop := ∃ i < count, l = a.elem size i

/-- May a cell or record of width `w` at `l` cover a byte used like this? -/
def allows (l : Loc) (w : Nat) : Own Held → Prop
  | .none => True
  | .held ⟨_, _, .cells a size count⟩ => w = size ∧ InRun l a size count
  | _ => False

/-- `foundation::typed::store_hits`: would a write of `w` bytes at `l`
    replace a record of width `w'` at `l'`? -/
def Hits (l : Loc) (w : Nat) (l' : Loc) (w' : Nat) : Prop :=
  l = l' ∨ l.addr.blk = l'.addr.blk ∧
    0 < w ∧ l'.addr.off < l.addr.off + w ∧ l.addr.off < l'.addr.off + span w'

/-- A hit needs a byte in both ranges. -/
theorem Hits.shared {l l' : Loc} {w w' : Nat} (h : Hits l w l' w') :
    ∃ b, Spans l w b ∧ Spans l' w' b := by
  rcases h with rfl | ⟨blk, pos, lo, hi⟩
  · exact ⟨_, spans_start _ _, spans_start _ _⟩
  · refine ⟨⟨l.addr.blk, max l.addr.off l'.addr.off⟩, ⟨rfl, ?_, ?_⟩, ⟨blk, ?_, ?_⟩⟩ <;>
      simp only [span] at * <;> omega

/-- The locations in use, each with its width: memory's records, and the
    cells some stake speaks of. -/
def used (v : View V) (cell : Loc → CellPart V) (l : Loc) (w : Nat) : Prop :=
  (∃ b r, v l.addr.blk = some b ∧ r ∈ b.recs ∧ r.key = (l.addr.off, l.cell) ∧ V.size r.ty = w) ∨
  ∃ t f s, cell l = .part t f s ∧ V.size t = w

/-- What is in use lies in a live block, on bytes used for it, and no write
    to one place in use reaches another. -/
structure Laid (v : View V) (U : Loc → Nat → Prop) (byte : Addr → Own Held) : Prop where
  inside : ∀ {l w}, U l w → ∃ b, v l.addr.blk = some b ∧ l.addr.off < span b.size
  fits : ∀ {l w b}, U l w → Spans l w b → allows l w (byte b)
  apart : ∀ {l w l' w'}, U l w → U l' w' → l ≠ l' → ¬ Hits l w l' w'

/-- Giving up places and bytes keeps the rest laid out. -/
theorem Laid.sub {v v' : View V} {U U' : Loc → Nat → Prop} {B B' : Addr → Own Held}
    (h : Laid v U B) (hu : ∀ l w, U' l w → U l w) (hb : ∀ b, B' b = .none ∨ B' b = B b)
    (hv : ∀ l w, U' l w → v' l.addr.blk = v l.addr.blk) : Laid v' U' B' where
  inside u := hv _ _ u ▸ h.inside (hu _ _ u)
  fits {l w b} u s := by
    rcases hb b with e | e <;> rw [e]
    · trivial
    · exact h.fits (hu _ _ u) s
  apart u u' ne := h.apart (hu _ _ u) (hu _ _ u') ne

def BlkOk (v : View V) (i : Nat) (p : Own (Nat × Nat)) : Prop :=
  ∀ n al, p = .held (n, al) → ∃ b, v i = some b ∧ b.size = n ∧ b.align = al

def ByteOk (v : View V) (a : Addr) (p : Own Held) : Prop :=
  ∀ h, p = .held h → ∃ b, v a.blk = some b ∧ a.off < span b.size ∧ a.off + h.real ≤ b.size ∧
    b.align = h.align

def PartOk (v : View V) (l : Loc) (p : CellPart V) : Prop :=
  ∀ t f s, p = .part t f s → ∃ b, v l.addr.blk = some b ∧ fits b t l.addr.off ∧ cellOk b t l s

structure books (v : View V) (x : Stake V) : Prop where
  ok : valid x
  blk : ∀ i, BlkOk v i (x.blk i)
  byte : ∀ a, ByteOk v a (x.byte a)
  cell : ∀ l, PartOk v l (x.cell l)
  laid : Laid v (used v x.cell) x.byte

theorem used_join {v : View V} {x y : Loc → CellPart V} (ok : valid (join x y)) {l : Loc} {w : Nat}
    (h : used v x l w) : used v (join x y) l w := by
  rcases h with h | ⟨t, f, s, e, hw⟩
  · exact .inl h
  · obtain ⟨g, hg⟩ := cell_part (b := y l) (ok l) e
    exact .inr ⟨t, g, s, hg, hw⟩

theorem drop {v : View V} {x y : Stake V} (h : books v (join x y)) : books v x where
  ok := valid_part _ _ h.ok
  blk i n al e := h.blk i n al (Own.keep (h.ok.1 i) e)
  byte a p e := h.byte a p (Own.keep (h.ok.2.1 a) e)
  cell l t f s e := by
    obtain ⟨g, hg⟩ := cell_part (b := y.cell l) (h.ok.2.2 l) e
    exact h.cell l t g s hg
  laid := by
    refine h.laid.sub (fun _ _ => used_join h.ok.2.2) (fun b => ?_) (fun _ _ _ => rfl)
    cases e : x.byte b with
    | none => exact .inl rfl
    | held p => exact .inr (Own.keep (h.ok.2.1 b) e).symm
    | bad => exact absurd (valid_part _ _ (h.ok.2.1 b)) (by rw [e]; simp [valid])

/-- The claims out leave nothing in the Heap's memory unclaimed: each block,
    each of its bytes, and each cell of the runs cut from them, whole. A run
    is cut from all of the bytes it spans, and no others say they are of it. -/
structure Accounted (v : View V) (x : Stake V) : Prop where
  blk : ∀ {i b}, v i = some b → ∃ p, x.blk i = .held p
  byte : ∀ {a b}, v a.blk = some b → a.off < span b.size → ∃ p, x.byte a = .held p
  run : ∀ {a al real base size count}, x.byte a = .held ⟨al, real, .cells base size count⟩ →
    Spans base (count * size) a ∧ ∀ b, Spans base (count * size) b → x.byte b = x.byte a
  cell : ∀ {a al real base size count l}, x.byte a = .held ⟨al, real, .cells base size count⟩ →
    InRun l base size count → ∃ t s, x.cell l = .part t .one s

/-- `n` bytes from `a` of a block aligned to `al`, all used like `c`. -/
def fill (a : Loc) (n al : Nat) (c : Carve) : Stake V :=
  ⟨fun _ => .none, fun b => if Spans a n b then .held ⟨al, min n 1, c⟩ else .none, fun _ => .none⟩

def token (i n al : Nat) : Stake V :=
  ⟨fun j => if j = i then .held (n, al) else .none, fun _ => .none, fun _ => .none⟩

noncomputable def born (a : Addr) (n al : Nat) : Stake V :=
  join (token a.blk n al) (fill ⟨⟨a.blk, 0⟩, 0⟩ n al .raw)

/-- `Loc::byte`: `k` bytes further on. -/
def _root_.Proverb.Machine.Loc.byte (a : Loc) (k : Nat) : Loc := a.elem 1 k

/-- `Bytes::split_at` and `join` change no books: the two pieces are the
    whole. Both must hold a byte, or the byte an empty range stands on would
    be counted twice. -/
theorem split_at (a : Loc) (n al k : Nat) (c : Carve) (pos : 0 < k) (lt : k < n) :
    join (fill a k al c) (fill (a.byte k) (n - k) al c) = (fill a n al c : Stake V) := by
  have one : min k 1 = min n 1 ∧ min (n - k) 1 = min n 1 := by omega
  refine Stake.ext (funext fun _ => rfl) (funext fun b => ?_) (funext fun _ => rfl)
  show join (if Spans a k b then Own.held _ else _) (if Spans (a.byte k) (n - k) b then _ else _) =
    (if Spans a n b then _ else _)
  have either : Spans a n b ↔ Spans a k b ∨ Spans (a.byte k) (n - k) b := by
    simp only [Spans, Loc.byte, Loc.elem, span]; omega
  have both : ¬ (Spans a k b ∧ Spans (a.byte k) (n - k) b) := by
    simp only [Spans, Loc.byte, Loc.elem, span]; omega
  rw [one.1, one.2]
  by_cases l : Spans a k b <;> by_cases r : Spans (a.byte k) (n - k) b
  · exact (both ⟨l, r⟩).elim
  all_goals simp [l, r, either, join, Own.combine]

section fill
variable {v : View V} {x : Stake V} {a : Loc} {n al : Nat} {c : Carve}

theorem fill_byte (b : Addr) :
    (fill a n al c : Stake V).byte b =
      if Spans a n b then .held ⟨al, min n 1, c⟩ else .none := rfl

/-- Whoever holds the range is its only owner. -/
theorem fill_alone (h : valid (join x (fill a n al c))) {b : Addr} (s : Spans a n b) :
    x.byte b = .none := by
  refine Own.alone (a := ⟨al, min n 1, c⟩) ?_
  have := h.2.1 b
  change valid (join (x.byte b) (if _ then _ else _)) at this
  rwa [ite_eq_left s] at this

theorem fill_in (h : valid (join x (fill a n al c))) {b : Addr} (s : Spans a n b) :
    (join x (fill a n al c)).byte b = .held ⟨al, min n 1, c⟩ := by
  change join (x.byte b) (if _ then _ else _) = _
  rw [fill_alone h s, ite_eq_left s]; rfl

theorem fill_out {b : Addr} (s : ¬ Spans a n b) :
    (join x (fill a n al c)).byte b = x.byte b := by
  change join (x.byte b) (if _ then _ else _) = _
  rw [ite_eq_right s]; exact unit _

/-- The range lies in one live block, whose alignment its owner knows. -/
theorem fill_block (h : books v (join x (fill a n al c))) :
    ∃ b, v a.addr.blk = some b ∧ a.addr.off + span n ≤ span b.size ∧
      a.addr.off + n ≤ b.size ∧ b.align = al := by
  let last : Addr := ⟨a.addr.blk, a.addr.off + span n - 1⟩
  have s : Spans a n last := ⟨rfl, by simp only [last, span]; omega, by simp only [last, span]; omega⟩
  obtain ⟨b, hb, lt, le, e⟩ := h.byte last _ (fill_in h.ok s)
  simp only [last, span] at lt le
  exact ⟨b, hb, by simp only [span]; omega, by omega, e⟩

/-- Two ranges of one block know one alignment, so `join` has one to keep. -/
theorem same_align {b : Loc} {m al' : Nat} {c' : Carve} (blk : a.addr.blk = b.addr.blk)
    (h : books v (join x (join (fill a n al c) (fill b m al' c')))) : al = al' := by
  rw [← assoc] at h
  obtain ⟨_, hr, _, _, r⟩ := fill_block h
  obtain ⟨_, hl, _, _, l⟩ := fill_block (drop h)
  rw [blk, hr] at hl
  cases hl
  exact l.symm.trans r

/-- Nothing in use covers a raw byte. -/
theorem raw_clean (h : books v (join x (fill a n al .raw))) {l : Loc} {w : Nat} {b : Addr}
    (u : used v (join x (fill a n al .raw)).cell l w) (s : Spans l w b) : ¬ Spans a n b := by
  intro inside
  have := h.laid.fits u s
  rw [fill_in h.ok inside] at this
  exact this

end fill

theorem cell_fill (x : Stake V) (a : Loc) (n al : Nat) (c : Carve) :
    (join x (fill a n al c)).cell = x.cell := funext fun _ => unit _

theorem blk_fill (x : Stake V) (a : Loc) (n al : Nat) (c : Carve) :
    (join x (fill a n al c)).blk = x.blk := funext fun _ => unit _

/-! ### Births and retires -/

theorem at_born {v : View V} {x : Stake V} {i n al : Nat} (h : books v (join x (born ⟨i, 0⟩ n al))) :
    x.blk i = .none ∧ (∀ a : Addr, a.blk = i → x.byte a = .none) ∧
    (∀ l w, used v x.cell l w → l.addr.blk ≠ i) ∧
    ∃ b, v i = some b ∧ b.size = n ∧ b.align = al ∧ b.recs = [] := by
  rw [born, ← assoc] at h
  have tok := drop h
  have e : x.blk i = .none := by
    refine Own.alone (a := (n, al)) ?_
    have := tok.ok.1 i
    change valid (join (x.blk i) (if i = i then _ else _)) at this
    rwa [ite_eq_left rfl] at this
  obtain ⟨b, hb, size, align⟩ := tok.blk i n al (by
    change join (x.blk i) (if i = i then _ else _) = _
    rw [e, ite_eq_left rfl]; rfl)
  have cover : ∀ a : Addr, a.blk = i → a.off < span b.size → Spans ⟨⟨i, 0⟩, 0⟩ n a :=
    fun a ha lt => ⟨ha, Nat.zero_le _, by simpa [size] using lt⟩
  have cells : (join (join x (token i n al)) (fill ⟨⟨i, 0⟩, 0⟩ n al .raw)).cell = x.cell := by
    rw [cell_fill]; exact funext fun _ => unit _
  have free : ∀ l w, used v x.cell l w → l.addr.blk ≠ i := by
    intro l w u here
    have u' := cells.symm ▸ u
    obtain ⟨b', hb', lt⟩ := h.laid.inside u'
    rw [here, hb] at hb'
    cases hb'
    exact raw_clean h u' (spans_start l w) (cover _ here lt)
  refine ⟨e, fun a ha => ?_, free, b, hb, size, align, ?_⟩
  · cases ex : x.byte a with
    | none => rfl
    | bad => exact absurd (drop tok).ok.2.1 (fun k => k a ex)
    | held p =>
      obtain ⟨b', hb', lt, _⟩ := (drop tok).byte a p ex
      rw [ha, hb] at hb'
      cases hb'
      have := fill_alone h.ok (cover a ha lt)
      rw [show (join x (token i n al)).byte a = x.byte a from unit _, ex] at this
      cases this
  · refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
    exact free ⟨⟨i, r.off⟩, r.cell⟩ _ (.inl ⟨b, r, hb, hr, rfl, rfl⟩) rfl

theorem retire_ok {v : View V} {x : Stake V} {i n al : Nat}
    (h : books v (join x (born ⟨i, 0⟩ n al))) : books (v.drop i) x := by
  obtain ⟨blk, byte, free, _⟩ := at_born h
  have old := drop h
  have other : ∀ {j}, j ≠ i → (v.drop i) j = v j := fun ne => ite_eq_right ne
  have less : ∀ l w, used (v.drop i) x.cell l w → used v x.cell l w := by
    rintro l w (⟨b, r, hb, rest⟩ | u)
    · by_cases e : l.addr.blk = i
      · simp [View.drop, e] at hb
      · exact .inl ⟨b, r, other e ▸ hb, rest⟩
    · exact .inr u
  refine ⟨old.ok, fun j n al e => ?_, fun a p e => ?_, fun l t f s e => ?_,
    old.laid.sub less (fun _ => .inr rfl) (fun l w u => other (free l w (less l w u)))⟩
  · rw [other (fun k => by rw [k, blk] at e; cases e)]; exact old.blk j n al e
  · rw [other (fun k => by rw [byte a k] at e; cases e)]; exact old.byte a p e
  · rw [other (free l _ (.inr ⟨t, f, s, e, rfl⟩))]; exact old.cell l t f s e

theorem born_ok {v : View V} {x : Stake V} {i n al : Nat} (tag : Nat) (h : books v x)
    (hi : v i = none) : books (v.put i (Block.fresh tag n al)) (join x (born ⟨i, 0⟩ n al)) := by
  have blk : x.blk i = .none := by
    cases e : x.blk i with
    | none => rfl
    | bad => exact absurd e (h.ok.1 i)
    | held p => obtain ⟨_, hb, _⟩ := h.blk i p.1 p.2 e; rw [hi] at hb; cases hb
  have byte : ∀ a : Addr, a.blk = i → x.byte a = .none := by
    intro a ha
    cases e : x.byte a with
    | none => rfl
    | bad => exact absurd e (h.ok.2.1 a)
    | held p => obtain ⟨_, hb, _⟩ := h.byte a p e; rw [ha, hi] at hb; cases hb
  have free : ∀ l w, used v x.cell l w → l.addr.blk ≠ i := by
    intro l w u e
    obtain ⟨_, hb, _⟩ := h.laid.inside u
    rw [e, hi] at hb; cases hb
  have other : ∀ {j}, j ≠ i → (v.put i (Block.fresh tag n al)) j = v j := fun ne => ite_eq_right ne
  have here : (v.put i (Block.fresh tag n al)) i = some (Block.fresh tag n al) := ite_eq_left rfl
  have cells : (join x (born ⟨i, 0⟩ n al)).cell = x.cell := by
    refine funext fun l => ?_
    exact unit _
  have blks : ∀ j, (join x (born ⟨i, 0⟩ n al)).blk j = if j = i then .held (n, al) else x.blk j := by
    intro j
    change join (x.blk j) (join (if j = i then _ else _) Own.none) = _
    split
    · subst j; rw [blk]; rfl
    · exact unit _
  have bytes : ∀ a, (join x (born ⟨i, 0⟩ n al)).byte a =
      if Spans ⟨⟨i, 0⟩, 0⟩ n a then .held ⟨al, min n 1, .raw⟩ else x.byte a := by
    intro a
    change join (x.byte a) (join Own.none (if Spans ⟨⟨i, 0⟩, 0⟩ n a then _ else _)) = _
    split
    · rw [byte a (by rename_i s; exact s.1)]; rfl
    · exact unit _
  have less : ∀ l w, used (v.put i (Block.fresh tag n al)) x.cell l w → used v x.cell l w := by
    rintro l w (⟨b, r, hb, hr, rest⟩ | u)
    · by_cases e : l.addr.blk = i
      · rw [e, here] at hb; cases hb; cases hr
      · exact .inl ⟨b, r, other e ▸ hb, hr, rest⟩
    · exact .inr u
  have old := h.laid.sub (v' := v.put i (Block.fresh tag n al)) less (fun _ => .inr rfl)
    (fun l w u => other (free l w (less l w u)))
  refine ⟨⟨fun j => ?_, fun a => ?_, ?_⟩, fun j m am e => ?_, fun a p e => ?_, ?_, ?_⟩
  · rw [blks]; split
    · simp [valid]
    · exact h.ok.1 j
  · rw [bytes]; split
    · simp [valid]
    · exact h.ok.2.1 a
  · rw [cells]; exact h.ok.2.2
  · rw [blks] at e; split at e
    · subst j; cases e; exact ⟨_, here, rfl, rfl⟩
    · rw [other (by assumption)]; exact h.blk j m am e
  · rw [bytes] at e; split at e
    · rename_i s
      cases e
      have := s.2.2
      simp only [span, Nat.zero_add] at this
      exact ⟨_, by rw [s.1]; exact here, by simp only [Block.fresh, span]; omega,
        by simp only [Block.fresh]; omega, rfl⟩
    · rw [other (fun k => by rw [byte a k] at e; cases e)]; exact h.byte a p e
  · rw [cells]
    intro l t f s e
    rw [other (free l _ (.inr ⟨t, f, s, e, rfl⟩))]; exact h.cell l t f s e
  · rw [cells]
    refine ⟨old.inside, fun {l w b} u s => ?_, old.apart⟩
    rw [bytes, ite_eq_right (fun k => free l w (less l w u) (s.1.symm.trans k.1))]
    exact old.fits u s

theorem Accounted.empty : Accounted (fun _ => none) (empty : Stake V) :=
  ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

theorem Accounted.born {v : View V} {x : Stake V} {i n al : Nat} (tag : Nat) (h : books v x)
    (hi : v i = none) (all : Accounted v x) :
    Accounted (v.put i (Block.fresh tag n al)) (join x (born ⟨i, 0⟩ n al)) := by
  have ok := (born_ok (n := n) (al := al) tag h hi).ok
  rw [ByteHeap.born, ← assoc] at ok ⊢
  have blks : ∀ j, (join (join x (token i n al)) (fill ⟨⟨i, 0⟩, 0⟩ n al .raw)).blk j =
      join (x.blk j) (if j = i then .held (n, al) else .none) := fun j => unit _
  have none : x.blk i = .none := by
    refine Own.alone (a := (n, al)) ?_
    have := ok.1 i
    rwa [blks, ite_eq_left rfl] at this
  have off : ∀ {b}, ¬ Spans ⟨⟨i, 0⟩, 0⟩ n b →
      (join (join x (token i n al)) (fill ⟨⟨i, 0⟩, 0⟩ n al .raw)).byte b = x.byte b :=
    fun s => (fill_out s).trans (unit _)
  have old : ∀ {a p}, (join (join x (token i n al)) (fill ⟨⟨i, 0⟩, 0⟩ n al .raw)).byte a = .held p →
      p.use ≠ .raw → x.byte a = .held p := by
    intro a p e use
    by_cases s : Spans ⟨⟨i, 0⟩, 0⟩ n a
    · rw [fill_in ok s] at e; cases e; exact absurd rfl use
    · rwa [off s] at e
  have away : ∀ {a p}, x.byte a = .held p → ¬ Spans ⟨⟨i, 0⟩, 0⟩ n a := by
    intro a p e s
    obtain ⟨_, hb, _⟩ := h.byte a p e
    rw [s.1, hi] at hb; cases hb
  refine ⟨fun {j b} hb => ?_, fun {a b} hb lt => ?_, fun {a _ _ base size count} e => ?_,
    fun {a _ _ base size count l} e hl => ?_⟩
  · rw [blks]
    by_cases ej : j = i
    · subst j; rw [none, ite_eq_left rfl]; exact ⟨_, rfl⟩
    · rw [show (v.put i (Block.fresh tag n al)) j = v j from ite_eq_right ej] at hb
      rw [ite_eq_right ej, show join (x.blk j) Own.none = x.blk j from unit _]
      exact all.blk hb
  · by_cases ej : a.blk = i
    · rw [ej, show (v.put i (Block.fresh tag n al)) i = _ from ite_eq_left rfl] at hb
      cases hb
      exact ⟨_, fill_in ok ⟨ej, Nat.zero_le _, by simpa [Block.fresh] using lt⟩⟩
    · rw [show (v.put i (Block.fresh tag n al)) a.blk = v a.blk from ite_eq_right ej] at hb
      rw [off fun s => ej s.1]; exact all.byte hb lt
  · have was := old e (by simp)
    obtain ⟨here, same⟩ := all.run was
    refine ⟨here, fun b sb => ?_⟩
    rw [off (away was), ← same b sb]
    exact off (away ((same b sb).trans was))
  · obtain ⟨t, s, hc⟩ := all.cell (old e (by simp)) hl
    refine ⟨t, s, ?_⟩
    rw [cell_fill]; exact (unit _).trans hc

theorem Accounted.retire {v : View V} {x : Stake V} {i n al : Nat}
    (h : books v (join x (ByteHeap.born ⟨i, 0⟩ n al)))
    (all : Accounted v (join x (ByteHeap.born ⟨i, 0⟩ n al))) : Accounted (v.drop i) x := by
  obtain ⟨_, _, _, blk, hblk, size, _, _⟩ := at_born h
  have ok := h.ok
  rw [ByteHeap.born, ← assoc] at ok all
  have there : ∀ {j b}, (v.drop i) j = some b → j ≠ i ∧ v j = some b := by
    intro j b hb
    by_cases e : j = i
    · simp [View.drop, e] at hb
    · exact ⟨e, by rwa [show (v.drop i) j = v j from ite_eq_right e] at hb⟩
  have off : ∀ {b}, ¬ Spans ⟨⟨i, 0⟩, 0⟩ n b →
      (join (join x (token i n al)) (fill ⟨⟨i, 0⟩, 0⟩ n al .raw)).byte b = x.byte b :=
    fun s => (fill_out s).trans (unit _)
  have away : ∀ {a p}, x.byte a = .held p → ¬ Spans ⟨⟨i, 0⟩, 0⟩ n a := by
    intro a p e s
    have := fill_alone ok s
    rw [show (join x (token i n al)).byte a = x.byte a from unit _, e] at this
    cases this
  refine ⟨fun {j b} hb => ?_, fun {a b} hb lt => ?_, fun {a _ _ base size count} e => ?_,
    fun {a _ _ base size count l} e hl => ?_⟩
  · obtain ⟨ne, hb⟩ := there hb
    obtain ⟨p, e⟩ := all.blk hb
    refine ⟨p, ?_⟩
    rw [← e, blk_fill]
    exact ((congrArg (join (x.blk j)) (ite_eq_right ne)).trans (unit _)).symm
  · obtain ⟨ne, hb⟩ := there hb
    rw [← off fun s => ne s.1]; exact all.byte hb lt
  · obtain ⟨here, same⟩ := all.run ((off (away e)).trans e)
    refine ⟨here, fun b sb => ?_⟩
    have was := same b sb
    rw [off (away e)] at was
    by_cases s : Spans ⟨⟨i, 0⟩, 0⟩ n b
    · rw [fill_in ok s, e] at was; cases was
    · rwa [off s] at was
  · obtain ⟨t, s, hc⟩ := all.cell ((off (away e)).trans e) hl
    refine ⟨t, s, ?_⟩
    rw [cell_fill] at hc; rw [← hc]; exact (unit _).symm

/-- Every record is of a cell whose whole claim is out, and says what the
    record holds. -/
theorem claimed {v : View V} {x : Stake V} (h : books v x) (all : Accounted v x) {l : Loc}
    {b : Block V} {r : Rec V} (hb : v l.addr.blk = some b) (hr : r ∈ b.recs)
    (key : r.key = (l.addr.off, l.cell)) : ∃ t u, x.cell l = .part t .one (some u) := by
  have u : used v x.cell l (V.size r.ty) := .inl ⟨b, r, hb, hr, key, rfl⟩
  obtain ⟨b', hb', lt⟩ := h.laid.inside u
  rw [hb] at hb'; cases hb'
  obtain ⟨⟨al, real, use⟩, e⟩ := all.byte hb lt
  have ok := h.laid.fits u (spans_start _ _)
  rw [e] at ok
  cases use with
  | raw => exact ok.elim
  | cells base size count =>
    obtain ⟨t, s, hc⟩ := all.cell e ok.2
    cases s with
    | some u => exact ⟨t, u, hc⟩
    | none =>
      obtain ⟨b'', hb'', _, vacant⟩ := h.cell l t _ _ hc
      rw [hb] at hb''; cases hb''
      have := List.find?_eq_none.mp vacant r hr
      simp only [Rec.key, Prod.mk.injEq] at key
      simp [Block.isAt, key.1, key.2] at this

/-- An exchange cannot let go of a value: if books that hold with the whole
    claim to it hold with `y` in its place, `y` wholly claims a value in the
    same cell. -/
theorem kept {v : View V} {x y rest : Stake V} (h : books v (join x rest)) {l : Loc} {t : V.Ty}
    {u : V.V} (e : x.cell l = .part t .one (some u))
    (k : books v (join y rest) ∧ Accounted v (join y rest)) :
    ∃ t' u', y.cell l = .part t' .one (some u') := by
  obtain ⟨ok, all⟩ := k
  obtain ⟨g, hg⟩ := cell_part (b := rest.cell l) (h.ok.2.2 l) e
  have free : rest.cell l = .none := cell_whole (by have := h.ok.2.2 l; rwa [show
    (join x rest).cell l = join (x.cell l) (rest.cell l) from rfl, e] at this)
  obtain ⟨b, hb, _, there⟩ := h.cell l t g _ hg
  have seen : b.observe t l = some u := there
  unfold Block.observe at seen
  have ⟨r, hr⟩ : ∃ r, b.recs.find? (Block.isAt l.addr.off l.cell) = some r := by
    cases k : b.find l.addr.off l.cell with
    | some r => exact ⟨r, k⟩
    | none => rw [k] at seen; split at seen <;> cases seen
  have at_l := List.find?_some hr
  simp only [Block.isAt, Bool.and_eq_true, beq_iff_eq] at at_l
  obtain ⟨t', u', hc⟩ := claimed ok all hb (List.mem_of_find?_eq_some hr) (Prod.ext at_l.1 at_l.2)
  rw [show (join y rest).cell l = join (y.cell l) (rest.cell l) from rfl, free] at hc
  exact ⟨t', u', by rw [← hc]; exact (unit _).symm⟩

/-- So the books do not hold with the claim to a value left out, and no
    exchange gives `empty` for it. -/
theorem never_lost {v : View V} {x rest : Stake V} (h : books v (join x rest)) {l : Loc} {t : V.Ty}
    {u : V.V} (e : x.cell l = .part t .one (some u)) : ¬ (books v rest ∧ Accounted v rest) := by
  intro k
  have same : join (empty : Stake V) rest = rest := by rw [comm]; exact unit rest
  obtain ⟨_, _, no⟩ := kept (y := empty) h e (by rw [same]; exact k)
  cases no

noncomputable def family (V : Values) (R : Nat → Type _) [∀ i, Charter (R i)] : Family where
  S := fun | 0 => Stake V | i+1 => R i
  ch := fun | 0 => inferInstanceAs (Charter (Stake V)) | i+1 => inferInstanceAs (Charter (R i))

theorem books_empty : books (fun _ => none) (empty : Stake V) := by
  refine ⟨valid_empty, fun _ _ _ e => ?_, fun _ _ e => ?_, fun _ _ _ _ e => ?_, ?_⟩
  · cases e
  · cases e
  · cases e
  · have no : ∀ l w, ¬ used (fun _ => none) (empty : Stake V).cell l w := by
      rintro l w (⟨_, _, hb, _⟩ | ⟨_, _, _, e, _⟩)
      · cases hb
      · cases e
    exact ⟨fun u => (no _ _ u).elim, fun u => (no _ _ u).elim, fun u => (no _ _ u).elim⟩

noncomputable def corp (V : Values) (R : Nat → Type _) [∀ i, Charter (R i)] :
    Corp V (family V R) 0 where
  books v x := books v x ∧ Accounted v x
  born := born
  books_empty := ⟨books_empty, .empty⟩
  books_valid _ _ h := h.1.ok
  born_ok _ _ _ _ _ h hi := ⟨born_ok 0 h.1 hi, h.2.born 0 h.1 hi⟩
  retire_ok _ _ _ _ _ h := ⟨retire_ok h.1, h.2.retire h.1⟩
  born_live _ _ _ _ _ h := by
    obtain ⟨_, _, _, b, hb, _⟩ := at_born h.1
    exact ⟨b, hb⟩

/-! ### Cutting a range into cells, and back -/

/-- `count` empty cells of `t` from `a`. -/
noncomputable def cells (t : V.Ty) (a : Loc) (count : Nat) : Stake V := by
  classical exact
  ⟨fun _ => .none, fun _ => .none,
    fun l => if InRun l a (V.size t) count then .part t PFrac.one none else .none⟩

/-- What the cells leave behind: the bytes, marked with the run on them. -/
def spent (t : V.Ty) (a : Loc) (al count : Nat) : Stake V :=
  fill a (count * V.size t) al (.cells a (V.size t) count)

section carve
variable {v : View V} {x : Stake V} {a : Loc} {al count : Nat} {t : V.Ty}

theorem run_block {l a : Loc} {size count : Nat} (h : InRun l a size count) :
    l.addr.blk = a.addr.blk := by obtain ⟨_, _, rfl⟩ := h; rfl

/-- A cell of the run lies on the run's bytes. -/
theorem run_within {l a : Loc} {size count : Nat} (h : InRun l a size count) :
    a.addr.off ≤ l.addr.off ∧ l.addr.off + span size ≤ a.addr.off + span (count * size) ∧
    l.addr.off + size ≤ a.addr.off + count * size := by
  obtain ⟨i, lt, rfl⟩ := h
  have le : (i + 1) * size ≤ count * size := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at le
  simp only [Loc.elem, span]
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · simp
  · omega

theorem run_spans {l a : Loc} {size count : Nat} (h : InRun l a size count) {b : Addr}
    (s : Spans l size b) : Spans a (count * size) b := by
  have := run_within h
  exact ⟨s.1.trans (run_block h), by have := s.2; omega, by have := s.2; omega⟩

/-- Two cells of one run never reach each other, even with no bytes. -/
theorem run_apart {l l' a : Loc} {size count : Nat} (h : InRun l a size count)
    (h' : InRun l' a size count) (ne : l ≠ l') : ¬ Hits l size l' size := by
  obtain ⟨i, _, rfl⟩ := h
  obtain ⟨j, _, rfl⟩ := h'
  have ij : i ≠ j := fun e => ne (by rw [e])
  rintro (e | ⟨_, pos, lo, hi⟩)
  · exact ne e
  · simp only [Loc.elem, span] at lo hi
    rcases Nat.lt_or_gt_of_ne ij with lt | lt <;>
    · have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega

theorem cells_in {l : Loc} (h : InRun l a (V.size t) count) :
    (cells t a count).cell l = .part t PFrac.one none := ite_eq_left h

theorem cells_out {l : Loc} (h : ¬ InRun l a (V.size t) count) :
    (cells t a count).cell l = .none := ite_eq_right h

theorem carve (fit : V.align t ∣ al) (start : V.align t ∣ a.addr.off)
    (h : books v (join x (fill a (count * V.size t) al .raw))) :
    books v (join (join x (spent t a al count)) (cells t a count)) := by
  have old := drop h
  have clean : ∀ l w b, used v x.cell l w → Spans l w b → ¬ Spans a (count * V.size t) b :=
    fun l w b u => raw_clean h (by rw [cell_fill]; exact u)
  have empty : ∀ l, InRun l a (V.size t) count → ∀ w, ¬ used v x.cell l w := fun l hl w u =>
    clean l w _ u (spans_start _ _) (run_spans hl (spans_start _ _))
  have room : ∀ l, InRun l a (V.size t) count → x.cell l = .none := by
    intro l hl
    cases e : x.cell l with
    | none => rfl
    | bad => exact absurd (old.ok.2.2 l) (by rw [e]; simp [valid, CellPart.valid])
    | part t' f s => exact (empty l hl _ (.inr ⟨t', f, s, e, rfl⟩)).elim
  obtain ⟨blk, hblk, lies, size, align⟩ := fill_block h
  have cellIn : ∀ l, InRun l a (V.size t) count →
      (join (join x (spent t a al count)) (cells t a count)).cell l = .part t PFrac.one none := by
    intro l hl
    change join (join (x.cell l) CellPart.none) _ = _
    rw [cells_in hl, room l hl]; rfl
  have cellOut : ∀ l, ¬ InRun l a (V.size t) count →
      (join (join x (spent t a al count)) (cells t a count)).cell l = x.cell l := by
    intro l hl
    change join (join (x.cell l) CellPart.none) _ = _
    rw [cells_out hl]; exact (unit _).trans (unit _)
  have bytes : ∀ b, (join (join x (spent t a al count)) (cells t a count)).byte b =
      if Spans a (count * V.size t) b then
        .held ⟨al, min (count * V.size t) 1, .cells a (V.size t) count⟩ else x.byte b := by
    intro b
    change join (join (x.byte b) (if _ then _ else _)) Own.none = _
    refine (unit _).trans ?_
    split
    · rw [fill_alone h.ok (by assumption)]; rfl
    · exact unit _
  have blks : (join (join x (spent t a al count)) (cells t a count)).blk = x.blk :=
    funext fun _ => (unit _).trans (unit _)
  -- A place in use is an old one, off the range, or a new cell.
  have cases : ∀ l w, used v (join (join x (spent t a al count)) (cells t a count)).cell l w →
      (used v x.cell l w ∧ ¬ InRun l a (V.size t) count) ∨
      (InRun l a (V.size t) count ∧ w = V.size t) := by
    rintro l w (u | ⟨t', f, s, e, hw⟩)
    · exact .inl ⟨.inl u, fun hl => empty l hl w (.inl u)⟩
    · by_cases hl : InRun l a (V.size t) count
      · rw [cellIn l hl] at e; cases e; exact .inr ⟨hl, hw.symm⟩
      · rw [cellOut l hl] at e; exact .inl ⟨.inr ⟨t', f, s, e, hw⟩, hl⟩
  refine ⟨⟨by rw [blks]; exact old.ok.1, fun b => ?_, fun l => ?_⟩, by rw [blks]; exact old.blk,
    fun b p e => ?_, fun l t' f s e => ?_, fun {l w} u => ?_, fun {l w b} u s => ?_,
    fun {l w l' w'} u u' ne hit => ?_⟩
  · rw [bytes]; split
    · simp [valid]
    · exact old.ok.2.1 b
  · by_cases hl : InRun l a (V.size t) count
    · rw [cellIn l hl]; change (1 : Rat) ≤ 1; grind
    · rw [cellOut l hl]; exact old.ok.2.2 l
  · rw [bytes] at e; split at e
    · rename_i s; cases e
      exact ⟨blk, by rw [s.1]; exact hblk, by have := s.2.2; omega,
        by have := s.2.2; simp only [span] at this ⊢; omega, align⟩
    · exact old.byte b p e
  · by_cases hl : InRun l a (V.size t) count
    · rw [cellIn l hl] at e; cases e
      have := run_within hl
      refine ⟨blk, by rw [run_block hl]; exact hblk, ⟨?_, ?_, align ▸ fit⟩, ?_⟩
      · omega
      · obtain ⟨i, _, rfl⟩ := hl
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add start
          (Nat.dvd_trans (V.align_dvd_size t) (Nat.dvd_mul_left _ _)))
      · refine List.find?_eq_none.mpr fun r hr key => ?_
        simp only [Block.isAt, Bool.and_eq_true, beq_iff_eq] at key
        refine empty l hl _ (.inl ⟨blk, r, by rw [run_block hl]; exact hblk, hr, ?_, rfl⟩)
        exact Prod.ext key.1 key.2
    · rw [cellOut l hl] at e; exact old.cell l t' f s e
  · rcases cases l w u with ⟨u, _⟩ | ⟨hl, _⟩
    · exact old.laid.inside u
    · have := run_within hl
      exact ⟨blk, by rw [run_block hl]; exact hblk, by simp only [span] at *; omega⟩
  · rw [bytes]
    rcases cases l w u with ⟨u, _⟩ | ⟨hl, rfl⟩
    · rw [ite_eq_right (clean l w b u s)]; exact old.laid.fits u s
    · rw [ite_eq_left (run_spans hl s)]; exact ⟨rfl, hl⟩
  · obtain ⟨b, s, s'⟩ := hit.shared
    rcases cases l w u with ⟨u, _⟩ | ⟨hl, rfl⟩ <;> rcases cases l' w' u' with ⟨u', _⟩ | ⟨hl', rfl⟩
    · exact old.laid.apart u u' ne hit
    · exact clean l w b u s (run_spans hl' s')
    · exact clean l' w' b u' s' (run_spans hl s)
    · exact run_apart hl hl' ne hit

theorem uncarve (h : books v (join (join x (spent t a al count)) (cells t a count))) :
    books v (join x (fill a (count * V.size t) al .raw)) := by
  have mid := drop h
  have old := drop mid
  have cellOf : ∀ l, (join (join x (spent t a al count)) (cells t a count)).cell l =
      join (x.cell l) ((cells t a count).cell l) := fun l => by
    change join (join (x.cell l) CellPart.none) _ = _
    rw [show join (x.cell l) CellPart.none = x.cell l from unit _]
  -- Nothing in use is on the range: it would be one of the run's cells,
  -- and those are all here and all empty.
  have clean : ∀ l w b, used v x.cell l w → Spans l w b → ¬ Spans a (count * V.size t) b := by
    intro l w b u s inside
    have u' : used v (join x (spent t a al count)).cell l w :=
      used_join mid.ok.2.2 u
    have := h.laid.fits (used_join h.ok.2.2 u') s
    rw [show (join (join x (spent t a al count)) (cells t a count)).byte b = _ from unit _,
      show (join x (spent t a al count)).byte b = _ from fill_in mid.ok inside] at this
    obtain ⟨_, hl⟩ := this
    have ok := h.ok.2.2 l
    rw [cellOf, cells_in hl] at ok
    have none : x.cell l = .none := cell_whole (by rw [comm] at ok; exact ok)
    obtain ⟨b', hb', _, vacant⟩ := h.cell l t PFrac.one Option.none (by
      rw [cellOf, cells_in hl, none]; rfl)
    rcases u with ⟨b'', r, hb, hr, key, _⟩ | ⟨_, _, _, e, _⟩
    · rw [hb'] at hb; cases hb
      have := List.find?_eq_none.mp vacant r hr
      simp only [Rec.key, Prod.mk.injEq] at key
      simp [Block.isAt, key.1, key.2] at this
    · rw [none] at e; cases e
  have alone : ∀ b, Spans a (count * V.size t) b → x.byte b = .none := fun b => fill_alone mid.ok
  obtain ⟨blk, hblk, lies, size, align⟩ := fill_block mid
  have bytes : ∀ b, (join x (fill a (count * V.size t) al .raw)).byte b =
      if Spans a (count * V.size t) b then
        .held ⟨al, min (count * V.size t) 1, .raw⟩ else x.byte b := by
    intro b
    change join (x.byte b) (if _ then _ else _) = _
    split
    · rw [alone b (by assumption)]; rfl
    · exact unit _
  refine ⟨⟨by rw [blk_fill]; exact old.ok.1, fun b => ?_, by rw [cell_fill]; exact old.ok.2.2⟩,
    by rw [blk_fill]; exact old.blk, fun b p e => ?_, by rw [cell_fill]; exact old.cell, ?_⟩
  · rw [bytes]; split
    · simp [valid]
    · exact old.ok.2.1 b
  · rw [bytes] at e; split at e
    · rename_i s; cases e
      exact ⟨blk, by rw [s.1]; exact hblk, by have := s.2.2; omega,
        by have := s.2.2; simp only [span] at this ⊢; omega, align⟩
    · exact old.byte b p e
  · rw [cell_fill]
    refine ⟨old.laid.inside, fun {l w b} u s => ?_, old.laid.apart⟩
    rw [bytes, ite_eq_right (clean l w b u s)]; exact old.laid.fits u s

section accounted

theorem over_cells (h : books v (join (join x (spent t a al count)) (cells t a count))) {l : Loc}
    (hl : InRun l a (V.size t) count) :
    x.cell l = .none ∧
      (join (join x (spent t a al count)) (cells t a count)).cell l = .part t .one none := by
  have e : (join (join x (spent t a al count)) (cells t a count)).cell l =
      join (x.cell l) (.part t .one none) := by
    change join (join (x.cell l) CellPart.none) ((cells t a count).cell l) = _
    rw [cells_in hl, show join (x.cell l) CellPart.none = x.cell l from unit _]
  have free : x.cell l = .none := cell_whole (by
    have := h.ok.2.2 l
    rw [e, comm] at this; exact this)
  exact ⟨free, by rw [e, free]; rfl⟩

theorem off_cells {l : Loc} (hl : ¬ InRun l a (V.size t) count) :
    (join (join x (spent t a al count)) (cells t a count)).cell l = x.cell l := by
  change join (join (x.cell l) CellPart.none) ((cells t a count).cell l) = _
  rw [cells_out hl]; exact (unit _).trans (unit _)

theorem byte_cells (b : Addr) : (join (join x (spent t a al count)) (cells t a count)).byte b =
    (join x (spent t a al count)).byte b := unit _

theorem Accounted.carve (fit : V.align t ∣ al) (start : V.align t ∣ a.addr.off)
    (h : books v (join x (fill a (count * V.size t) al .raw)))
    (all : Accounted v (join x (fill a (count * V.size t) al .raw))) :
    Accounted v (join (join x (spent t a al count)) (cells t a count)) := by
  have new := ByteHeap.carve fit start h
  have mid := drop new
  -- A byte cut before is off the range, and so is all of its run.
  have was : ∀ {b p}, x.byte b = .held p → ¬ Spans a (count * V.size t) b := by
    intro b p e s
    rw [fill_alone h.ok s] at e; cases e
  refine ⟨fun hb => ?_, fun {b _} hb lt => ?_, fun {b _ _ base size n} e => ?_,
    fun {b _ _ base size n l} e hl => ?_⟩
  · obtain ⟨p, e⟩ := all.blk hb
    exact ⟨p, by rw [← e, blk_fill]; exact (unit _).trans (unit _)⟩
  · rw [byte_cells]
    by_cases s : Spans a (count * V.size t) b
    · exact ⟨_, fill_in mid.ok s⟩
    · rw [spent, fill_out s, ← fill_out s]; exact all.byte hb lt
  · rw [byte_cells] at e
    by_cases s : Spans a (count * V.size t) b
    · rw [spent, fill_in mid.ok s] at e
      cases e
      refine ⟨s, fun c sc => ?_⟩
      rw [byte_cells, byte_cells, spent, fill_in mid.ok s, fill_in mid.ok sc]
    · rw [spent, fill_out s] at e
      obtain ⟨here, same⟩ := all.run ((fill_out s).trans e)
      refine ⟨here, fun c sc => ?_⟩
      have k := same c sc
      rw [fill_out s] at k
      by_cases s' : Spans a (count * V.size t) c
      · rw [fill_in h.ok s', e] at k; cases k
      · rw [byte_cells, byte_cells, spent, fill_out s, fill_out s']
        rwa [fill_out s'] at k
  · rw [byte_cells] at e
    by_cases s : Spans a (count * V.size t) b
    · rw [spent, fill_in mid.ok s] at e
      cases e
      exact ⟨t, _, (over_cells new hl).2⟩
    · rw [spent, fill_out s] at e
      obtain ⟨t', c, hc⟩ := all.cell ((fill_out s).trans e) hl
      rw [cell_fill] at hc
      have out : ¬ InRun l a (V.size t) count := fun k => by
        rw [(over_cells new k).1] at hc; cases hc
      exact ⟨t', c, (off_cells out).trans hc⟩

theorem Accounted.uncarve (h : books v (join (join x (spent t a al count)) (cells t a count)))
    (all : Accounted v (join (join x (spent t a al count)) (cells t a count))) :
    Accounted v (join x (fill a (count * V.size t) al .raw)) := by
  have new := ByteHeap.uncarve h
  have mid := drop h
  have before : ∀ {b}, ¬ Spans a (count * V.size t) b →
      (join (join x (spent t a al count)) (cells t a count)).byte b = x.byte b :=
    fun s => (byte_cells _).trans (fill_out s)
  refine ⟨fun hb => ?_, fun {b _} hb lt => ?_, fun {b _ _ base size n} e => ?_,
    fun {b _ _ base size n l} e hl => ?_⟩
  · obtain ⟨p, e⟩ := all.blk hb
    exact ⟨p, by rw [← e, blk_fill]; exact ((unit _).trans (unit _)).symm⟩
  · by_cases s : Spans a (count * V.size t) b
    · exact ⟨_, fill_in new.ok s⟩
    · rw [fill_out s, ← before s]; exact all.byte hb lt
  all_goals
    have s : ¬ Spans a (count * V.size t) b := fun s => by
      rw [fill_in new.ok s] at e; cases e
    rw [fill_out s] at e
    have here := all.run ((before s).trans e)
    -- the byte's run is not the one that goes, so no byte is of both
    have off : ∀ c, Spans base (n * size) c → ¬ Spans a (count * V.size t) c := by
      intro c sc s'
      have k := here.2 c sc
      rw [before s, e, byte_cells, spent, fill_in mid.ok s'] at k
      cases k
      exact s here.1
  · refine ⟨here.1, fun c sc => ?_⟩
    have k := here.2 c sc
    rw [before s, before (off c sc)] at k
    rw [fill_out s, fill_out (off c sc)]; exact k
  · obtain ⟨t', c, hc⟩ := all.cell ((before s).trans e) hl
    have out : ¬ InRun l a (V.size t) count := fun k =>
      off _ (run_spans hl (spans_start _ _)) (run_spans k (spans_start _ _))
    rw [off_cells out] at hc
    exact ⟨t', c, by rw [cell_fill]; exact hc⟩

/-- What a cell holds may change under the same claims: a store or a take
    leaves all accounted for. -/
theorem Accounted.set {w : View V} {y : Stake V} (all : Accounted v x)
    (there : ∀ i b, w i = some b → ∃ b', v i = some b' ∧ b'.size = b.size)
    (blk : y.blk = x.blk) (byte : y.byte = x.byte)
    (cell : ∀ l t s, x.cell l = .part t .one s → ∃ s', y.cell l = .part t .one s') :
    Accounted w y where
  blk hb := by
    obtain ⟨_, hv, _⟩ := there _ _ hb
    rw [blk]; exact all.blk hv
  byte hb lt := by
    obtain ⟨_, hv, size⟩ := there _ _ hb
    rw [byte]; exact all.byte hv (by rwa [size])
  run e := by
    rw [byte] at e ⊢; exact all.run e
  cell e hl := by
    rw [byte] at e
    obtain ⟨t, s, hc⟩ := all.cell e hl
    obtain ⟨s', hc'⟩ := cell _ _ _ hc
    exact ⟨t, s', hc'⟩

end accounted

/-- One range, cut into cells of two types side by side. -/
theorem side_by_side {u : V.Ty} {k m n : Nat} (left : k * V.size t = m) (more : count * V.size u = n)
    (pos : 0 < m) (pos' : 0 < n) (ft : V.align t ∣ al) (st : V.align t ∣ a.addr.off)
    (fu : V.align u ∣ al) (su : V.align u ∣ (a.byte m).addr.off)
    (h : books v (join x (fill a (m + n) al .raw))) :
    ∃ y, books v (join (join y (join (spent t a al k) (cells t a k)))
      (join (spent u (a.byte m) al count) (cells u (a.byte m) count))) := by
  subst left more
  rw [← split_at a _ al _ .raw pos (Nat.lt_add_of_pos_right pos'), ← assoc,
    Nat.add_sub_cancel_left] at h
  have h := carve fu su h
  rw [assoc, assoc, comm (fill a _ al .raw), ← assoc] at h
  have h := carve ft st h
  exact ⟨x, by simpa only [assoc, comm, left_comm] using h⟩

/-- A write to a cell reaches no other record in the block, whoever holds
    the cells and bytes around it. -/
theorem untouched {l : Loc} {f : PFrac} {s : Option V.V} (h : books v x)
    (e : x.cell l = .part t f s) {b : Block V} (hb : v l.addr.blk = some b) {r : Rec V}
    (hr : r ∈ b.recs) (other : r.key ≠ (l.addr.off, l.cell)) : ¬ storeHits l (V.size t) r := by
  intro hit
  let l' : Loc := ⟨⟨l.addr.blk, r.off⟩, r.cell⟩
  have ne : l ≠ l' := fun k => other (by rw [k]; rfl)
  refine h.laid.apart (.inr ⟨t, f, s, e, rfl⟩) (.inl ⟨b, r, hb, hr, rfl, rfl⟩) (l' := l') ne ?_
  rcases hit with ⟨off, cell⟩ | hit
  · exact (other (Prod.ext off cell)).elim
  · exact .inr ⟨rfl, hit⟩

end carve

end Proverb.Machine.ByteHeap

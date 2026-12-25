/-
The Heap (RFC 0082 `heap.grant`) as a Corp of this model: its stake, its
books and their laws, `Grant` as a `Place`/`PlaceMut`, and Heap's
operations (`init`, `take`, `halves`/`whole`, carving a fresh block into a
cell and back) as triples and exchanges.

This model keeps one cell per Heap block, at offset 0 and cell 0, which is
what `try_alloc` makes. Several cells per block come with the range
permission (step 1h). The Heap is tag 0.
-/
import Proverb.Machine.Place

namespace Proverb.Machine
open Charter Classical

/-- A positive fraction. -/
structure PFrac where
  q : Rat
  pos : 0 < q

theorem PFrac.ext' {a b : PFrac} (h : a.q = b.q) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

instance : Add PFrac := ⟨fun a b => ⟨a.q + b.q, by have := a.pos; have := b.pos; grind⟩⟩

theorem PFrac.add_q (a b : PFrac) : (a + b).q = a.q + b.q := rfl

theorem PFrac.add_assoc (a b c : PFrac) : a + b + c = a + (b + c) :=
  PFrac.ext' (by simp only [PFrac.add_q]; grind)

theorem PFrac.add_comm (a b : PFrac) : a + b = b + a :=
  PFrac.ext' (by simp only [PFrac.add_q]; grind)

def PFrac.one : PFrac := ⟨1, by grind⟩
def PFrac.half : PFrac := ⟨1 / 2, by grind⟩

theorem PFrac.halves : PFrac.half + PFrac.half = PFrac.one := PFrac.ext' (by
  show (1 / 2 : Rat) + 1 / 2 = 1; grind)

/-! ### The Heap's stake -/

/-- What a stake says about one block: nothing, the block's token (`tok n
    al raw`: its size and alignment, and whether its bytes are still
    uncarved), or a conflict. -/
inductive BlkPart where
  | none
  | tok (n al : Nat) (raw : Bool)
  | bad
  deriving DecidableEq

def BlkPart.join : BlkPart → BlkPart → BlkPart
  | .none, x => x
  | x, .none => x
  | _, _ => .bad

instance : Charter BlkPart where
  join := BlkPart.join
  valid x := x ≠ .bad
  empty := .none
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b h := by cases a <;> cases b <;> simp_all [BlkPart.join]
  valid_empty := by simp

variable {Vs : Values}

/-- What a stake says about one cell: nothing, a fraction `f` of the cell
    of type `t` with slot `s` (`none` is `Uninit`), or a conflict. -/
inductive CellPart (Vs : Values) where
  | none
  | part (t : Vs.Ty) (f : PFrac) (s : Option Vs.V)
  | bad

noncomputable def CellPart.join : CellPart Vs → CellPart Vs → CellPart Vs
  | .none, x => x
  | x, .none => x
  | .part t f s, .part t' f' s' => if t = t' ∧ s = s' then .part t (f + f') s else .bad
  | _, _ => .bad

def CellPart.valid : CellPart Vs → Prop
  | .none => True
  | .part _ f _ => f.q ≤ 1
  | .bad => False

theorem CellPart.join_comm (a b : CellPart Vs) : a.join b = b.join a := by
  cases a <;> cases b <;> simp only [CellPart.join]
  rename_i t f s t' f' s'
  by_cases h : t = t' ∧ s = s'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, PFrac.add_comm]
  · have h' : ¬ (t' = t ∧ s' = s) := fun e => h ⟨e.1.symm, e.2.symm⟩
    simp [h, h']

@[simp] theorem CellPart.join_none_l (x : CellPart Vs) : CellPart.none.join x = x := by
  cases x <;> rfl
@[simp] theorem CellPart.join_none_r (x : CellPart Vs) : x.join .none = x := by
  cases x <;> rfl
@[simp] theorem CellPart.join_bad_l (x : CellPart Vs) : CellPart.bad.join x = .bad := by
  cases x <;> rfl
@[simp] theorem CellPart.join_bad_r (x : CellPart Vs) : x.join .bad = .bad := by
  cases x <;> rfl
theorem CellPart.join_pp (t t' : Vs.Ty) (f f' : PFrac) (s s' : Option Vs.V) :
    (CellPart.part t f s).join (.part t' f' s') =
      if t = t' ∧ s = s' then .part t (f + f') s else .bad := rfl

theorem CellPart.join_assoc (a b c : CellPart Vs) :
    (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;>
    (try simp only [CellPart.join_none_l, CellPart.join_none_r, CellPart.join_bad_l,
      CellPart.join_bad_r])
  rename_i t1 f1 s1 t2 f2 s2 t3 f3 s3
  by_cases h12 : t1 = t2 ∧ s1 = s2 <;> by_cases h23 : t2 = t3 ∧ s2 = s3
  · obtain ⟨rfl, rfl⟩ := h12; obtain ⟨rfl, rfl⟩ := h23
    simp [CellPart.join_pp, PFrac.add_assoc]
  · obtain ⟨rfl, rfl⟩ := h12
    simp [CellPart.join_pp, h23]
  · obtain ⟨rfl, rfl⟩ := h23
    simp [CellPart.join_pp, h12]
  · simp only [CellPart.join_pp, h12, h23, ite_false, CellPart.join_bad_l, CellPart.join_bad_r]

theorem CellPart.valid_part (a b : CellPart Vs) (h : (a.join b).valid) : a.valid := by
  cases a <;> cases b <;> simp_all [CellPart.join, CellPart.valid]
  rename_i t f s t' f' s'
  by_cases e : t = t' ∧ s = s'
  · simp [e, CellPart.valid, PFrac.add_q] at h
    have := f'.pos; grind
  · simp [e, CellPart.valid] at h

noncomputable instance : Charter (CellPart Vs) where
  join := CellPart.join
  valid := CellPart.valid
  empty := .none
  comm := CellPart.join_comm
  assoc := CellPart.join_assoc
  unit a := by cases a <;> rfl
  valid_part := CellPart.valid_part
  valid_empty := trivial

/-- The Heap's stake: a part for every block and for every cell. -/
structure HStake (Vs : Values) where
  blk : Nat → BlkPart
  cell : Loc → CellPart Vs

noncomputable instance : Charter (HStake Vs) where
  join x y := ⟨fun i => join (x.blk i) (y.blk i), fun l => join (x.cell l) (y.cell l)⟩
  valid x := (∀ i, valid (x.blk i)) ∧ ∀ l, valid (x.cell l)
  empty := ⟨fun _ => empty, fun _ => empty⟩
  comm x y := by simp only [comm (x.blk _), comm (x.cell _)]
  assoc x y z := by simp only [assoc]
  unit x := by simp only [unit]
  valid_part x y h := ⟨fun i => valid_part _ _ (h.1 i), fun l => valid_part _ _ (h.2 l)⟩
  valid_empty := ⟨fun _ => valid_empty, fun _ => valid_empty⟩

@[simp] theorem HStake.join_blk (x y : HStake Vs) (i : Nat) :
    (join x y).blk i = join (x.blk i) (y.blk i) := rfl
@[simp] theorem HStake.join_cell (x y : HStake Vs) (l : Loc) :
    (join x y).cell l = join (x.cell l) (y.cell l) := rfl
@[simp] theorem HStake.empty_blk (i : Nat) : (empty : HStake Vs).blk i = empty := rfl
@[simp] theorem HStake.empty_cell (l : Loc) : (empty : HStake Vs).cell l = empty := rfl


/-! ### Facts about joins -/

theorem blk_tok {a b : BlkPart} {n al : Nat} {r : Bool} (h : join a b ≠ BlkPart.bad)
    (ha : a = .tok n al r) : join a b = .tok n al r := by
  subst ha; cases b <;> simp_all [Charter.join, BlkPart.join]

theorem blk_none_of_tok {a : BlkPart} {n al : Nat} {r : Bool}
    (h : join a (BlkPart.tok n al r) ≠ BlkPart.bad) : a = .none := by
  cases a <;> simp_all [Charter.join, BlkPart.join]

theorem cell_part {a b : CellPart Vs} {t : Vs.Ty} {f : PFrac} {s : Option Vs.V}
    (h : (join a b).valid) (ha : a = .part t f s) : ∃ f', join a b = .part t f' s := by
  subst ha
  cases b with
  | none => exact ⟨f, rfl⟩
  | part t' f' s' =>
    show ∃ g, CellPart.join _ _ = _
    by_cases e : t = t' ∧ s = s'
    · exact ⟨f + f', by simp [CellPart.join_pp, e]⟩
    · exfalso; have : (join (CellPart.part t f s) (.part t' f' s')).valid := h
      simp [Charter.join, CellPart.join_pp, e, CellPart.valid] at this
  | bad => exfalso; exact h

theorem cell_none {a b : CellPart Vs} (h : join a b = .none) : a = .none := by
  cases a <;> cases b <;> simp_all [Charter.join, CellPart.join]
  rename_i t f s t' f' s'
  by_cases e : t = t' ∧ s = s' <;> simp [e] at h

/-- A whole cell leaves no room for another part of it. -/
theorem cell_whole {a : CellPart Vs} {t : Vs.Ty} {s : Option Vs.V}
    (h : (join (CellPart.part t PFrac.one s) a).valid) : a = .none := by
  cases a with
  | none => rfl
  | part t' f' s' =>
    exfalso
    have h' : (CellPart.join (.part t PFrac.one s) (.part t' f' s')).valid := h
    rw [CellPart.join_pp] at h'
    by_cases e : t = t' ∧ s = s'
    · simp only [e, and_self, ite_true, CellPart.valid, PFrac.add_q, PFrac.one] at h'
      have := f'.pos; grind
    · simp [e, CellPart.valid] at h'
  | bad => exact absurd h (by simp [Charter.join, CellPart.valid])

/-! ### The Heap's books -/

/-- What a cell's slot says about memory: `Uninit` is no record; `Init x`
    is `x`, read through the record. -/
def cellOk (b : Block Vs) (t : Vs.Ty) (l : Loc) : Option Vs.V → Prop
  | none => b.find l.addr.off l.cell = none
  | some x => b.observe t l = some x

/-- The Heap's books. Every record in a Heap block is at offset 0, cell 0;
    a block token is of a live block of that size and alignment, and an
    uncarved one has no records and no cells; a cell is at offset 0,
    cell 0, of a block where its type fits, and memory agrees with its
    slot. -/
def hbooks (v : View Vs) (X : HStake Vs) : Prop :=
  valid X ∧
  (∀ i b, v i = some b → ∀ r ∈ b.recs, r.off = 0 ∧ r.cell = 0) ∧
  (∀ i n al raw, X.blk i = .tok n al raw → ∃ b, v i = some b ∧ b.size = n ∧ b.align = al ∧
      (raw = true → b.recs = [] ∧ ∀ l : Loc, l.addr.blk = i → X.cell l = .none)) ∧
  (∀ l t f s, X.cell l = .part t f s → l.addr.off = 0 ∧ l.cell = 0 ∧
      ∃ b, v l.addr.blk = some b ∧ fits b t 0 ∧ cellOk b t l s)

/-- A fresh block, uncarved. -/
def hborn (a : Addr) (n al : Nat) : HStake Vs :=
  ⟨fun j => if j = a.blk then .tok n al true else .none, fun _ => .none⟩

theorem hbooks_drop (v : View Vs) (x y : HStake Vs) (h : hbooks v (join x y)) : hbooks v x := by
  obtain ⟨hv, hr, hk, hc⟩ := h
  refine ⟨valid_part _ _ hv, hr, fun i n al raw hx => ?_, fun l t f s hx => ?_⟩
  · have e := blk_tok (hv.1 i) hx
    obtain ⟨b, hb, h1, h2, h3⟩ := hk i n al raw e
    exact ⟨b, hb, h1, h2, fun r => ⟨(h3 r).1, fun l hl => cell_none ((h3 r).2 l hl)⟩⟩
  · obtain ⟨f', e⟩ := cell_part (hv.2 l) hx
    exact hc l t f' s e

theorem hborn_ok (tg : Nat) (v : View Vs) (x : HStake Vs) (i n al : Nat) (h : hbooks v x)
    (hi : v i = none) :
    hbooks (v.put i (Block.fresh tg n al)) (join x (hborn ⟨i, 0⟩ n al)) := by
  obtain ⟨hv, hr, hk, hc⟩ := h
  have xi : x.blk i = .none := by
    cases e : x.blk i with
    | none => rfl
    | tok n' al' raw => obtain ⟨b, hb, _⟩ := hk i n' al' raw e; rw [hi] at hb; cases hb
    | bad => exact absurd e (hv.1 i)
  have xc : ∀ l : Loc, l.addr.blk = i → x.cell l = .none := by
    intro l hl
    cases e : x.cell l with
    | none => rfl
    | part t f s =>
      obtain ⟨_, _, b, hb, _⟩ := hc l t f s e; rw [hl, hi] at hb; cases hb
    | bad => exact absurd (hv.2 l) (by rw [e]; simp [Charter.valid, CellPart.valid])
  have jb : ∀ j, (join x (hborn ⟨i, 0⟩ n al : HStake Vs)).blk j =
      if j = i then .tok n al true else x.blk j := by
    intro j
    by_cases e : j = i
    · subst e; simp [hborn, xi, Charter.join, BlkPart.join]
    · simp [hborn, e, Charter.join]; cases x.blk j <;> rfl
  have jc : ∀ l, (join x (hborn ⟨i, 0⟩ n al : HStake Vs)).cell l = x.cell l := by
    intro l; simp [hborn]; exact unit _
  refine ⟨⟨fun j => ?_, fun l => ?_⟩, fun j b hb => ?_, fun j n' al' raw hj => ?_,
    fun l t f s hl => ?_⟩
  · rw [jb]; split
    · simp [Charter.valid]
    · exact hv.1 j
  · rw [jc]; exact hv.2 l
  · by_cases e : j = i
    · simp [View.put, e] at hb; subst hb; simp [Block.fresh]
    · simp [View.put, e] at hb; exact hr j b hb
  · rw [jb] at hj
    by_cases e : j = i
    · simp [e] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      refine ⟨Block.fresh tg n al, by simp [View.put, e], rfl, rfl, fun _ => ⟨rfl, ?_⟩⟩
      intro l hl; rw [jc]; exact xc l (hl.trans e)
    · simp [e] at hj
      obtain ⟨b, hb, h1, h2, h3⟩ := hk j n' al' raw hj
      exact ⟨b, by simp [View.put, e, hb], h1, h2,
        fun r => ⟨(h3 r).1, fun l hl => by rw [jc]; exact (h3 r).2 l hl⟩⟩
  · rw [jc] at hl
    obtain ⟨h0, h1, b, hb, hf, hok⟩ := hc l t f s hl
    have : l.addr.blk ≠ i := by intro e; rw [e, hi] at hb; cases hb
    exact ⟨h0, h1, b, by simp [View.put, this, hb], hf, hok⟩

theorem hborn_parts {v : View Vs} {x : HStake Vs} {i n al : Nat}
    (h : hbooks v (join x (hborn ⟨i, 0⟩ n al))) :
    x.blk i = .none ∧ (∀ l : Loc, l.addr.blk = i → x.cell l = .none) ∧
    ∃ b, v i = some b ∧ b.size = n ∧ b.align = al ∧ b.recs = [] := by
  obtain ⟨hv, _, hk, _⟩ := h
  have v1 := hv.1 i
  simp only [HStake.join_blk, hborn, ite_true] at v1
  have xi := blk_none_of_tok v1
  have e : (join x (hborn ⟨i, 0⟩ n al : HStake Vs)).blk i = .tok n al true := by
    simp [hborn, xi, Charter.join, BlkPart.join]
  obtain ⟨b, hb, h1, h2, h3⟩ := hk i n al true e
  refine ⟨xi, fun l hl => ?_, b, hb, h1, h2, (h3 rfl).1⟩
  have := (h3 rfl).2 l hl
  simp only [HStake.join_cell, hborn] at this
  exact cell_none this

theorem hretire_ok (v : View Vs) (x : HStake Vs) (i n al : Nat)
    (h : hbooks v (join x (hborn ⟨i, 0⟩ n al))) : hbooks (v.drop i) x := by
  obtain ⟨xi, xc, _⟩ := hborn_parts h
  obtain ⟨hv, hr, hk, hc⟩ := hbooks_drop _ _ _ h
  refine ⟨hv, fun j b hb => ?_, fun j n' al' raw hj => ?_, fun l t f s hl => ?_⟩
  · by_cases e : j = i
    · simp [View.drop, e] at hb
    · simp [View.drop, e] at hb; exact hr j b hb
  · have e : j ≠ i := by intro e; subst e; rw [xi] at hj; cases hj
    obtain ⟨b, hb, rest⟩ := hk j n' al' raw hj
    exact ⟨b, by simp [View.drop, e, hb], rest⟩
  · obtain ⟨h0, h1, b, hb, rest⟩ := hc l t f s hl
    have e : l.addr.blk ≠ i := by intro e; rw [xc l e] at hl; cases hl
    exact ⟨h0, h1, b, by simp [View.drop, e, hb], rest⟩

/-- The stake family when the Heap is tag 0 and `R` gives every other
    tag's stake type. -/
noncomputable def heapFamily (Vs : Values) (R : Nat → Type 1) [∀ n, Charter (R n)] : Family where
  S := fun | 0 => HStake Vs | n + 1 => R n
  ch := fun | 0 => inferInstanceAs (Charter (HStake Vs)) | n + 1 => inferInstanceAs (Charter (R n))

variable (R : Nat → Type 1) [∀ n, Charter (R n)]

/-- The Heap as a Corp. -/
noncomputable def heapCorp : Corp Vs (heapFamily Vs R) 0 where
  books := hbooks
  born := hborn
  books_empty := by
    refine ⟨⟨fun _ => ?_, fun _ => trivial⟩, fun _ _ h => ?_, fun _ _ _ _ h => ?_,
      fun _ _ _ _ h => ?_⟩
    · show BlkPart.none ≠ BlkPart.bad; simp
    · cases h
    · cases h
    · cases h
  books_valid _ _ h := h.1
  books_drop := hbooks_drop
  born_ok v x i n al h hi := hborn_ok 0 v x i n al h hi
  retire_ok := hretire_ok
  born_live v x i n al h := by
    obtain ⟨_, _, b, hb, _⟩ := hborn_parts h
    exact ⟨b, hb⟩

/-- Another Corp with the Heap's books, at tag `n + 1`, for settings in
    which every Corp keeps cells. -/
noncomputable def heapCorpSucc (n : Nat) : Corp Vs (heapFamily Vs (fun _ => HStake Vs)) (n + 1) where
  books := hbooks
  born := hborn
  books_empty := by
    refine ⟨⟨fun _ => ?_, fun _ => trivial⟩, fun _ _ h => ?_, fun _ _ _ _ h => ?_,
      fun _ _ _ _ h => ?_⟩
    · show BlkPart.none ≠ BlkPart.bad; simp
    · cases h
    · cases h
    · cases h
  books_valid _ _ h := h.1
  books_drop := hbooks_drop
  born_ok v x i n al h hi := hborn_ok _ v x i n al h hi
  retire_ok := hretire_ok
  born_live v x i n al h := by
    obtain ⟨_, _, b, hb, _⟩ := hborn_parts h
    exact ⟨b, hb⟩

end Proverb.Machine

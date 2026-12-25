/-
The Heap's operations, proved against its books: `Grant` as a `Place`
(any fraction) and a `PlaceMut` (the whole cell), `init` and `take` as
triples, `halves`/`whole` as equal stakes, and the exchanges that turn a
fresh block into an empty cell (`try_alloc`) and back (`free`).
-/
import Proverb.Machine.Heap

namespace Proverb.Machine
open Charter Classical

variable {Vs : Values} {R : Nat → Type _} [∀ n, Charter (R n)]

/-- Everything a Setting needs besides the Heap: the stakes in each
    logical part, and the other Corps (tags 1, 2, ...). -/
structure HeapParams (Vs : Values) (R : Nat → Type _) [∀ n, Charter (R n)] where
  gst : Vs.G → Holding (heapFamily Vs R)
  gst_copy : ∀ g, Vs.copyable g → gst g = empty
  Cs : (n : Nat) → Corp Vs (heapFamily Vs R) (n + 1)

/-- A Setting whose tag 0 is the Heap. -/
@[reducible] noncomputable def heapSetting (P : HeapParams Vs R) : Setting where
  Vs := Vs
  F := heapFamily Vs R
  gst := P.gst
  gst_copy := P.gst_copy
  C := fun | 0 => heapCorp R | n + 1 => P.Cs n

/-- The stake of one cell part. -/
def cellS (t : Vs.Ty) (l : Loc) (f : PFrac) (s : Option Vs.V) : HStake Vs :=
  ⟨fun _ => .none, fun l' => if l' = l then .part t f s else .none⟩

/-- The block token alone, carved. -/
def tokS (i n al : Nat) : HStake Vs :=
  ⟨fun j => if j = i then .tok n al false else .none, fun _ => .none⟩

/-! ### Memory facts -/

theorem view_some {m : Mem Vs} {t i : Nat} {b : Block Vs} (h : m.view t i = some b) :
    m.live i = some b ∧ b.tag = t := by
  unfold Mem.view at h
  split at h
  · rename_i b' hl
    by_cases e : b'.tag = t
    · simp [e] at h; subst h; exact ⟨hl, e⟩
    · simp [e] at h
  · cases h

theorem view_set {m : Mem Vs} {i : Nat} {b b2 : Block Vs} (hl : m.live i = some b)
    (lv : b2.live = true) (tg : b2.tag = b.tag) (t : Nat) :
    (m.set i b2).view t = if b.tag = t then View.put (m.view t) i b2 else m.view t := by
  funext j
  by_cases ej : j = i
  · subst ej
    by_cases e : b.tag = t
    · simp [Mem.view, Mem.live, Mem.set_blocks, View.put, lv, tg, e]
    · have : m.view t j = none := by simp only [Mem.view, hl]; simp [e]
      rw [if_neg e, this]
      simp [Mem.view, Mem.live, Mem.set_blocks, lv, tg, e]
  · by_cases e : b.tag = t <;> simp [Mem.view, Mem.live, Mem.set_blocks, View.put, ej, e]

theorem read_write {b b2 : Block Vs} {off : Nat} {bs : List AByte}
    (h : b2.bytes = b.write off bs) : b2.read off bs.length = bs := by
  apply List.ext_getElem
  · simp [Block.read, Raw.Block.read]
  · intro k h1 h2
    simp only [Block.read, Raw.Block.read, Raw.Block.write, List.getElem_map, List.getElem_range, h, Block.write]
    rw [if_pos ⟨by omega, by omega⟩]
    simp [List.getD, h2]

/-- What `store` leaves at the location it wrote. -/
theorem observe_store {b b2 : Block Vs} {t : Vs.Ty} {a : Loc} {v : Vs.V}
    (hf : fits b t a.addr.off) (ht : Vs.hasTy v t)
    (hby : b2.bytes = b.write a.addr.off (Vs.encode v))
    {L : List (Rec Vs)} (hrc : b2.recs = ⟨a.addr.off, a.cell, t, Vs.ghost v⟩ :: L)
    (hs : b2.size = b.size) (hal : b2.align = b.align) :
    b2.observe t a = some v := by
  have hf2 : fits b2 t a.addr.off := by unfold fits at hf ⊢; rw [hs, hal]; exact hf
  unfold Block.observe
  rw [if_pos hf2]
  simp only [Block.find, hrc, List.find?_cons, Block.isAt, beq_self_eq_true, Bool.and_self,
    ite_true]
  have := read_write hby
  rw [Vs.encode_len v t ht] at this
  rw [this]
  exact Vs.roundtrip v t ht

/-! ### Updating the one cell of a block -/

theorem cellS_cell (t : Vs.Ty) (l : Loc) (f : PFrac) (s : Option Vs.V) (l' : Loc) :
    (cellS t l f s).cell l' = if l' = l then .part t f s else .none := rfl

theorem join_cellS_at {t : Vs.Ty} {a : Loc} {f : PFrac} {s : Option Vs.V} (rest : HStake Vs) :
    (join (cellS t a f s) rest).cell a = join (CellPart.part t f s) (rest.cell a) := by
  simp [cellS]

theorem join_cellS_off {t : Vs.Ty} {a l : Loc} {f : PFrac} {s : Option Vs.V} (rest : HStake Vs)
    (h : l ≠ a) : (join (cellS t a f s) rest).cell l = rest.cell l := by
  simp [cellS, h]; exact unit_left _

theorem join_cellS_blk {t : Vs.Ty} {a : Loc} {f : PFrac} {s : Option Vs.V} (rest : HStake Vs)
    (i : Nat) : (join (cellS t a f s) rest).blk i = rest.blk i := by
  simp [cellS]; exact unit_left _

/-- Replacing the block that holds a whole cell, keeping its size,
    alignment and the Heap's record discipline, keeps the books, with the
    cell's new slot. -/
theorem cell_update {v : View Vs} {t : Vs.Ty} {a : Loc} {s s' : Option Vs.V} {rest : HStake Vs}
    {b b2 : Block Vs} (h : hbooks v (join (cellS t a PFrac.one s) rest))
    (hb : v a.addr.blk = some b) (hs : b2.size = b.size) (hal : b2.align = b.align)
    (hr : ∀ r ∈ b2.recs, r.off = 0 ∧ r.cell = 0) (hok : cellOk b2 t a s') :
    hbooks (View.put v a.addr.blk b2) (join (cellS t a PFrac.one s') rest) := by
  obtain ⟨hv, hrec, hk, hc⟩ := h
  have ca := hv.2 a
  rw [join_cellS_at] at ca
  have rn : rest.cell a = .none := cell_whole ca
  obtain ⟨f0, e0⟩ := cell_part (hv.2 a |> fun x => by rw [join_cellS_at] at x; exact x) rfl
  rw [← join_cellS_at] at e0
  obtain ⟨a0, a1, b', hb', hf, _⟩ := hc a t f0 s e0
  rw [hb] at hb'; cases hb'
  refine ⟨⟨fun i => ?_, fun l => ?_⟩, fun j c hj => ?_, fun j n al raw hj => ?_,
    fun l t2 f2 s2 hl => ?_⟩
  · rw [join_cellS_blk]; have := hv.1 i; rw [join_cellS_blk] at this; exact this
  · by_cases e : l = a
    · subst e; rw [join_cellS_at, rn]; show PFrac.one.q ≤ 1; simp [PFrac.one]
    · rw [join_cellS_off _ e]; have := hv.2 l; rw [join_cellS_off _ e] at this; exact this
  · by_cases e : j = a.addr.blk
    · simp [View.put, e] at hj; subst hj; exact hr
    · simp [View.put, e] at hj; exact hrec j c hj
  · rw [join_cellS_blk] at hj
    have hj' : (join (cellS t a PFrac.one s) rest).blk j = .tok n al raw := by
      rw [join_cellS_blk]; exact hj
    obtain ⟨c, hcj, h1, h2, h3⟩ := hk j n al raw hj'
    by_cases e : j = a.addr.blk
    · subst e
      rw [hb] at hcj; cases hcj
      have raw0 : raw = false := by
        cases raw
        · rfl
        · have := (h3 rfl).2 a rfl; rw [e0] at this; cases this
      subst raw0
      exact ⟨b2, by simp [View.put], hs.trans h1, hal.trans h2, fun h => by cases h⟩
    · refine ⟨c, by simp [View.put, e, hcj], h1, h2, fun r => ⟨(h3 r).1, fun l hl => ?_⟩⟩
      have hla : l ≠ a := by intro x; subst x; exact e hl.symm
      rw [join_cellS_off _ hla]
      have := (h3 r).2 l hl; rw [join_cellS_off _ hla] at this; exact this
  · by_cases e : l = a
    · subst e
      rw [join_cellS_at, rn] at hl
      cases hl
      refine ⟨a0, a1, b2, by simp [View.put], ?_, hok⟩
      unfold fits at hf ⊢; rw [hs, hal]; exact hf
    · rw [join_cellS_off _ e] at hl
      have hl' : (join (cellS t a PFrac.one s) rest).cell l = .part t2 f2 s2 := by
        rw [join_cellS_off _ e]; exact hl
      obtain ⟨l0, l1, c, hcl, rest'⟩ := hc l t2 f2 s2 hl'
      have eb : l.addr.blk ≠ a.addr.blk := by
        intro eb; apply e
        cases l with | mk la lc => cases a with | mk aa ac =>
        cases la; cases aa; simp_all
      exact ⟨l0, l1, c, by simp [View.put, eb, hcl], rest'⟩

/-! ### Reading the books at a cell -/

theorem cell_at {v : View Vs} {t : Vs.Ty} {a : Loc} {f : PFrac} {s : Option Vs.V}
    {rest : HStake Vs} (h : hbooks v (join (cellS t a f s) rest)) :
    a.addr.off = 0 ∧ a.cell = 0 ∧ ∃ b, v a.addr.blk = some b ∧ fits b t 0 ∧ cellOk b t a s := by
  have va := h.1.2 a
  rw [join_cellS_at] at va
  obtain ⟨f', e⟩ := cell_part va rfl
  rw [← join_cellS_at] at e
  exact h.2.2.2 a t f' s e

theorem fits_at {b : Block Vs} {t : Vs.Ty} {a : Loc} (a0 : a.addr.off = 0) (h : fits b t 0) :
    fits b t a.addr.off := by rw [a0]; exact h

/-- The records of a block the Heap's books see are all at offset 0,
    cell 0, and so are those left after taking one out. -/
theorem recs_unrec {v : View Vs} {X : HStake Vs} (h : hbooks v X) {i : Nat} {b : Block Vs}
    (hb : v i = some b) (off cell : Nat) :
    ∀ r ∈ b.unrec off cell, r.off = 0 ∧ r.cell = 0 := by
  intro r hr
  exact h.2.1 i b hb r (List.mem_filter.mp hr).1

theorem Mem.set_set (m : Mem Vs) (i : Nat) (b b' : Block Vs) :
    (m.set i b).set i b' = m.set i b' := by
  cases m; simp only [Mem.set, Mem.mk.injEq, and_true]
  funext j; by_cases e : j = i <;> simp [e]

theorem put_put (v : View Vs) (i : Nat) (b b' : Block Vs) :
    View.put (View.put v i b) i b' = View.put v i b' := by
  funext j; by_cases e : j = i <;> simp [View.put, e]

/-- After replacing a Heap block by one with the same tag, other Corps see
    nothing new and the Heap sees the new block. -/
theorem heap_set {m : Mem Vs} {i : Nat} {b b2 : Block Vs} (hl : m.live i = some b)
    (tg : b.tag = 0) (lv : b2.live = true) (tg2 : b2.tag = b.tag) :
    (∀ d, d ≠ 0 → (m.set i b2).view d = m.view d) ∧
    (m.set i b2).view 0 = View.put (m.view 0) i b2 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [view_set hl lv tg2, if_neg (by rw [tg]; exact Ne.symm hd)]
  · rw [view_set hl lv tg2, if_pos tg]

variable {P : HeapParams Vs R}

/-! ### `Grant` as a place -/

/-- `Place<T, a>` for `Grant<T, a, f>`, at any fraction. The permission's
    snapshot is its `slot`. -/
noncomputable def grantPlace (P : HeapParams Vs R) (t : Vs.Ty) (a : Loc) (f : PFrac) :
    PlaceImpl (heapSetting P) 0 t a (Option Vs.V) where
  stakes s := Holding.single 0 (cellS t a f s)
  ready s := s.isSome
  value s h := s.get h
  load_ok s h := by
    intro m rest _ hb
    simp only [Holding.single_same] at hb
    cases s with
    | none => cases h
    | some x =>
      obtain ⟨_, _, b, hv, _, hok⟩ := cell_at hb
      refine ⟨⟨b, hv⟩, ?_⟩
      unfold observe
      rw [(view_some hv).1]
      exact hok

/-- `PlaceMut<T, a>` for `Grant<T, a, 1>`. A `Grant` has no field that
    `frame` keeps, so its frame is a placeholder. -/
noncomputable def grantPlaceMut (P : HeapParams Vs R) (t : Vs.Ty) (a : Loc) :
    PlaceMutImpl (heapSetting P) 0 t a (Option Vs.V) where
  toPlaceImpl := grantPlace P t a PFrac.one
  Fr := Unit
  frame _ := ()
  frame_keeps s s' _ d hd := by
    show Holding.single (F := heapFamily Vs R) 0 (cellS t a PFrac.one s) d =
      Holding.single (F := heapFamily Vs R) 0 (cellS t a PFrac.one s') d
    unfold Holding.single
    rw [dif_neg (Ne.symm hd), dif_neg (Ne.symm hd)]
  set _ v := some v
  store_ok s v hs ht := by
    intro m rest hm hb
    simp only [grantPlace, Holding.single_same] at hb ⊢
    cases s with
    | none => cases hs
    | some x =>
      obtain ⟨a0, a1, b, hv, hf, hok⟩ := cell_at hb
      obtain ⟨hl, tg⟩ := view_some hv
      -- every record of a Heap block is at the cell's location, so the
      -- store hits no other
      have hroom : room (S := heapSetting P) m t a := by
        intro b' hb' r hr _ hi
        rw [hl] at hb'; cases hb'
        obtain ⟨r0, r1⟩ := hb.2.1 _ b hv r hr
        simp [Block.isAt, r0, r1, a0, a1] at hi
      refine ⟨⟨b, hv⟩, ⟨x, by unfold observe; rw [hl]; exact hok⟩, hroom, fun old m2 r => ?_⟩
      obtain ⟨m1, s1, s2⟩ := r
      cases s1 with
      | take _ _ _ b' hl' _ =>
        rw [hl] at hl'; cases hl'
        cases s2 with
        | store _ _ _ b1 _ hl1 hf1 _ =>
          have e1 : b1 = { b with recs := b.unrec a.addr.off a.cell } := by
            have := Mem.live_some hl1
            simp [Mem.set_blocks] at this
            exact this.1.symm
          subst e1
          have lv := (Mem.live_some hl).2
          show hbooks (Mem.view _ 0) _
          rw [Mem.set_set, view_set hl ?lv ?tg, if_pos tg]
          case lv => exact lv
          case tg => rfl
          refine cell_update hb hv rfl rfl ?_ ?_
          · intro r hr
            rcases List.mem_cons.mp hr with e | e
            · subst e; exact ⟨a0, a1⟩
            · exact recs_unrec hb hv _ _ r (List.mem_filter.mp e).1
          · exact observe_store hf1 ht rfl rfl rfl rfl
  set_ready _ _ := rfl
  set_value _ _ := rfl
  set_frame _ _ := rfl

/-- An initialized source slot keeps a small typed snapshot. Its semantic
    grant carries the represented value. No inverse on arbitrary machine
    values, or common small encoding of all the slot types, is required. -/
noncomputable def typedGrant (P : HeapParams Vs R) (t : Vs.Ty) (a : Loc)
    {A : Type} (repr : A → Vs.V) (ty : ∀ x, Vs.hasTy (repr x) t) :
    TypedPlaceMut (heapSetting P) 0 t a A A :=
  (grantPlaceMut P t a).restrict (fun x => some (repr x)) repr ty
    (fun _ y => y) (fun _ _ => rfl)

/-! ### `init` and `take` -/

/-- `init`: storing `v` into an empty whole cell. -/
theorem init_triple (P : HeapParams Vs R) (t : Vs.Ty) (a : Loc) (v : Vs.V)
    (ht : Vs.hasTy v t) :
    Triple (heapSetting P) 0 (cellS t a PFrac.one none) (.store t a v)
      (fun _ => cellS t a PFrac.one (some v)) := by
  intro m rest hm hb
  obtain ⟨a0, a1, b, hv, hf, hok⟩ := cell_at hb
  obtain ⟨hl, tg⟩ := view_some hv
  -- the cell is empty and every record of a Heap block is at its location,
  -- so the store hits nothing
  have hcl : b.clearable a (Vs.size t) 1 := by
    intro r hr _
    exfalso
    obtain ⟨r0, r1⟩ := hb.2.1 _ b hv r hr
    have := List.find?_eq_none.mp hok r hr
    simp [Block.isAt, r0, r1, a0, a1] at this
  refine ⟨fun hfault => hfault ⟨_, _, Step.store m t a v b ht hl (fits_at a0 hf) hcl⟩,
    fun r m' s => ?_⟩
  cases s with
  | store _ _ _ b' _ hl' hf' _ =>
    rw [hl] at hl'; cases hl'
    have lv := (Mem.live_some hl).2
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [view_set hl ?lv ?tg, if_neg (by rw [tg]; exact Ne.symm hd)]
      case lv => exact lv
      case tg => rfl
    show hbooks (Mem.view _ 0) _
    rw [view_set hl ?lv2 ?tg2, if_pos tg]
    case lv2 => exact lv
    case tg2 => rfl
    refine cell_update hb hv rfl rfl ?_ (observe_store hf' ht rfl rfl rfl rfl)
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · subst e; exact ⟨a0, a1⟩
    · exact hb.2.1 _ b hv r (List.mem_filter.mp e).1

/-- `take`: moving the value out of a whole cell, which is left empty. -/
theorem take_triple (P : HeapParams Vs R) (t : Vs.Ty) (a : Loc) (x : Vs.V) :
    Triple (heapSetting P) 0 (cellS t a PFrac.one (some x)) (.take t a)
      (fun _ => cellS t a PFrac.one none) := by
  intro m rest hm hb
  obtain ⟨a0, a1, b, hv, hf, hok⟩ := cell_at hb
  obtain ⟨hl, tg⟩ := view_some hv
  refine ⟨fun hfault => hfault ⟨_, _, Step.take m t a x b hl hok⟩, fun r m' s => ?_⟩
  cases s with
  | take _ _ _ b' hl' _ =>
    rw [hl] at hl'; cases hl'
    have lv := (Mem.live_some hl).2
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [view_set hl ?lv ?tg, if_neg (by rw [tg]; exact Ne.symm hd)]
      case lv => exact lv
      case tg => rfl
    show hbooks (Mem.view _ 0) _
    rw [view_set hl ?lv2 ?tg2, if_pos tg]
    case lv2 => exact lv
    case tg2 => rfl
    exact cell_update hb hv rfl rfl (recs_unrec hb hv _ _) (show Block.find _ _ _ = none from
      find_unrec (S := heapSetting P) b _ _)

/-- What `take` returns is the cell's value. -/
theorem take_reply {S : Setting} {m m' : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {x : S.Vs.V}
    {r : Reply S.Vs} (s : Step m (.take t a) r m') (h : observe m t a = some x) :
    r = .val x := by
  cases s with
  | take _ _ v b hl ho =>
    simp only [observe, hl, Option.bind_some] at h
    rw [ho] at h; cases h; rfl

/-! ### `halves` and `whole` -/

theorem HStake.ext' {x y : HStake Vs} (hb : ∀ i, x.blk i = y.blk i)
    (hc : ∀ l, x.cell l = y.cell l) : x = y := by
  cases x; cases y; simp only [HStake.mk.injEq]; exact ⟨funext hb, funext hc⟩

/-- A whole cell is two halves with the same slot, and two such halves are
    the whole cell: `halves` and `whole` change no stake. -/
theorem halves_eq (t : Vs.Ty) (a : Loc) (s : Option Vs.V) :
    cellS t a PFrac.one s = join (cellS t a PFrac.half s) (cellS t a PFrac.half s) := by
  apply HStake.ext'
  · intro i; rfl
  · intro l
    simp only [HStake.join_cell, cellS_cell]
    by_cases e : l = a
    · simp only [e, ite_true]
      show _ = CellPart.join _ _
      rw [CellPart.join_pp]; simp [PFrac.halves]
    · simp only [e, ite_false]; rfl

/-! ### A fresh block becomes an empty cell, and back -/

@[simp] theorem blk_none_l (x : BlkPart) : join BlkPart.none x = x := unit_left x
@[simp] theorem blk_none_r (x : BlkPart) : join x BlkPart.none = x := unit x
@[simp] theorem cellp_none_l (x : CellPart Vs) : join CellPart.none x = x := unit_left x
@[simp] theorem cellp_none_r (x : CellPart Vs) : join x CellPart.none = x := unit x

/-- The location of the one cell of block `i`. -/
def cellLoc (i : Nat) : Loc := ⟨⟨i, 0⟩, 0⟩

/-- `try_alloc`'s exchange: an uncarved block whose size and alignment
    fit `T` becomes an empty cell of `T` and the carved block token. -/
theorem carve (t : Vs.Ty) (i n al : Nat) (hs : Vs.size t ≤ n) (ha : Vs.align t ∣ al)
    (v : View Vs) (rest : HStake Vs) (h : hbooks v (join (hborn ⟨i, 0⟩ n al) rest)) :
    hbooks v (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al)) rest) := by
  have h' := h
  rw [comm] at h'
  obtain ⟨ri, rc, b, hb, bs, ba, br⟩ := hborn_parts h'
  obtain ⟨hv, hrec, hk, hc⟩ := h
  -- the old total and the new one, part by part
  have ob : ∀ j, j ≠ i → (join (hborn ⟨i, 0⟩ n al : HStake Vs) rest).blk j = rest.blk j := by
    intro j e; simp [hborn, e]
  have oc : ∀ l, (join (hborn ⟨i, 0⟩ n al : HStake Vs) rest).cell l = rest.cell l := by
    intro l; simp [hborn]
  have nb : ∀ j, (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al)) rest).blk j =
      if j = i then .tok n al false else rest.blk j := by
    intro j; by_cases e : j = i
    · subst e; simp [cellS, tokS, ri]
    · simp [cellS, tokS, e]
  have nc : ∀ l, (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al)) rest).cell l =
      if l = cellLoc i then .part t PFrac.one none else rest.cell l := by
    intro l; by_cases e : l = cellLoc i
    · subst e; simp [cellS, tokS, rc (cellLoc i) rfl]
    · simp [cellS, tokS, e]
  refine ⟨⟨fun j => ?_, fun l => ?_⟩, hrec, fun j n' al' raw hj => ?_, fun l t2 f2 s2 hl => ?_⟩
  · rw [nb]; split
    · simp [Charter.valid]
    · rename_i e; have := hv.1 j; rw [ob j e] at this; exact this
  · rw [nc]; split
    · show PFrac.one.q ≤ 1; simp [PFrac.one]
    · have := hv.2 l; rw [oc] at this; exact this
  · rw [nb] at hj
    split at hj
    · rename_i e; subst e; cases hj
      exact ⟨b, hb, bs, ba, fun h => by cases h⟩
    · rename_i e
      obtain ⟨c, hcj, h1, h2, h3⟩ := hk j n' al' raw (by rw [ob j e]; exact hj)
      refine ⟨c, hcj, h1, h2, fun r => ⟨(h3 r).1, fun l hl => ?_⟩⟩
      have hli : l ≠ cellLoc i := by intro x; subst x; exact e hl.symm
      rw [nc, if_neg hli]
      have := (h3 r).2 l hl; rw [oc] at this; exact this
  · rw [nc] at hl
    split at hl
    · rename_i e; subst e; cases hl
      refine ⟨rfl, rfl, b, hb, ⟨by simp [bs]; omega, by simp, by rw [ba]; exact ha⟩, ?_⟩
      show Block.find b 0 0 = none
      simp [Block.find, br]
    · obtain ⟨l0, l1, c, rest'⟩ := hc l t2 f2 s2 (by rw [oc]; exact hl)
      exact ⟨l0, l1, c, rest'⟩

/-- `free`'s exchange: an empty whole cell and its carved block token
    become the uncarved block, ready to be retired. -/
theorem uncarve (t : Vs.Ty) (i n al : Nat) (v : View Vs) (rest : HStake Vs)
    (h : hbooks v (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al)) rest)) :
    hbooks v (join (hborn ⟨i, 0⟩ n al) rest) := by
  obtain ⟨hv, hrec, hk, hc⟩ := h
  -- what the old total says at block `i`
  have vb := hv.1 i
  simp only [HStake.join_blk, cellS, tokS, ite_true, blk_none_l] at vb
  have ri : rest.blk i = .none := blk_none_of_tok (by rw [comm]; exact vb)
  have vc := hv.2 (cellLoc i)
  simp only [HStake.join_cell, cellS, tokS, ite_true, cellp_none_r] at vc
  have rl : rest.cell (cellLoc i) = .none := cell_whole vc
  have ob : ∀ j, j ≠ i →
      (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al) : HStake Vs) rest).blk j =
        rest.blk j := by
    intro j e; simp [cellS, tokS, e]
  have oc : ∀ l, l ≠ cellLoc i →
      (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al) : HStake Vs) rest).cell l =
        rest.cell l := by
    intro l e; simp [cellS, tokS, e]
  have otok : (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al) : HStake Vs)
      rest).blk i = .tok n al false := by simp [cellS, tokS, ri]
  have ocell : (join (join (cellS t (cellLoc i) PFrac.one none) (tokS i n al) : HStake Vs)
      rest).cell (cellLoc i) = .part t PFrac.one none := by simp [cellS, tokS, rl]
  obtain ⟨b, hb, bs, ba, _⟩ := hk i n al false otok
  obtain ⟨_, _, b', hb', _, hok⟩ := hc _ _ _ _ ocell
  have hb2 : v i = some b' := hb'
  rw [hb] at hb2; cases hb2
  -- the rest holds no other cell of block `i`
  have rci : ∀ l : Loc, l.addr.blk = i → rest.cell l = .none := by
    intro l hl
    by_cases e : l = cellLoc i
    · subst e; exact rl
    · cases e2 : rest.cell l with
      | none => rfl
      | part t2 f2 s2 =>
        obtain ⟨l0, l1, _⟩ := hc l t2 f2 s2 (by rw [oc l e]; exact e2)
        exfalso; apply e
        cases l with | mk la lc => cases la; simp_all [cellLoc]
      | bad => exact absurd (hv.2 l) (by rw [oc l e, e2]; simp [Charter.valid, CellPart.valid])
  -- and block `i` has no records: they would all be at offset 0, cell 0
  have bnil : b.recs = [] := by
    cases e : b.recs with
    | nil => rfl
    | cons r rs =>
      exfalso
      obtain ⟨r0, r1⟩ := hrec i b hb r (by rw [e]; exact List.mem_cons_self)
      have : Block.find b 0 0 = none := hok
      simp only [Block.find, e, List.find?_cons, Block.isAt, r0, r1] at this
      simp at this
  have nb : ∀ j, (join (hborn ⟨i, 0⟩ n al : HStake Vs) rest).blk j =
      if j = i then .tok n al true else rest.blk j := by
    intro j; by_cases e : j = i
    · subst e; simp [hborn, ri]
    · simp [hborn, e]
  have nc : ∀ l, (join (hborn ⟨i, 0⟩ n al : HStake Vs) rest).cell l = rest.cell l := by
    intro l; simp [hborn]
  refine ⟨⟨fun j => ?_, fun l => ?_⟩, hrec, fun j n' al' raw hj => ?_, fun l t2 f2 s2 hl => ?_⟩
  · rw [nb]; split
    · simp [Charter.valid]
    · rename_i e; have := hv.1 j; rw [ob j e] at this; exact this
  · rw [nc]
    by_cases e : l = cellLoc i
    · subst e; rw [rl]; trivial
    · have := hv.2 l; rw [oc l e] at this; exact this
  · rw [nb] at hj
    split at hj
    · rename_i e; subst e; cases hj
      exact ⟨b, hb, bs, ba, fun _ => ⟨bnil, fun l hl => by rw [nc]; exact rci l hl⟩⟩
    · rename_i e
      obtain ⟨c, hcj, h1, h2, h3⟩ := hk j n' al' raw (by rw [ob j e]; exact hj)
      refine ⟨c, hcj, h1, h2, fun r => ⟨(h3 r).1, fun l hl => ?_⟩⟩
      have hli : l ≠ cellLoc i := by intro x; subst x; exact e hl.symm
      rw [nc]
      have := (h3 r).2 l hl; rw [oc l hli] at this; exact this
  · rw [nc] at hl
    by_cases e : l = cellLoc i
    · subst e; rw [rl] at hl; cases hl
    · exact hc l t2 f2 s2 (by rw [oc l e]; exact hl)

end Proverb.Machine

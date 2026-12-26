/-
The Heap's four operations, each proved as a triple against the machine:
  load_ok   : any positive fraction of each byte; returns exactly those bytes
  store_ok  : whole bytes; afterwards the holder owns the new bytes
  malloc_ok : birth of a 16-aligned block tagged Heap, or failure (null)
  free_ok   : the block token and every byte, whole
-/
import Storage.Heap

namespace Storage
open Charter

section
variable (hT : Nat)

theorem heap_cell {x f : HeapStake} {m : Mem} (hb : heapBal (view m hT) (join x f)) (c : Addr) :
    Cell.join (x.1 c) (f.1 c) = cellOf (view m hT) c := hb.1 c

theorem heap_tok {x f : HeapStake} {m : Mem} (hb : heapBal (view m hT) (join x f)) (i : Nat) :
    Tok.join (x.2 i) (f.2 i) = tokOf (view m hT) i := hb.2.1 i

/-- Holding part of a cell means it is a live Heap byte with that value. -/
theorem owned_cell {x f : HeapStake} {m : Mem} (hb : heapBal (view m hT) (join x f))
    {c : Addr} {q : Rat} {hq : 0 < q} {v : AByte} (hx : x.1 c = .own q hq v) :
    ∃ b, view m hT c.blk = some b ∧ c.off < b.size ∧ b.bytes c.off = v ∧ (q = 1 → f.1 c = .none) := by
  have e := heap_cell hT hb c
  rw [hx] at e
  unfold cellOf at e
  split at e
  · rename_i b hv
    split at e
    · rename_i hlt
      obtain ⟨h1, h2⟩ := Cell.own_join_full e
      exact ⟨b, hv, hlt, h1.symm, h2⟩
    · exact absurd e (Cell.own_join_ne_none _)
  · exact absurd e (Cell.own_join_ne_none _)

theorem load_ok (x : HeapStake) (blk off : Nat) (bs : List AByte) (al : Nat)
    (q : Nat → Rat) (hq : ∀ k, 0 < q k) (hn : 0 < bs.length)
    (hx : ∀ k (hk : k < bs.length), x.1 ⟨blk, off + k⟩ = .own (q k) (hq k) bs[k])
    (hdata : AByte.uninit ∉ bs) (hal : al ∣ 16) (hoff : al ∣ off) :
    HTriple hT x (.load ⟨blk, off⟩ bs.length al) (fun r => r = .bytes bs) (fun _ => x) := by
  intro m f hm hb
  have key : ∀ k (hk : k < bs.length), ∃ b, view m hT blk = some b ∧ off + k < b.size ∧
      b.bytes (off + k) = bs[k] := by
    intro k hk
    obtain ⟨b, hv, hlt, hv2, _⟩ := owned_cell hT hb (hx k hk)
    exact ⟨b, hv, hlt, hv2⟩
  obtain ⟨b, hv, _, _⟩ := key 0 hn
  obtain ⟨hl, _⟩ := view_some hv
  have hlen : off + bs.length ≤ b.size := by
    obtain ⟨b', hv', hlt, _⟩ := key (bs.length - 1) (by omega)
    rw [hv] at hv'; cases hv'; omega
  have hread : b.read off bs.length = bs := by
    apply List.ext_getElem
    · simp [Block.read]
    · intro k h1 h2
      obtain ⟨b', hv', _, hbyte⟩ := key k h2
      rw [hv] at hv'; cases hv'
      simp [Block.read, hbyte]
  have hak := hb.2.2 blk b hv
  refine ⟨?_, fun r m' s => ?_⟩
  · simp only [Faults, not_or]
    refine ⟨fun h => h ⟨b, hl, hak.2, hlen⟩, fun h => h (aligned_of m hm blk b hl hak.1 off al hal hoff), ?_⟩
    rintro ⟨b', hl', hu⟩
    rw [Mem.live_det hl' hl, hread] at hu
    exact hdata hu
  · cases s with
    | load _ _ _ b' hb' =>
      rw [Mem.live_det hb' hl, hread]
      exact ⟨fun _ _ => rfl, rfl, hb⟩

theorem store_ok (x : HeapStake) (blk off : Nat) (old nw : List AByte) (al : Nat)
    (hlen : old.length = nw.length) (hn : 0 < nw.length)
    (hx : ∀ k (hk : k < old.length), x.1 ⟨blk, off + k⟩ = Cell.full old[k])
    (hal : al ∣ 16) (hoff : al ∣ off) :
    HTriple hT x (.store ⟨blk, off⟩ al nw) (fun _ => True)
      (fun _ => (fun c => if c.blk = blk ∧ off ≤ c.off ∧ c.off < off + nw.length
                          then Cell.full (nw.getD (c.off - off) .uninit) else x.1 c, x.2)) := by
  intro m f hm hb
  have key : ∀ k (hk : k < old.length), ∃ b, view m hT blk = some b ∧ off + k < b.size ∧
      f.1 ⟨blk, off + k⟩ = .none := by
    intro k hk
    obtain ⟨b, hv, hlt, _, hf⟩ := owned_cell hT hb (hx k hk)
    exact ⟨b, hv, hlt, hf rfl⟩
  obtain ⟨b, hv, _, _⟩ := key 0 (by omega)
  obtain ⟨hl, htag⟩ := view_some hv
  have hsize : off + nw.length ≤ b.size := by
    obtain ⟨b', hv', hlt, _⟩ := key (old.length - 1) (by omega)
    rw [hv] at hv'; cases hv'; omega
  have hak := hb.2.2 blk b hv
  refine ⟨?_, fun r m' s => ?_⟩
  · simp only [Faults, not_or]
    exact ⟨fun h => h ⟨b, hl, hak.2, hsize⟩, fun h => h (aligned_of m hm blk b hl hak.1 off al hal hoff)⟩
  · cases s with
    | store _ _ _ b' hb' =>
      rw [Mem.live_det hb' hl]
      have hw : (b.write off nw).live = true := (Mem.live_some hl).2
      refine ⟨only_set hl htag htag, trivial, ?_, ?_, ?_⟩
      · intro c
        change Cell.join _ (f.1 c) = _
        by_cases ec : c.blk = blk
        · have vs : view (m.set blk (b.write off nw)) hT c.blk = some (b.write off nw) := by
            rw [ec, view_set_same hw]; simp [Block.write, htag]
          by_cases hr : off ≤ c.off ∧ c.off < off + nw.length
          · simp only [ec, hr, and_self, ite_true]
            obtain ⟨_, _, _, hf⟩ := key (c.off - off) (by omega)
            have : (⟨blk, off + (c.off - off)⟩ : Addr) = c := by
              cases c; simp at ec hr ⊢; omega
            rw [this] at hf
            rw [hf, Cell.join_none]
            unfold cellOf
            rw [vs]
            simp [Block.write, hr]
            omega
          · simp only [ec, hr, and_false, ite_false]
            rw [heap_cell hT hb c]
            unfold cellOf
            rw [vs, ec, hv]
            simp [Block.write, hr]
        · simp only [ec, false_and, ite_false]
          rw [heap_cell hT hb c]
          unfold cellOf
          rw [view_set_ne ec]
      · intro i
        change Tok.join (x.2 i) (f.2 i) = _
        rw [heap_tok hT hb i]
        unfold tokOf
        by_cases ei : i = blk
        · subst ei; rw [view_set_same hw, hv]; simp [Block.write, htag]
        · rw [view_set_ne ei]
      · intro i b2 hv2
        by_cases ei : i = blk
        · subst ei; rw [view_set_same hw] at hv2
          simp [Block.write, htag] at hv2; subst hv2
          exact hak
        · rw [view_set_ne ei] at hv2; exact hb.2.2 i b2 hv2

/-- The new holding after a malloc: the token and every byte, uninitialised. -/
def afterMalloc (x : HeapStake) (n : Nat) : Reply → HeapStake
  | .born a => (fun c => if c.blk = a.blk ∧ c.off < n then Cell.full .uninit else x.1 c,
                fun j => if j = a.blk then .tok n else x.2 j)
  | _ => x

theorem malloc_ok (x : HeapStake) (n : Nat) :
    HTriple hT x (.birth hT n 16 .uninit .normal) (fun r => r = .unit ∨ ∃ i, r = .born ⟨i, 0⟩)
      (afterMalloc x n) := by
  intro m f hm hb
  refine ⟨by simp [Faults], fun r m' s => ?_⟩
  cases s with
  | birthFail => exact ⟨fun _ _ => rfl, Or.inl rfl, hb⟩
  | birthOk _ _ _ _ _ base g _ _ hinit =>
    -- the fresh block id was never born
    have fresh : m.blocks m.next = none := hm.1 m.next (Nat.le_refl _)
    have vfresh : ∀ t, view m t m.next = none := by
      intro t; simp [view, Mem.live, fresh]
    let nb : Block := { tag := hT, base, size := n, align := 16, kind := .normal, live := true, bytes := g }
    have vnew : ∀ t j, view { blocks := fun j => if j = m.next then some nb else m.blocks j,
                              next := m.next + 1 } t j =
        if j = m.next then (if hT = t then some nb else none) else view m t j := by
      intro t j
      by_cases e : j = m.next
      · subst e; simp [view, Mem.live, nb]
      · simp [view, Mem.live, e]
    refine ⟨?_, Or.inr ⟨_, rfl⟩, ?_, ?_, ?_⟩
    · intro d hd; funext j
      rw [vnew]
      by_cases e : j = m.next
      · subst e; simp [Ne.symm hd, vfresh]
      · simp [e]
    · intro c
      change Cell.join _ (f.1 c) = _
      simp only [afterMalloc]
      unfold cellOf
      rw [vnew]
      by_cases e : c.blk = m.next
      · have h0 := heap_cell hT hb c
        unfold cellOf at h0
        rw [e, vfresh] at h0
        obtain ⟨hx0, hf0⟩ := Cell.join_eq_none h0
        rw [hf0, Cell.join_none]
        by_cases hc : c.off < n
        · simp [e, hc, nb, hinit c.off]
        · simp [e, hc, hx0, nb]
      · simp only [e, false_and, ite_false]
        have := heap_cell hT hb c
        unfold cellOf at this
        exact this
    · intro i
      change Tok.join _ (f.2 i) = _
      simp only [afterMalloc]
      unfold tokOf
      rw [vnew]
      by_cases e : i = m.next
      · have h0 := heap_tok hT hb i
        unfold tokOf at h0
        rw [e, vfresh] at h0
        obtain ⟨_, hf0⟩ := Tok.join_eq_none h0
        simp [e, hf0, nb, Tok.join]
      · simp only [e, ite_false]
        have := heap_tok hT hb i
        unfold tokOf at this
        exact this
    · intro i b2 hv2
      rw [vnew] at hv2
      by_cases e : i = m.next
      · simp [e, nb] at hv2; subst hv2; exact ⟨rfl, rfl⟩
      · simp [e] at hv2; exact hb.2.2 i b2 hv2

def afterFree (x : HeapStake) (i : Nat) : HeapStake :=
  (fun c => if c.blk = i then .none else x.1 c, fun j => if j = i then .none else x.2 j)

theorem free_ok (x : HeapStake) (i n : Nat) (htok : x.2 i = .tok n)
    (hcells : ∀ k, k < n → ∃ v, x.1 ⟨i, k⟩ = Cell.full v) :
    HTriple hT x (.retire i) (fun _ => True) (fun _ => afterFree x i) := by
  intro m f hm hb
  -- the token says which block, and that nobody else holds it
  have ht := heap_tok hT hb i
  rw [htok] at ht
  unfold tokOf at ht
  split at ht
  · rename_i b hv
    obtain ⟨hn, hf2⟩ := Tok.tok_join ht
    subst hn
    obtain ⟨hl, htag⟩ := view_some hv
    -- nobody else holds any byte of the block
    have hf1 : ∀ k, f.1 ⟨i, k⟩ = .none := by
      intro k
      by_cases hk : k < b.size
      · obtain ⟨v, hxv⟩ := hcells k hk
        obtain ⟨_, _, _, _, hf⟩ := owned_cell hT hb hxv
        exact hf rfl
      · have e := heap_cell hT hb ⟨i, k⟩
        unfold cellOf at e
        simp only at e
        rw [hv] at e
        simp [hk] at e
        exact (Cell.join_eq_none e).2
    refine ⟨by simp [Faults, hl], fun r m' s => ?_⟩
    cases s with
    | retire _ b' hb' =>
      rw [Mem.live_det hb' hl]
      have vdead : view (m.set i { b with live := false }) hT i = none := by
        simp [view, Mem.live, Mem.set]
      refine ⟨only_set hl htag htag, trivial, ?_, ?_, ?_⟩
      · intro c
        change Cell.join _ (f.1 c) = _
        simp only [afterFree]
        by_cases e : c.blk = i
        · have : c = ⟨i, c.off⟩ := by cases c; simp at e ⊢; exact e
          rw [this]; simp only [ite_true]
          rw [hf1]
          unfold cellOf; simp [vdead]; rfl
        · simp only [e, ite_false]
          rw [heap_cell hT hb c]
          unfold cellOf; rw [view_set_ne e]
      · intro j
        change Tok.join _ (f.2 j) = _
        simp only [afterFree]
        by_cases e : j = i
        · subst e; simp [hf2, tokOf, vdead, Tok.join]
        · simp only [e, ite_false]
          rw [heap_tok hT hb j]
          unfold tokOf; rw [view_set_ne e]
      · intro j b2 hv2
        by_cases e : j = i
        · subst e; rw [vdead] at hv2; cases hv2
        · rw [view_set_ne e] at hv2; exact hb.2.2 j b2 hv2
  · exfalso; revert ht; cases f.2 i <;> simp [Tok.join]

end

end Storage

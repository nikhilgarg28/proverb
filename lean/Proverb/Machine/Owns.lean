/-
Who owns each stored value (RFC 0118): what a Corp must say, and what a
store must show, so that no program loses a value that may not be lost.

A Corp says which places a claim owns, or owns a part of. A store of a value
that may not be lost must leave the writer a claim that no other shares the
place with. So right after the store no value in memory holds a part of the
claim to the new one, not even the new value itself. Then the values in
memory that hold parts of each other's claims never form a circle
(`Rooted`): from each of them, going from a value to one that holds a part of
its claim ends at the program (`led_to`). A program that ends with nothing in
its hands has left no such value behind (`nothing_lost`).

This holds for any number of Corps at once, whose cells hold each other's
claims.
-/
import Proverb.Machine.Convert
import Proverb.Machine.Adoption
import Proverb.Machine.ByteHeap
import Proverb.Machine.Place

namespace Proverb.Machine
open Charter

/-- Where a record of block `i` is. -/
def Rec.loc {Vs : Values} (i : Nat) (r : Rec Vs) : Loc := ⟨⟨i, r.off⟩, r.cell⟩

/-- What a Corp says about who owns what is stored in its blocks. In the
    language these are members of `Corp`. They are apart here because the
    models of the Heap that came first (`Heap.lean`, `RangeHeap.lean`) allow
    a value nobody claims, and have no such answer. -/
structure Owning {Vs : Values} {F : Family} {t : Nat} (C : Corp Vs F t) where
  /-- `x` holds the claim to what is stored at `l`, or a part of it. -/
  owns : F.S t → Loc → Prop
  /-- A claim to nothing owns nothing. -/
  owns_empty : ∀ l, ¬ owns empty l
  /-- A joined claim owns what its parts own. -/
  owns_join : ∀ x y l, valid (join x y) → (owns (join x y) l ↔ owns x l ∨ owns y l)
  /-- A value that may not be lost is owned by a claim that is out. -/
  owns_stored : ∀ v x i b r, C.books v x → v i = some b → r ∈ b.recs →
    ¬ Vs.copyable r.g → owns x (r.loc i)

/-- No claim that may be out beside `y` owns a part of `l`. -/
def Owning.Alone {Vs : Values} {F : Family} {t : Nat} {C : Corp Vs F t} (O : Owning C)
    (y : F.S t) (l : Loc) : Prop :=
  ∀ rest, valid (join y rest) → ¬ O.owns rest l

/-- So a Corp whose books allow a value that nobody claims has no answer:
    such books hold with nothing claimed. -/
theorem Owning.all_claimed {Vs : Values} {F : Family} {t : Nat} {C : Corp Vs F t} (O : Owning C)
    {v : View Vs} (h : C.books v empty) {i : Nat} {b : Block Vs} {r : Rec Vs} (hb : v i = some b)
    (hr : r ∈ b.recs) : Vs.copyable r.g :=
  Classical.byContradiction fun nc => O.owns_empty _ (O.owns_stored v _ i b r h hb hr nc)

variable {S : Setting}

/-- What a store of a value that may not be lost asks besides the Corp's
    triple: the claim that comes back is alone at the place. -/
def Keeps (O : ∀ t, Owning (S.C t)) (c : Nat) (op : Op S.Vs) (y : Reply S.Vs → S.F.S c) : Prop :=
  match op with
  | .store _ a v => ¬ S.Vs.copyable (S.Vs.ghost v) → ∀ r, (O c).Alone (y r) a
  | _ => True

/-- The record `r` of block `i` is in `m`, in a block of Corp `t`. -/
def Stored (m : Mem S.Vs) (t i : Nat) (r : Rec S.Vs) : Prop :=
  ∃ b, m.live i = some b ∧ b.tag = t ∧ r ∈ b.recs

/-- The stored value `p` holds a part of the claim to the stored value `q`. -/
def Holds (O : ∀ t, Owning (S.C t)) (m : Mem S.Vs) (p q : Nat × Rec S.Vs) : Prop :=
  ∃ t u, Stored m u p.1 p.2 ∧ Stored m t q.1 q.2 ∧ (O t).owns (S.gst p.2.g t) (q.2.loc q.1)

/-- Stored values hold parts of each other's claims in no circle. -/
def Rooted (O : ∀ t, Owning (S.C t)) (m : Mem S.Vs) : Prop := WellFounded (Holds O m)

/-- A value that holds a claim may not be copied. -/
theorem Holds.not_copyable {O : ∀ t, Owning (S.C t)} {m : Mem S.Vs} {p q : Nat × Rec S.Vs}
    (h : Holds O m p q) : ¬ S.Vs.copyable p.2.g := fun c => by
  obtain ⟨t, _, _, _, o⟩ := h
  rw [S.gst_copy _ c] at o; exact (O t).owns_empty _ o

/-- `Rooted` is kept if each value that is new and may not be lost has no part
    of its claim in memory. -/
theorem Rooted.step {O : ∀ t, Owning (S.C t)} {m m' : Mem S.Vs} (h : Rooted O m)
    (New : Nat → Rec S.Vs → Prop)
    (here : ∀ t i r, Stored m' t i r → ¬ S.Vs.copyable r.g → New i r ∨ Stored m t i r)
    (root : ∀ t i r, New i r → Stored m' t i r → ¬ S.Vs.copyable r.g →
      ∀ p, ¬ Holds O m' p (i, r)) : Rooted O m' := by
  have keep : ∀ q, ¬ S.Vs.copyable q.2.g → Acc (Holds O m') q := by
    intro q
    induction h.apply q with
    | intro q _ ih =>
      refine fun nc => ⟨q, fun p hp => ?_⟩
      have np := hp.not_copyable
      obtain ⟨t, u, sp, sq, o⟩ := id hp
      rcases here _ _ _ sq nc with n | sq
      · exact absurd hp (root _ _ _ n sq nc p)
      rcases here _ _ _ sp np with n | sp'
      · exact ⟨p, fun p' hp' => absurd hp' (root _ _ _ n sp np p')⟩
      · exact ih p ⟨t, u, sp', sq, o⟩ np
  exact ⟨fun q => ⟨q, fun p hp => keep p hp.not_copyable⟩⟩

/-! ### What the claims in memory own -/

theorem big_owns (O : ∀ t, Owning (S.C t)) {t : Nat} {α : Type _} (l : List α) (g : α → S.F.S t)
    (x : Loc) (ok : valid (big l g)) : (O t).owns (big l g) x ↔ ∃ a ∈ l, (O t).owns (g a) x := by
  induction l with
  | nil => simp [(O t).owns_empty x]
  | cons a l ih =>
    simp only [big_cons] at ok ⊢
    rw [(O t).owns_join _ _ _ ok, ih (valid_right _ _ ok)]
    simp

/-- The claims in memory's records own what one of them owns. -/
theorem total_owns (O : ∀ t, Owning (S.C t)) {m : Mem S.Vs} (hm : m.wf) {t : Nat} {l : Loc}
    (ok : valid (recTotal S m t)) :
    (O t).owns (recTotal S m t) l ↔ ∃ u i r, Stored m u i r ∧ (O t).owns (S.gst r.g t) l := by
  unfold recTotal at ok ⊢
  rw [big_owns O _ _ _ ok]
  constructor
  · rintro ⟨i, hi, h⟩
    cases hb : m.blocks i with
    | none => simp only [hb] at h; exact absurd h ((O t).owns_empty l)
    | some b =>
      have vb : valid (blockRec S b t) := by
        rw [big_erase _ _ i hi List.nodup_range] at ok
        have := valid_part _ _ ok
        simpa only [hb] using this
      simp only [hb] at h
      obtain ⟨r, hr, o⟩ := (big_owns O _ _ _ vb).mp h
      refine ⟨b.tag, i, r, ⟨b, ?_, rfl, hr⟩, o⟩
      cases lv : b.live with
      | true => simp [Mem.live, hb, lv]
      | false => rw [(hm.2 _ _ hb).2 lv] at hr; cases hr
  · rintro ⟨u, i, r, ⟨b, hl, _, hr⟩, o⟩
    obtain ⟨hb, _⟩ := Mem.live_some hl
    have hi : i ∈ List.range m.next := List.mem_range.mpr (lt_next hm hb)
    refine ⟨i, hi, ?_⟩
    rw [big_erase _ _ i hi List.nodup_range] at ok
    have vb := valid_part _ _ ok
    simp only [hb] at vb ⊢
    exact (big_owns O _ _ _ vb).mpr ⟨r, hr, o⟩

/-! ### What a step does to the records that may not be lost -/

theorem live_set {m : Mem S.Vs} {i j : Nat} {b : Block S.Vs} (lv : b.live = true) :
    (m.set i b).live j = if j = i then some b else m.live j := by
  unfold Mem.live
  rw [Mem.set_blocks]
  by_cases e : j = i <;> simp [e, lv]

/-- The value a store puts in, as a record. -/
def putIn : Op S.Vs → Nat → Rec S.Vs → Prop
  | .store t a v, i, r => i = a.addr.blk ∧ r = ⟨a.addr.off, a.cell, t, S.Vs.ghost v⟩
  | _, _, _ => False

/-- One block's records replaced: what is there after. -/
theorem stored_set {m : Mem S.Vs} {i : Nat} {b b' : Block S.Vs} (hl : m.live i = some b)
    (lv : b'.live = true) (tg : b'.tag = b.tag) {t j : Nat} {r : Rec S.Vs} :
    Stored (m.set i b') t j r ↔
      (j = i ∧ b.tag = t ∧ r ∈ b'.recs) ∨ (j ≠ i ∧ Stored m t j r) := by
  unfold Stored
  rw [live_set lv]
  by_cases e : j = i
  · subst e
    simp only [ite_true, true_and, ne_eq, not_true, false_and, or_false]
    constructor
    · rintro ⟨b1, h1, h2, h3⟩; cases h1; exact ⟨tg ▸ h2, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨b', rfl, tg.trans h1, h2⟩
  · simp [e]

theorem step_records {m m' : Mem S.Vs} {op : Op S.Vs} {rp : Reply S.Vs}
    (s : Step m op rp m') (hm : m.wf) :
    (∀ t i r, Stored m' t i r → ¬ S.Vs.copyable r.g → putIn op i r ∨ Stored m t i r) ∧
    (∀ t i r, Stored m t i r → ¬ S.Vs.copyable r.g → Stored m' t i r ∨
      S.gst r.g = moveOut S op rp) := by
  cases s with
  | load => exact ⟨fun _ _ _ h _ => .inr h, fun _ _ _ h _ => .inl h⟩
  | take ty a v b hl ho =>
    obtain ⟨hb, lv⟩ := Mem.live_some hl
    obtain ⟨rc, hf, hg⟩ := observe_rec ho
    refine ⟨fun t i r h _ => .inr ?_, fun t i r h _ => ?_⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp h with ⟨rfl, e, hr⟩ | ⟨_, h⟩
      · exact ⟨b, hl, e, (List.mem_filter.mp hr).1⟩
      · exact h
    · by_cases e : i = a.addr.blk
      · obtain ⟨b0, hl0, et, hr⟩ := h
        subst e
        rw [hl] at hl0; cases hl0
        by_cases at' : Block.isAt a.addr.off a.cell r = true
        · right
          have : r ∈ b.recs.filter (Block.isAt a.addr.off a.cell) :=
            List.mem_filter.mpr ⟨hr, at'⟩
          rw [filter_isAt (hm.2 _ _ hb).1 hf] at this
          simp only [List.mem_singleton] at this
          subst this
          simp only [moveOut, hg]
        · left
          exact (stored_set hl (by exact lv) (by rfl)).mpr
            (.inl ⟨rfl, et, List.mem_filter.mpr ⟨hr, by simpa using at'⟩⟩)
      · exact .inl ((stored_set hl (by exact lv) (by rfl)).mpr (.inr ⟨e, h⟩))
  | store ty a v b _ hl _ hc =>
    obtain ⟨_, lv⟩ := Mem.live_some hl
    refine ⟨fun t i r h _ => ?_, fun t i r h nc => .inl ?_⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp h with ⟨rfl, e, hr⟩ | ⟨_, h⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨b, hl, e, (List.mem_filter.mp hr).1⟩
      · exact .inr h
    · by_cases e : i = a.addr.blk
      · obtain ⟨b0, hl0, et, hr⟩ := h
        subst e
        rw [hl] at hl0; cases hl0
        refine (stored_set hl (by exact lv) (by rfl)).mpr (.inl ⟨rfl, et, List.mem_cons_of_mem _ ?_⟩)
        refine List.mem_filter.mpr ⟨hr, ?_⟩
        by_cases hh : Block.hit a (S.Vs.size ty) 1 r = true
        · exact absurd (hc r hr hh) nc
        · simpa using hh
      · exact (stored_set hl (by exact lv) (by rfl)).mpr (.inr ⟨e, h⟩)
  | copy ty src dst n bs bd _ _ hl _ _ hsrc hdst _ _ =>
    obtain ⟨_, lv⟩ := Mem.live_some hl
    refine ⟨fun t i r h nc => .inr ?_, fun t i r h nc => .inl ?_⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp h with ⟨rfl, e, hr⟩ | ⟨_, h⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exfalso
          obtain ⟨k, hk, fk⟩ := List.mem_filterMap.mp hr
          simp only [Option.map_eq_some_iff] at fk
          obtain ⟨r0, h0, rfl⟩ := fk
          exact nc (hsrc k (List.mem_range.mp hk) r0 h0).2
        · exact ⟨bd, hl, e, (List.mem_filter.mp hr).1⟩
      · exact h
    · by_cases e : i = dst.addr.blk
      · obtain ⟨b0, hl0, et, hr⟩ := h
        subst e
        rw [hl] at hl0; cases hl0
        refine (stored_set hl (by exact lv) (by rfl)).mpr
          (.inl ⟨rfl, et, List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hr, ?_⟩))⟩)
        by_cases hh : Block.hit dst (S.Vs.size ty) n r = true
        · exact absurd (hdst r hr hh) nc
        · simpa using hh
      · exact (stored_set hl (by exact lv) (by rfl)).mpr (.inr ⟨e, h⟩)
  | writeBytes ty dst n byte bd hl _ hdst _ =>
    obtain ⟨_, lv⟩ := Mem.live_some hl
    refine ⟨fun t i r h nc => .inr ?_, fun t i r h nc => .inl ?_⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp h with ⟨rfl, e, hr⟩ | ⟨_, h⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exfalso
          obtain ⟨k, _, fk⟩ := List.mem_filterMap.mp hr
          simp only [Option.map_eq_some_iff] at fk
          obtain ⟨g, hg, rfl⟩ := fk
          exact nc (S.Vs.plain_copyable _ _ hg)
        · exact ⟨bd, hl, e, (List.mem_filter.mp hr).1⟩
      · exact h
    · by_cases e : i = dst.addr.blk
      · obtain ⟨b0, hl0, et, hr⟩ := h
        subst e
        rw [hl] at hl0; cases hl0
        refine (stored_set hl (by exact lv) (by rfl)).mpr
          (.inl ⟨rfl, et, List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hr, ?_⟩))⟩)
        by_cases hh : Block.hit dst (S.Vs.size ty) n r = true
        · exact absurd (hdst r hr hh) nc
        · simpa using hh
      · exact (stored_set hl (by exact lv) (by rfl)).mpr (.inr ⟨e, h⟩)
  | birth tag n al _ =>
    have none : m.live m.next = none := by simp [Mem.live, hm.1 m.next (Nat.le_refl _)]
    have grown : ∀ j, (m.grow (Block.fresh tag n al)).live j =
        if j = m.next then some (Block.fresh tag n al) else m.live j := by
      intro j
      by_cases e : j = m.next <;> simp [Mem.live, Mem.grow, e, Block.fresh]
    refine ⟨fun t i r h _ => .inr ?_, fun t i r h _ => .inl ?_⟩
    · obtain ⟨b, hl, et, hr⟩ := h
      rw [grown] at hl
      by_cases e : i = m.next
      · simp only [e, ite_true, Option.some.injEq] at hl
        subst hl; simp [Block.fresh] at hr
      · simp only [e, ite_false] at hl
        exact ⟨b, hl, et, hr⟩
    · obtain ⟨b, hl, et, hr⟩ := h
      have e : i ≠ m.next := by intro e; subst e; rw [none] at hl; cases hl
      exact ⟨b, by rw [grown]; simp [e, hl], et, hr⟩
  | birthFails => exact ⟨fun _ _ _ h _ => .inr h, fun _ _ _ h _ => .inl h⟩
  | retire tag k b hl _ hc =>
    have gone : ∀ j, (m.set k { b with live := false, recs := [] }).live j =
        if j = k then none else m.live j := by
      intro j
      by_cases e : j = k <;> simp [Mem.live, Mem.set_blocks, e]
    refine ⟨fun t i r h _ => .inr ?_, fun t i r h nc => .inl ?_⟩
    · obtain ⟨b0, hl0, et, hr⟩ := h
      rw [gone] at hl0
      by_cases e : i = k
      · simp [e] at hl0
      · simp only [e, ite_false] at hl0
        exact ⟨b0, hl0, et, hr⟩
    · obtain ⟨b0, hl0, et, hr⟩ := h
      have e : i ≠ k := by
        intro e; subst e
        rw [hl] at hl0; cases hl0
        exact nc (hc r hr)
      exact ⟨b0, by rw [gone]; simp [e, hl0], et, hr⟩

/-! ### What a run keeps -/

/-- Where the claim that came back is alone, no value in memory holds a part
    of the claim. -/
theorem alone_root (O : ∀ t, Owning (S.C t)) {m : Mem S.Vs} {own : Holding S.F}
    (hw : Inv S ⟨m, own⟩) {c i : Nat} {r : Rec S.Vs} {y o : S.F.S c} (e : own c = join y o)
    (al : (O c).Alone y (r.loc i)) (st : Stored m c i r) (p : Nat × Rec S.Vs) :
    ¬ Holds O m p (i, r) := by
  rintro ⟨t, u, sp, sq, o'⟩
  have : t = c := by
    obtain ⟨b, h1, e1, _⟩ := st; obtain ⟨b', h2, e2, _⟩ := sq
    rw [h1] at h2; cases h2; exact e2.symm.trans e1
  subst this
  have ok := (S.C t).books_valid _ _ (hw.2 t)
  simp only [e] at ok
  rw [assoc] at ok
  have inside := valid_right _ _ ok
  exact al _ ok (((O t).owns_join _ _ _ inside).mpr
    (.inr ((total_owns O hw.1 (valid_right _ _ inside)).mpr ⟨_, _, _, sp, o'⟩)))

theorem op_rooted (O : ∀ t, Owning (S.C t)) {w : World S} (hw : Inv S w) (hr : Rooted O w.mem)
    {c : Nat} {x : S.F.S c} {op : Op S.Vs} {y : Reply S.Vs → S.F.S c} {o : Holding S.F}
    (T : Triple S c x op y) (K : Keeps O c op y)
    (ho : w.own = join (Holding.single c x) (join (moveIn S op) o))
    {rp : Reply S.Vs} {m' : Mem S.Vs} (s : Step w.mem op rp m') : Rooted O m' := by
  obtain ⟨hm, hb⟩ := id hw
  have hc := hb c
  simp only [ho, Holding.join_apply, Holding.single_same] at hc
  rw [assoc] at hc
  obtain ⟨tch, _⟩ := (T w.mem _ hm hc).2 rp m' s
  have inv' := (triple_step hw T ho).2 rp m' s
  -- a record a store puts in is in a block of `c`
  have tag : ∀ t i r, putIn op i r → Stored m' t i r → ¬ S.Vs.copyable r.g → t = c := by
    intro t i r p st nc
    apply Classical.byContradiction
    intro ne
    obtain ⟨b', hl', et, hr'⟩ := st
    have hv : m'.view t i = some b' := by simp [Mem.view, hl', et]
    rw [tch t ne] at hv
    have hl : w.mem.live i = some b' := by
      unfold Mem.view at hv
      split at hv
      · rename_i b1 h1
        split at hv
        · cases hv; exact h1
        · cases hv
      · cases hv
    cases s with
    | store ty a v b _ hl0 _ hcl =>
      obtain ⟨rfl, rfl⟩ := p
      rw [hl0] at hl; cases hl
      refine nc (hcl _ hr' ?_)
      simp [Block.hit, Block.atRun]
    | _ => exact p
  refine hr.step (putIn op) (step_records s hm).1 ?_
  intro t i r p st nc q
  obtain rfl := tag t i r p st nc
  cases op with
  | store ty a v =>
    obtain ⟨rfl, rfl⟩ := p
    exact alone_root O inv' (o := join (moveOut S (.store ty a v) rp t) (o t))
      (by simp only [Holding.join_apply, Holding.single_same]) (K nc rp) st q
  | _ => exact p.elim

/-- The same for a write through a borrow: a take, and then a store. -/
theorem replace_rooted (O : ∀ t, Owning (S.C t)) {w : World S} (hw : Inv S w)
    (hr : Rooted O w.mem) {c : Nat} {t : S.Vs.Ty} {a : Loc} {v old : S.Vs.V} {X X' o : Holding S.F}
    (W : writes S c t (X c) a v (X' c)) (same : ∀ d, d ≠ c → X' d = X d) (ht : S.Vs.hasTy v t)
    (K : ¬ S.Vs.copyable (S.Vs.ghost v) → (O c).Alone (X' c) a)
    (ho : w.own = join X (join (S.gst (S.Vs.ghost v)) o)) {m' : Mem S.Vs}
    (s : Replace w.mem t a v old m') : Rooted O m' := by
  have inv' := (replace_step hw W same ht ho).2 old m' s
  obtain ⟨hm, hb⟩ := hw
  have hc := hb c
  simp only [ho, Holding.join_apply] at hc
  rw [assoc] at hc
  have inc := (W w.mem _ hm hc).1
  have tch := replace_touches s inc
  obtain ⟨m1, s1, s2⟩ := s
  have r1 := (step_records s1 hm).1
  have r2 := (step_records s2 (s1.wf hm)).1
  refine hr.step (putIn (.store t a v)) (fun t i r st nc => (r2 t i r st nc).imp_right fun st =>
    (r1 t i r st nc).resolve_left id) ?_
  rintro u i r ⟨rfl, rfl⟩ st nc q
  have : u = c := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b, hv⟩ := inc
    obtain ⟨b', hl', et, _⟩ := st
    have hv' : m'.view u a.addr.blk = some b' := by simp [Mem.view, hl', et]
    rw [tch u ne] at hv'
    unfold Mem.view at hv hv'
    split at hv
    · rename_i b1 h1
      simp only [h1] at hv'
      split at hv <;> split at hv' <;> simp_all
    · cases hv
  subst this
  exact alone_root O inv' rfl (K nc) st q

/-- A block with nothing in it swapped for another such block: no stored value
    is new. -/
theorem empty_rooted (O : ∀ t, Owning (S.C t)) {m : Mem S.Vs} (hr : Rooted O m) {k : Nat}
    {b : Block S.Vs} (none : b.recs = []) : Rooted O (m.set k b) := by
  refine hr.step (fun _ _ => False) (fun t i r h _ => .inr ?_) fun _ _ _ p => p.elim
  obtain ⟨b', hl, et, hr'⟩ := h
  by_cases e : i = k
  · subst e
    simp only [Mem.live, Mem.set_blocks, ite_true] at hl
    split at hl
    · cases hl; rw [none] at hr'; cases hr'
    · cases hl
  · exact ⟨b', by simpa [Mem.live, Mem.set_blocks, e] using hl, et, hr'⟩

/-- The same for a block that the program had no part of before. -/
theorem reserve_rooted (O : ∀ t, Owning (S.C t)) {w : World S} (hr : Rooted O w.mem) (d : Adoption.Receipt) : Rooted O (Adoption.reserve w d).mem := by
  refine hr.step (fun _ _ => False) (fun t i r h _ => .inr ?_) fun _ _ _ p => p.elim
  obtain ⟨b, hl, et, hr'⟩ := h
  by_cases e : i = w.mem.next
  · simp [Mem.live, Adoption.reserve, Mem.grow, e, Adoption.hidden] at hl
  · exact ⟨b, by simpa [Mem.live, Adoption.reserve, Mem.grow, e] using hl, et, hr'⟩

/-- The records that a run puts in. -/
def Made {V : Values} (s d : V.Ty) : Loc → List (Option (V.V × V.V)) → Nat → Rec V → Prop
  | _, [], _, _ => False
  | a, none :: xs, i, r => Made s d (a.elem (V.size s) 1) xs i r
  | a, some (_, w) :: xs, i, r =>
    (i = a.addr.blk ∧ r = ⟨a.addr.off, a.cell, d, V.ghost w⟩) ∨
      Made s d (a.elem (V.size s) 1) xs i r

theorem CellSteps.records {c : Nat} {s d : S.Vs.Ty} {a : Loc} {xs} {m m' : Mem S.Vs} (r : CellSteps S c s d a xs m m')
    {t i : Nat} {q : Rec S.Vs} (h : Stored m' t i q) :
    (t = c ∧ Made s d a xs i q) ∨ Stored m t i q := by
  induction r with
  | nil => exact .inr h
  | skip _ ih => exact ih h
  | cell hl ht _ _ ih =>
    obtain ⟨_, lv⟩ := Mem.live_some hl
    rcases ih h with ⟨e, made⟩ | st
    · exact .inl ⟨e, .inr made⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp st with ⟨rfl, e, hr⟩ | ⟨_, st⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .inl ⟨e.symm.trans ht, .inl ⟨rfl, rfl⟩⟩
        · exact .inr ⟨_, hl, e, (List.mem_filter.mp (List.mem_filter.mp hr).1).1⟩
      · exact .inr st

/-- `corp.convert`, whole: the books of every Corp hold, no raw byte
    changes, and no value that may not be lost is out of reach. -/
theorem convert_rooted (O : ∀ t, Owning (S.C t)) {w : World S} (hw : Inv S w)
    (hr : Rooted O w.mem) {c : Nat} {s d : S.Vs.Ty} {a : Loc} {xs} {x y : S.F.S c} {o : Holding S.F}
    (ho : w.own = join (Holding.single c x) o) (R : Relabels S c s d a xs x y)
    (K : ∀ i r, Made s d a xs i r → ¬ S.Vs.copyable r.g → (O c).Alone y (r.loc i)) :
    ∃ m', CellSteps S c s d a xs w.mem m' ∧ m'.raw = w.mem.raw ∧
      Inv S ⟨m', join (Holding.single c y) o⟩ ∧ Rooted O m' := by
  obtain ⟨m', run, raw, inv⟩ := convert_step hw ho R
  refine ⟨m', run, raw, inv, hr.step (fun i r => Made s d a xs i r ∧ Stored m' c i r) ?_ ?_⟩
  · intro t i r st _
    rcases run.records st with ⟨rfl, made⟩ | st
    · exact .inl ⟨made, st⟩
    · exact .inr st
  · rintro t i r ⟨made, st⟩ _ nc q
    exact alone_root O inv (o := o c)
      (by simp only [Holding.join_apply, Holding.single_same]) (K i r made nc) st q

/-- What a program does: runs whose stores leave a claim that is alone, writes
    through borrows that do, and blocks of an allocator that a Corp adopts and
    releases again. -/
inductive Runs (O : ∀ t, Owning (S.C t)) : World S → World S → Prop
  | refl w : Runs O w w
  | run {w w' w'' : World S} : Runs O w w' → Run S (Keeps O) w' w'' → Runs O w w''
  | replace {w w' : World S} (c : Nat) (t : S.Vs.Ty) (a : Loc) (v old : S.Vs.V)
      (X X' o : Holding S.F) (m' : Mem S.Vs) :
      Runs O w w' → writes S c t (X c) a v (X' c) → (∀ d, d ≠ c → X' d = X d) →
      S.Vs.hasTy v t → (¬ S.Vs.copyable (S.Vs.ghost v) → (O c).Alone (X' c) a) →
      w'.own = join X (join (S.gst (S.Vs.ghost v)) o) → Replace w'.mem t a v old m' →
      Runs O w ⟨m', join X' (join (S.gst (S.Vs.ghost old)) o)⟩
  | reserve {w w' : World S} (d : Adoption.Receipt) :
      Runs O w w' → d.base = w'.mem.next → Runs O w (Adoption.reserve w' d)
  | adopt {w w' : World S} (d : Adoption.Receipt) (c : Nat) :
      Runs O w w' → w'.mem.blocks d.base = some (Adoption.hidden S.Vs d) →
      Runs O w (Adoption.adopt w' d c)
  | release {w w' : World S} (d : Adoption.Receipt) (c : Nat) (rest : Holding S.F) :
      Runs O w w' → Adoption.Clean S d c → w'.own = join rest (Adoption.stake S d c) →
      Runs O w (Adoption.release w' d rest)
  | convert {w w' : World S} {c : Nat} {s d : S.Vs.Ty} {a : Loc} {xs} {x y : S.F.S c}
      {o : Holding S.F} {m' : Mem S.Vs} :
      Runs O w w' → w'.own = join (Holding.single c x) o → Relabels S c s d a xs x y →
      (∀ i r, Made s d a xs i r → ¬ S.Vs.copyable r.g → (O c).Alone y (r.loc i)) →
      CellSteps S c s d a xs w'.mem m' → Runs O w ⟨m', join (Holding.single c y) o⟩

theorem run_rooted (O : ∀ t, Owning (S.C t)) {w0 w : World S} (h0 : Inv S w0)
    (r0 : Rooted O w0.mem) (run : Run S (Keeps O) w0 w) : Rooted O w.mem := by
  induction run with
  | refl => exact r0
  | op c x op y o r m' run T K ho s ih => exact op_rooted O (adequacy h0 run) ih T K ho s
  | birth c n al r m' run s ih =>
    exact ih.step (putIn _) (step_records s (adequacy h0 run).1).1 fun _ _ _ p => p.elim
  | retire c i n al o r m' run _ _ s ih =>
    exact ih.step (putIn _) (step_records s (adequacy h0 run).1).1 fun _ _ _ p => p.elim
  | exchange _ _ _ _ _ _ _ ih => exact ih

/-- A program keeps every Corp's books, and stored values out of circles. -/
theorem Runs.keep {O : ∀ t, Owning (S.C t)} {w0 w : World S} (h0 : Inv S w0)
    (r0 : Rooted O w0.mem) (run : Runs O w0 w) : Inv S w ∧ Rooted O w.mem := by
  induction run with
  | refl => exact ⟨h0, r0⟩
  | run _ more ih => exact ⟨adequacy ih.1 more, run_rooted O ih.1 ih.2 more⟩
  | replace c t a v old X X' o m' _ W same ht K ho s ih =>
    exact ⟨(replace_step ih.1 W same ht ho).2 old m' s, replace_rooted O ih.1 ih.2 W same ht K ho s⟩
  | reserve d _ id ih => exact ⟨(Adoption.reserve_ok ih.1 id).1, reserve_rooted O ih.2 d⟩
  | adopt d c _ at_i ih => exact ⟨Adoption.adopt_ok ih.1 at_i, empty_rooted O ih.2 rfl⟩
  | release d c rest _ clean whole ih =>
    exact ⟨(Adoption.release_ok ih.1 clean whole).1, empty_rooted O ih.2 rfl⟩
  | convert _ ho R K run ih =>
    obtain ⟨_, run', _, inv, rooted⟩ := convert_rooted O ih.1 ih.2 ho R K
    cases run.det run'
    exact ⟨inv, rooted⟩

/-- The program holds a part of the claim to the stored value, or a stored
    value does that the program can get to in the same way. -/
inductive LedTo (O : ∀ t, Owning (S.C t)) (w : World S) : Nat × Rec S.Vs → Prop
  | own {t : Nat} {q : Nat × Rec S.Vs} :
      Stored w.mem t q.1 q.2 → (O t).owns (w.own t) (q.2.loc q.1) → LedTo O w q
  | inside {p q : Nat × Rec S.Vs} : Holds O w.mem p q → LedTo O w p → LedTo O w q

/-- A stored value that may not be lost is owned by the program or by another
    stored value. -/
theorem owner (O : ∀ t, Owning (S.C t)) {w : World S} (hw : Inv S w) {t i : Nat} {r : Rec S.Vs}
    (s : Stored w.mem t i r) (nc : ¬ S.Vs.copyable r.g) :
    (O t).owns (w.own t) (r.loc i) ∨ ∃ p, Holds O w.mem p (i, r) := by
  obtain ⟨hm, hb⟩ := hw
  have ok := (S.C t).books_valid _ _ (hb t)
  have o : (O t).owns (join (w.own t) (recTotal S w.mem t)) (r.loc i) := by
    obtain ⟨b, hl, e, hr⟩ := s
    exact (O t).owns_stored _ _ i b r (hb t) (by simp [Mem.view, hl, e]) hr nc
  rcases ((O t).owns_join _ _ _ ok).mp o with h | h
  · exact .inl h
  · obtain ⟨u, j, r', s', o'⟩ := (total_owns O hm (valid_right _ _ ok)).mp h
    exact .inr ⟨(j, r'), t, u, s', s, o'⟩

/-- The program can get to every stored value that may not be lost. -/
theorem led_to (O : ∀ t, Owning (S.C t)) {w0 w : World S} (h0 : Inv S w0) (r0 : Rooted O w0.mem)
    (run : Runs O w0 w) {t i : Nat} {r : Rec S.Vs} (s : Stored w.mem t i r)
    (nc : ¬ S.Vs.copyable r.g) : LedTo O w (i, r) := by
  obtain ⟨hw, hr⟩ := run.keep h0 r0
  suffices ∀ q : Nat × Rec S.Vs, ∀ t, Stored w.mem t q.1 q.2 → ¬ S.Vs.copyable q.2.g →
      LedTo O w q from this _ _ s nc
  intro q
  induction hr.apply q with
  | intro q _ ih =>
    intro t s nc
    rcases owner O hw s nc with h | ⟨p, hp⟩
    · exact .own s h
    · obtain ⟨_, u, sp, _, _⟩ := id hp
      exact .inside hp (ih p hp u sp hp.not_copyable)

theorem rooted_empty (O : ∀ t, Owning (S.C t)) : Rooted O (Mem.empty : Mem S.Vs) :=
  ⟨fun q => ⟨q, fun _ ⟨_, _, ⟨_, h, _⟩, _⟩ => by simp [Mem.live, Mem.empty] at h⟩⟩

/-- A program that starts with nothing and ends with nothing in its hands has
    left no value in memory that may not be lost. -/
theorem nothing_lost (O : ∀ t, Owning (S.C t)) {m : Mem S.Vs}
    (run : Runs O ⟨Mem.empty, empty⟩ ⟨m, empty⟩) {t i : Nat} {r : Rec S.Vs}
    (s : Stored m t i r) : S.Vs.copyable r.g := by
  refine Classical.byContradiction fun nc => ?_
  have led := led_to O Inv.initial (rooted_empty O) run s nc
  generalize (i, r) = q at led
  induction led with
  | own _ h => exact (O _).owns_empty _ h
  | inside _ _ ih => exact ih

/-! ### The Heap's answer -/

namespace ByteHeap
variable {V : Values} (R : Nat → Type _) [∀ i, Charter (R i)]

/-- A Heap claim owns the cells it has any part of. -/
noncomputable def owning : Owning (corp V R) where
  owns x l := Stake.cell (V := V) x l ≠ .none
  owns_empty _ h := h rfl
  owns_join x y l _ := by
    show CellPart.join (Stake.cell (V := V) x l) (Stake.cell (V := V) y l) ≠ .none ↔ _
    cases Stake.cell (V := V) x l <;> cases Stake.cell (V := V) y l <;>
      simp only [CellPart.join] <;> try simp
    split <;> simp
  owns_stored v x i b r h hb hr _ := by
    obtain ⟨t, u, e⟩ := claimed h.1 h.2 (l := r.loc i) hb hr rfl
    intro n; rw [e] at n; cases n

/-- The whole claim to a cell is alone there, so a store through it may put in
    any value. -/
theorem whole_alone {y : Stake V} {l : Loc} {t : V.Ty} {s : Option V.V}
    (e : y.cell l = .part t .one s) : (owning (V := V) R).Alone y l := by
  intro rest ok h
  have part : (join (y.cell l) (Stake.cell (V := V) rest l)).valid := ok.2.2 l
  rw [e] at part
  exact h (cell_whole part)

end ByteHeap

end Proverb.Machine

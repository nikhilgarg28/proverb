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

/-- What claims say about the values they own: each claim to a place names
    kinds of values, and what lies there is of one of them. The kinds are the
    program's to choose. A kind may be a type, or a type with a level. -/
structure Kinds (O : ∀ t, Owning (S.C t)) where
  K : Type _
  fits : S.Vs.Ty → S.Vs.G → K → Prop
  says : (t : Nat) → S.F.S t → Loc → K → Prop
  /-- What a claim says of a value that may not be lost is true. -/
  says_true : ∀ t v y z i b r, (S.C t).books v (join y z) → (O t).owns y (r.loc i) →
    v i = some b → (b.recs.map Rec.key).Nodup → r ∈ b.recs → ¬ S.Vs.copyable r.g →
    ∃ k, says t y (r.loc i) k ∧ fits r.ty r.g k

/-- A value of kind `k` may own a place where a value of kind `k'` lies. -/
def Kinds.May {O : ∀ t, Owning (S.C t)} (N : Kinds O) (k k' : N.K) : Prop :=
  ∃ v ty t l, S.Vs.hasTy v ty ∧ N.fits ty (S.Vs.ghost v) k ∧
    (O t).owns (S.gst (S.Vs.ghost v) t) l ∧ N.says t (S.gst (S.Vs.ghost v) t) l k'

/-- Whoever else may own a part of `l` takes what lies there for a kind of
    value that never leads back to a value of its own kind. -/
def Kinds.Apart {O : ∀ t, Owning (S.C t)} (N : Kinds O) (c : Nat) (y : S.F.S c) (l : Loc)
    (ty : S.Vs.Ty) (g : S.Vs.G) : Prop :=
  ∀ rest k, valid (join y rest) → (O c).owns rest l → N.says c rest l k → N.fits ty g k →
    ¬ Relation.TransGen N.May k k

/-- Where nobody else owns a part, there is nothing to ask of the value. -/
theorem Owning.Alone.apart {O : ∀ t, Owning (S.C t)} (N : Kinds O) {c : Nat} {y : S.F.S c}
    {l : Loc} (h : (O c).Alone y l) (ty : S.Vs.Ty) (g : S.Vs.G) : N.Apart c y l ty g :=
  fun rest _ ok o _ _ => absurd o (h rest ok)

/-- What a store of a value that may not be lost asks besides the Corp's
    triple. -/
def Keeps {O : ∀ t, Owning (S.C t)} (N : Kinds O) (c : Nat) (op : Op S.Vs)
    (y : Reply S.Vs → S.F.S c) : Prop :=
  match op with
  | .store ty a v => ¬ S.Vs.copyable (S.Vs.ghost v) → ∀ r, N.Apart c (y r) a ty (S.Vs.ghost v)
  | _ => True

/-- The record `r` of block `i` is in `m`, in a block of Corp `t`. -/
def Stored (m : Mem S.Vs) (t i : Nat) (r : Rec S.Vs) : Prop :=
  ∃ b, m.live i = some b ∧ b.tag = t ∧ r ∈ b.recs

/-- The stored value `p` holds a part of the claim to the stored value `q`. -/
def Holds (O : ∀ t, Owning (S.C t)) (m : Mem S.Vs) (p q : Nat × Rec S.Vs) : Prop :=
  ∃ t u, Stored m u p.1 p.2 ∧ Stored m t q.1 q.2 ∧ (O t).owns (S.gst p.2.g t) (q.2.loc q.1)

/-- Stored values hold parts of each other's claims in no circle, and each
    that may not be lost is a value of its type. -/
structure Rooted (O : ∀ t, Owning (S.C t)) (m : Mem S.Vs) : Prop where
  wf : WellFounded (Holds O m)
  real : ∀ t i r, Stored m t i r → ¬ S.Vs.copyable r.g →
    ∃ v, S.Vs.hasTy v r.ty ∧ S.Vs.ghost v = r.g

/-- A value that holds a claim may not be copied. -/
theorem Holds.not_copyable {O : ∀ t, Owning (S.C t)} {m : Mem S.Vs} {p q : Nat × Rec S.Vs}
    (h : Holds O m p q) : ¬ S.Vs.copyable p.2.g := fun c => by
  obtain ⟨t, _, _, _, o⟩ := h
  rw [S.gst_copy _ c] at o; exact (O t).owns_empty _ o

/-- `Rooted` is kept where no value is new that may not be lost. -/
theorem Rooted.step {O : ∀ t, Owning (S.C t)} {m m' : Mem S.Vs} (h : Rooted O m)
    (here : ∀ t i r, Stored m' t i r → ¬ S.Vs.copyable r.g → Stored m t i r) : Rooted O m' := by
  have keep : ∀ q, ¬ S.Vs.copyable q.2.g → Acc (Holds O m') q := by
    intro q
    induction h.wf.apply q with
    | intro q _ ih =>
      refine fun nc => ⟨q, fun p hp => ?_⟩
      have np := hp.not_copyable
      obtain ⟨t, u, sp, sq, o⟩ := id hp
      exact ih p ⟨t, u, here _ _ _ sp np, here _ _ _ sq nc, o⟩ np
  exact ⟨⟨fun q => ⟨q, fun p hp => keep p hp.not_copyable⟩⟩,
    fun t i r st nc => h.real t i r (here _ _ _ st nc) nc⟩

/-- `Rooted` is kept where one value is new, if no way leads from it back to
    it. -/
theorem Rooted.put {O : ∀ t, Owning (S.C t)} {m m' : Mem S.Vs} (h : Rooted O m)
    (n : Nat × Rec S.Vs)
    (here : ∀ t i r, Stored m' t i r → ¬ S.Vs.copyable r.g → (i, r) = n ∨ Stored m t i r)
    (real : ∃ v, S.Vs.hasTy v n.2.ty ∧ S.Vs.ghost v = n.2.g)
    (open' : ¬ Relation.TransGen (Holds O m') n n) : Rooted O m' := by
  -- what `n` does not lead to has the owners it had before
  have apart : ∀ q, ¬ S.Vs.copyable q.2.g → q ≠ n → ¬ Relation.TransGen (Holds O m') n q →
      Acc (Holds O m') q := by
    intro q
    induction h.wf.apply q with
    | intro q _ ih =>
      refine fun nc ne no => ⟨q, fun p hp => ?_⟩
      have np := hp.not_copyable
      have pn : p ≠ n := fun e => no (.single (e ▸ hp))
      obtain ⟨t, u, sp, sq, o⟩ := id hp
      exact ih p ⟨t, u, (here _ _ _ sp np).resolve_left pn, (here _ _ _ sq nc).resolve_left ne, o⟩
        np pn fun w => no (.tail w hp)
  have root : Acc (Holds O m') n := ⟨n, fun p hp => apart p hp.not_copyable
    (fun e => open' (.single (e ▸ hp))) fun w => open' (.tail w hp)⟩
  have keep : ∀ q, ¬ S.Vs.copyable q.2.g → Acc (Holds O m') q := by
    intro q
    induction h.wf.apply q with
    | intro q _ ih =>
      intro nc
      by_cases e : q = n
      · exact e ▸ root
      refine ⟨q, fun p hp => ?_⟩
      have np := hp.not_copyable
      by_cases pn : p = n
      · exact pn ▸ root
      obtain ⟨t, u, sp, sq, o⟩ := id hp
      exact ih p ⟨t, u, (here _ _ _ sp np).resolve_left pn, (here _ _ _ sq nc).resolve_left e, o⟩ np
  refine ⟨⟨fun q => ⟨q, fun p hp => keep p hp.not_copyable⟩⟩, fun t i r st nc => ?_⟩
  rcases here _ _ _ st nc with e | st
  · subst e; exact real
  · exact h.real t i r st nc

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

/-- Everything that is out, with one stored value's claim pulled out. -/
theorem stored_part {m : Mem S.Vs} (hm : m.wf) {u i : Nat} {r : Rec S.Vs} (st : Stored m u i r)
    (t : Nat) : ∃ z, recTotal S m t = join (S.gst r.g t) z := by
  obtain ⟨b, hl, _, hr⟩ := st
  obtain ⟨E, e, _⟩ := recTotal_split (S := S) hm (Mem.live_some hl).1 t
  obtain ⟨l1, l2, el⟩ := List.append_of_mem hr
  refine ⟨join (join (big l1 fun r => S.gst r.g t) (big l2 fun r => S.gst r.g t)) E, ?_⟩
  rw [e]; unfold blockRec
  rw [el, big_append, big_cons]; ac_rfl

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

/-- What a stored value's claim says of a stored value that it owns. -/
theorem Holds.kind {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w : World S} (hw : Inv S w)
    {p q : Nat × Rec S.Vs} (h : Holds O w.mem p q) (nq : ¬ S.Vs.copyable q.2.g) :
    ∃ t k, Stored w.mem t q.1 q.2 ∧ (O t).owns (S.gst p.2.g t) (q.2.loc q.1) ∧
      N.says t (S.gst p.2.g t) (q.2.loc q.1) k ∧ N.fits q.2.ty q.2.g k := by
  obtain ⟨t, u, sp, sq, o⟩ := h
  obtain ⟨z, e⟩ := stored_part hw.1 sp t
  have hb := hw.2 t
  rw [e, show join (w.own t) (join (S.gst p.2.g t) z) = join (S.gst p.2.g t) (join (w.own t) z) by
    ac_rfl] at hb
  obtain ⟨b, hl, et, hr⟩ := id sq
  obtain ⟨k, h1, h2⟩ := N.says_true t _ _ _ q.1 b q.2 hb o (by simp [Mem.view, hl, et])
    (hw.1.2 _ _ (Mem.live_some hl).1).1 hr nq
  exact ⟨t, k, sq, o, h1, h2⟩

/-- Going from a stored value to one that it owns, and on, goes from kinds to
    kinds that they may lead to. -/
theorem kinds_along {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w : World S} (hw : Inv S w)
    (real : ∀ t i r, Stored w.mem t i r → ¬ S.Vs.copyable r.g →
      ∃ v, S.Vs.hasTy v r.ty ∧ S.Vs.ghost v = r.g)
    {n q : Nat × Rec S.Vs} (path : Relation.TransGen (Holds O w.mem) n q)
    (nq : ¬ S.Vs.copyable q.2.g) {k : N.K} (fk : N.fits n.2.ty n.2.g k) :
    ∃ t p k', Holds O w.mem p q ∧ Stored w.mem t q.1 q.2 ∧
      (O t).owns (S.gst p.2.g t) (q.2.loc q.1) ∧ N.says t (S.gst p.2.g t) (q.2.loc q.1) k' ∧
      N.fits q.2.ty q.2.g k' ∧ Relation.TransGen N.May k k' := by
  have may : ∀ {p q : Nat × Rec S.Vs} {t k k'}, Holds O w.mem p q → N.fits p.2.ty p.2.g k →
      (O t).owns (S.gst p.2.g t) (q.2.loc q.1) → N.says t (S.gst p.2.g t) (q.2.loc q.1) k' →
      N.May k k' := by
    intro p q t k k' h f o s
    obtain ⟨_, u, sp, _, _⟩ := id h
    obtain ⟨v, ty, e⟩ := real _ _ _ sp h.not_copyable
    exact ⟨v, p.2.ty, t, q.2.loc q.1, ty, e ▸ f, e ▸ o, e ▸ s⟩
  induction path with
  | single h =>
    obtain ⟨t, k', sq, o, s, f⟩ := h.kind N hw nq
    exact ⟨t, _, k', h, sq, o, s, f, .single (may h fk o s)⟩
  | tail _ h ih =>
    obtain ⟨_, _, k1, _, _, _, _, f1, m1⟩ := ih h.not_copyable
    obtain ⟨t, k', sq, o, s, f⟩ := h.kind N hw nq
    exact ⟨t, _, k', h, sq, o, s, f, .tail m1 (may h f1 o s)⟩

/-- So a value put where the others' claims are apart from it is in no
    circle: the last claim on the way back would be one of theirs. -/
theorem apart_open {O : ∀ t, Owning (S.C t)} (N : Kinds O) {m : Mem S.Vs} {own : Holding S.F}
    (hw : Inv S ⟨m, own⟩)
    (real : ∀ t i r, Stored m t i r → ¬ S.Vs.copyable r.g →
      ∃ v, S.Vs.hasTy v r.ty ∧ S.Vs.ghost v = r.g)
    {c i : Nat} {r : Rec S.Vs} {y o : S.F.S c} (e : own c = join y o)
    (al : N.Apart c y (r.loc i) r.ty r.g) (st : Stored m c i r) (nc : ¬ S.Vs.copyable r.g) :
    ¬ Relation.TransGen (Holds O m) (i, r) (i, r) := by
  intro circle
  -- the kind that the last claim on the way names
  have last : ∃ p, Relation.TransGen (Holds O m) (i, r) (i, r) ∧ Holds O m p (i, r) ∧
      (p = (i, r) ∨ Relation.TransGen (Holds O m) (i, r) p) := by
    cases circle with
    | single h => exact ⟨_, .single h, h, .inl rfl⟩
    | tail w h => exact ⟨_, .tail w h, h, .inr w⟩
  obtain ⟨p, _, hp, way⟩ := last
  obtain ⟨t, k, sq, ow, sy, f⟩ := hp.kind N hw nc
  have : t = c := by
    obtain ⟨b, h1, e1, _⟩ := st; obtain ⟨b', h2, e2, _⟩ := sq
    rw [h1] at h2; cases h2; exact e2.symm.trans e1
  subst this
  obtain ⟨_, u, sp, _, _⟩ := id hp
  have ok := (S.C t).books_valid _ _ (hw.2 t)
  obtain ⟨z, ez⟩ := stored_part hw.1 sp t
  simp only [e, ez] at ok
  rw [show join (join y o) (join (S.gst p.2.g t) z) = join (join y (S.gst p.2.g t)) (join o z) by
    ac_rfl] at ok
  refine al _ k (valid_part _ _ ok) ow sy f ?_
  obtain ⟨v, ty, eg⟩ := real _ _ _ sp hp.not_copyable
  have step : ∀ {k1}, N.fits p.2.ty p.2.g k1 → N.May k1 k := fun f1 =>
    ⟨v, p.2.ty, t, r.loc i, ty, eg ▸ f1, eg ▸ ow, eg ▸ sy⟩
  rcases way with rfl | way
  · exact .single (step f)
  · obtain ⟨_, _, k1, _, _, _, _, f1, m1⟩ := kinds_along N hw real way hp.not_copyable f
    exact .tail m1 (step f1)

theorem op_rooted {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w : World S} (hw : Inv S w) (hr : Rooted O w.mem)
    {c : Nat} {x : S.F.S c} {op : Op S.Vs} {y : Reply S.Vs → S.F.S c} {o : Holding S.F}
    (T : Triple S c x op y) (K : Keeps N c op y)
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
  have here := (step_records s hm).1
  cases op with
  | store ty a v =>
    by_cases nc : S.Vs.copyable (S.Vs.ghost v)
    · exact hr.step fun t i r st nr => (here t i r st nr).resolve_left (by
        rintro ⟨_, rfl⟩; exact nr nc)
    have typed : S.Vs.hasTy v ty := by cases s; assumption
    have real : ∀ t i r, Stored m' t i r → ¬ S.Vs.copyable r.g →
        ∃ v, S.Vs.hasTy v r.ty ∧ S.Vs.ghost v = r.g := by
      intro t i r st nr
      rcases here t i r st nr with ⟨_, rfl⟩ | st
      · exact ⟨v, typed, rfl⟩
      · exact hr.real t i r st nr
    refine hr.put (a.addr.blk, ⟨a.addr.off, a.cell, ty, S.Vs.ghost v⟩)
      (fun t i r st nr => (here t i r st nr).imp_left fun ⟨e, e'⟩ => by rw [e, e'])
      ⟨v, typed, rfl⟩ ?_
    intro circle
    have st : ∃ t, Stored m' t a.addr.blk ⟨a.addr.off, a.cell, ty, S.Vs.ghost v⟩ := by
      cases circle with
      | single h => obtain ⟨t, _, _, sq, _⟩ := h; exact ⟨t, sq⟩
      | tail _ h => obtain ⟨t, _, _, sq, _⟩ := h; exact ⟨t, sq⟩
    obtain ⟨t, st⟩ := st
    obtain rfl := tag t _ _ ⟨rfl, rfl⟩ st nc
    exact apart_open N inv' real (o := join (moveOut S (.store ty a v) rp t) (o t))
      (by simp only [Holding.join_apply, Holding.single_same]) (K nc rp) st nc circle
  | _ => exact hr.step fun t i r st nr => (here t i r st nr).resolve_left id

/-- The same for a write through a borrow: a take, and then a store. -/
theorem replace_rooted {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w : World S} (hw : Inv S w)
    (hr : Rooted O w.mem) {c : Nat} {t : S.Vs.Ty} {a : Loc} {v old : S.Vs.V} {X X' o : Holding S.F}
    (W : writes S c t (X c) a v (X' c)) (same : ∀ d, d ≠ c → X' d = X d) (ht : S.Vs.hasTy v t)
    (K : ¬ S.Vs.copyable (S.Vs.ghost v) → N.Apart c (X' c) a t (S.Vs.ghost v))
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
  have here : ∀ u i r, Stored m' u i r → ¬ S.Vs.copyable r.g →
      putIn (.store t a v) i r ∨ Stored w.mem u i r := fun u i r st nc =>
    (r2 u i r st nc).imp_right fun st => (r1 u i r st nc).resolve_left id
  by_cases nc : S.Vs.copyable (S.Vs.ghost v)
  · exact hr.step fun u i r st nr => (here u i r st nr).resolve_left (by
      rintro ⟨_, rfl⟩; exact nr nc)
  have real : ∀ u i r, Stored m' u i r → ¬ S.Vs.copyable r.g →
      ∃ v, S.Vs.hasTy v r.ty ∧ S.Vs.ghost v = r.g := by
    intro u i r st nr
    rcases here u i r st nr with ⟨_, rfl⟩ | st
    · exact ⟨v, ht, rfl⟩
    · exact hr.real u i r st nr
  refine hr.put (a.addr.blk, ⟨a.addr.off, a.cell, t, S.Vs.ghost v⟩)
    (fun u i r st nr => (here u i r st nr).imp_left fun ⟨e, e'⟩ => by rw [e, e'])
    ⟨v, ht, rfl⟩ ?_
  intro circle
  have st : ∃ u, Stored m' u a.addr.blk ⟨a.addr.off, a.cell, t, S.Vs.ghost v⟩ := by
    cases circle with
    | single h => obtain ⟨u, _, _, sq, _⟩ := h; exact ⟨u, sq⟩
    | tail _ h => obtain ⟨u, _, _, sq, _⟩ := h; exact ⟨u, sq⟩
  obtain ⟨u, st⟩ := st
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
  exact apart_open N inv' real rfl (K nc) st nc circle

/-- A block with nothing in it swapped for another such block: no stored value
    is new. -/
theorem empty_rooted (O : ∀ t, Owning (S.C t)) {m : Mem S.Vs} (hr : Rooted O m) {k : Nat}
    {b : Block S.Vs} (none : b.recs = []) : Rooted O (m.set k b) := by
  refine hr.step fun t i r h _ => ?_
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
  refine hr.step fun t i r h _ => ?_
  obtain ⟨b, hl, et, hr'⟩ := h
  by_cases e : i = w.mem.next
  · simp [Mem.live, Adoption.reserve, Mem.grow, e, Adoption.hidden] at hl
  · exact ⟨b, by simpa [Mem.live, Adoption.reserve, Mem.grow, e] using hl, et, hr'⟩

/-- What a program does: runs whose stores leave a claim that is alone, writes
    through borrows that do, and blocks of an allocator that a Corp adopts and
    releases again. -/
inductive Runs {O : ∀ t, Owning (S.C t)} (N : Kinds O) : World S → World S → Prop
  | refl w : Runs N w w
  | run {w w' w'' : World S} : Runs N w w' → Run S (Keeps N) w' w'' → Runs N w w''
  | replace {w w' : World S} (c : Nat) (t : S.Vs.Ty) (a : Loc) (v old : S.Vs.V)
      (X X' o : Holding S.F) (m' : Mem S.Vs) :
      Runs N w w' → writes S c t (X c) a v (X' c) → (∀ d, d ≠ c → X' d = X d) →
      S.Vs.hasTy v t → (¬ S.Vs.copyable (S.Vs.ghost v) → N.Apart c (X' c) a t (S.Vs.ghost v)) →
      w'.own = join X (join (S.gst (S.Vs.ghost v)) o) → Replace w'.mem t a v old m' →
      Runs N w ⟨m', join X' (join (S.gst (S.Vs.ghost old)) o)⟩
  | reserve {w w' : World S} (d : Adoption.Receipt) :
      Runs N w w' → d.base = w'.mem.next → Runs N w (Adoption.reserve w' d)
  | adopt {w w' : World S} (d : Adoption.Receipt) (c : Nat) :
      Runs N w w' → w'.mem.blocks d.base = some (Adoption.hidden S.Vs d) →
      Runs N w (Adoption.adopt w' d c)
  | release {w w' : World S} (d : Adoption.Receipt) (c : Nat) (rest : Holding S.F) :
      Runs N w w' → Adoption.Clean S d c → w'.own = join rest (Adoption.stake S d c) →
      Runs N w (Adoption.release w' d rest)

theorem run_rooted {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w0 w : World S} (h0 : Inv S w0)
    (r0 : Rooted O w0.mem) (run : Run S (Keeps N) w0 w) : Rooted O w.mem := by
  induction run with
  | refl => exact r0
  | op c x op y o r m' run T K ho s ih => exact op_rooted N (adequacy h0 run) ih T K ho s
  | birth c n al r m' run s ih =>
    exact ih.step fun t i r st nc =>
      ((step_records s (adequacy h0 run).1).1 t i r st nc).resolve_left id
  | retire c i n al o r m' run _ _ s ih =>
    exact ih.step fun t i r st nc =>
      ((step_records s (adequacy h0 run).1).1 t i r st nc).resolve_left id
  | exchange _ _ _ _ _ _ _ ih => exact ih

/-- A program keeps every Corp's books, and stored values out of circles. -/
theorem Runs.keep {O : ∀ t, Owning (S.C t)} {N : Kinds O} {w0 w : World S} (h0 : Inv S w0)
    (r0 : Rooted O w0.mem) (run : Runs N w0 w) : Inv S w ∧ Rooted O w.mem := by
  induction run with
  | refl => exact ⟨h0, r0⟩
  | run _ more ih => exact ⟨adequacy ih.1 more, run_rooted N ih.1 ih.2 more⟩
  | replace c t a v old X X' o m' _ W same ht K ho s ih =>
    exact ⟨(replace_step ih.1 W same ht ho).2 old m' s, replace_rooted N ih.1 ih.2 W same ht K ho s⟩
  | reserve d _ id ih => exact ⟨(Adoption.reserve_ok ih.1 id).1, reserve_rooted O ih.2 d⟩
  | adopt d c _ at_i ih => exact ⟨Adoption.adopt_ok ih.1 at_i, empty_rooted O ih.2 rfl⟩
  | release d c rest _ clean whole ih =>
    exact ⟨(Adoption.release_ok ih.1 clean whole).1, empty_rooted O ih.2 rfl⟩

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
theorem led_to {O : ∀ t, Owning (S.C t)} (N : Kinds O) {w0 w : World S} (h0 : Inv S w0) (r0 : Rooted O w0.mem)
    (run : Runs N w0 w) {t i : Nat} {r : Rec S.Vs} (s : Stored w.mem t i r)
    (nc : ¬ S.Vs.copyable r.g) : LedTo O w (i, r) := by
  obtain ⟨hw, hr⟩ := run.keep h0 r0
  suffices ∀ q : Nat × Rec S.Vs, ∀ t, Stored w.mem t q.1 q.2 → ¬ S.Vs.copyable q.2.g →
      LedTo O w q from this _ _ s nc
  intro q
  induction hr.wf.apply q with
  | intro q _ ih =>
    intro t s nc
    rcases owner O hw s nc with h | ⟨p, hp⟩
    · exact .own s h
    · obtain ⟨_, u, sp, _, _⟩ := id hp
      exact .inside hp (ih p hp u sp hp.not_copyable)

theorem rooted_empty (O : ∀ t, Owning (S.C t)) : Rooted O (Mem.empty : Mem S.Vs) :=
  ⟨⟨fun q => ⟨q, fun _ ⟨_, _, ⟨_, h, _⟩, _⟩ => by simp [Mem.live, Mem.empty] at h⟩⟩,
    fun _ _ _ ⟨_, h, _⟩ => by simp [Mem.live, Mem.empty] at h⟩

/-- A program that starts with nothing and ends with nothing in its hands has
    left no value in memory that may not be lost. -/
theorem nothing_lost {O : ∀ t, Owning (S.C t)} (N : Kinds O) {m : Mem S.Vs}
    (run : Runs N ⟨Mem.empty, empty⟩ ⟨m, empty⟩) {t i : Nat} {r : Rec S.Vs}
    (s : Stored m t i r) : S.Vs.copyable r.g := by
  refine Classical.byContradiction fun nc => ?_
  have led := led_to N Inv.initial (rooted_empty O) run s nc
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

/-- A Heap claim to a cell names the type of what lies in it. So what a
    value's claims lead to can be read off its type. -/
theorem claim_names {v : View V} {y z : Stake V} {i : Nat} {b : Block V} {r : Rec V}
    (h : books v (join y z)) (all : Accounted v (join y z)) (own : y.cell (r.loc i) ≠ .none)
    (hb : v i = some b) (nd : (b.recs.map Rec.key).Nodup) (hr : r ∈ b.recs) :
    ∃ f s, y.cell (r.loc i) = .part r.ty f s := by
  obtain ⟨t, u, e⟩ := claimed h all (l := r.loc i) hb hr rfl
  obtain ⟨b', hb', _, ok⟩ := h.cell _ _ _ _ e
  obtain rfl : b = b' := by
    have : v i = some b' := hb'
    rw [hb] at this; exact Option.some.inj this
  have ty : r.ty = t := by
    have ok : b.observe t (r.loc i) = some u := ok
    unfold Block.observe at ok
    by_cases ft : fits b t (r.loc i).addr.off
    · rw [ite_eq_left ft] at ok
      cases hf : b.find (r.loc i).addr.off (r.loc i).cell with
      | none => simp only [hf] at ok; cases ok
      | some r' =>
        have : r ∈ b.recs.filter (Block.isAt (r.loc i).addr.off (r.loc i).cell) :=
          List.mem_filter.mpr ⟨hr, by simp [Block.isAt, Rec.loc]⟩
        rw [filter_isAt nd hf] at this
        cases List.mem_singleton.mp this
        simp only [hf] at ok
        split at ok
        · assumption
        · cases ok
    · rw [ite_eq_right ft] at ok; cases ok
  have part := (drop h).ok.2.2 (r.loc i)
  cases ey : y.cell (r.loc i) with
  | none => exact absurd ey own
  | bad => rw [ey] at part; exact part.elim
  | part t' f s =>
    obtain ⟨g, hg⟩ := cell_part (b := z.cell (r.loc i)) (h.ok.2.2 (r.loc i)) ey
    have : CellPart.part t .one (some u) = .part t' g s := e.symm.trans hg
    cases this
    exact ⟨f, _, by rw [ty]⟩

end ByteHeap

end Proverb.Machine

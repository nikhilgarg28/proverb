/-
Corps (RFC 0082 `corp.trait`): the books each Corp keeps of its own
blocks, the global invariant over every Corp at once, and adequacy: a
program whose every memory operation is justified by one Corp's `Triple`,
and whose births and retires follow the environment's contracts, never
faults and keeps every Corp's books.

Holdings. The program owns some stakes (`World.own`: its locals and the
fields of the values it owns); the rest are in memory's ghost records,
counted once there (`recTotal`). A `store` moves the stored value's
holdings from the program into the record; a `take` moves them back.
-/
import Proverb.Machine.Charter
import Proverb.Machine.Mem

namespace Proverb.Machine
open Charter

/-- The stake type of every Corp, by tag. Tags no Corp uses can take
    `Unit`. -/
structure Family.{u} where
  S : Nat → Type u
  ch : ∀ t, Charter (S t)

attribute [instance] Family.ch

/-- What one owner holds, in every Corp. -/
abbrev Holding (F : Family) := (t : Nat) → F.S t

def Holding.single {F : Family} (c : Nat) (x : F.S c) : Holding F :=
  fun d => if h : c = d then h ▸ x else empty

@[simp] theorem Holding.single_same {F : Family} (c : Nat) (x : F.S c) :
    Holding.single c x c = x := by simp [Holding.single]

theorem Holding.single_ne {F : Family} {c d : Nat} (x : F.S c) (h : c ≠ d) :
    Holding.single c x d = empty := by simp [Holding.single, h]

@[simp] theorem Holding.empty_apply {F : Family} (t : Nat) :
    (empty : Holding F) t = empty := rfl

@[simp] theorem Holding.join_apply {F : Family} (x y : Holding F) (t : Nat) :
    (join x y) t = join (x t) (y t) := rfl

abbrev View (Vs : Values) := Nat → Option (Block Vs)

def View.drop {Vs : Values} (v : View Vs) (i : Nat) : View Vs :=
  fun j => if j = i then none else v j

def View.put {Vs : Values} (v : View Vs) (i : Nat) (b : Block Vs) : View Vs :=
  fun j => if j = i then some b else v j

/-- A Corp: its books over its own blocks, the stake a birth gives, and
    the laws of `corp.trait`. Two differences from the RFC's list, both
    findings of this model: `born` also takes the block's alignment
    (without it the Heap cannot know a fresh block is aligned for a `T`),
    and `born_live` says the `born` stake is of a live block (without it
    nothing says that a retire cannot fault). -/
structure Corp (Vs : Values) (F : Family) (t : Nat) where
  books : View Vs → F.S t → Prop
  born : Addr → Nat → Nat → F.S t
  books_empty : books (fun _ => none) empty
  books_valid : ∀ v x, books v x → valid x
  books_drop : ∀ v x y, books v (join x y) → books v x
  born_ok : ∀ v x i n al, books v x → v i = none →
    books (v.put i (Block.fresh t n al)) (join x (born ⟨i, 0⟩ n al))
  retire_ok : ∀ v x i n al, books v (join x (born ⟨i, 0⟩ n al)) → books (v.drop i) x
  born_live : ∀ v x i n al, books v (join x (born ⟨i, 0⟩ n al)) → ∃ b, v i = some b

/-- Everything fixed before a program runs: its values, every Corp's
    stake type and books, and the stakes each logical part holds (the
    compiler's `stakes`, applied to a ghost record). -/
structure Setting where
  Vs : Values
  F : Family
  gst : Vs.G → Holding F
  gst_copy : ∀ g, Vs.copyable g → gst g = empty
  C : (t : Nat) → Corp Vs F t

variable {S : Setting}

/-- What the records of one block hold, in Corp `t`. -/
def blockRec (S : Setting) (b : Block S.Vs) (t : Nat) : S.F.S t :=
  big b.recs (fun r => S.gst r.g t)

/-- What memory's ghost records hold, in Corp `t`: each stored Share once. -/
def recTotal (S : Setting) (m : Mem S.Vs) (t : Nat) : S.F.S t :=
  big (List.range m.next) (fun i => match m.blocks i with
    | some b => blockRec S b t
    | none => empty)

structure World (S : Setting) where
  mem : Mem S.Vs
  own : Holding S.F

/-- The global invariant: every Corp's books hold of its blocks and of the
    join of every live Share at its asset, owned or stored. -/
def Inv (S : Setting) (w : World S) : Prop :=
  w.mem.wf ∧ ∀ t, (S.C t).books (w.mem.view t) (join (w.own t) (recTotal S w.mem t))

theorem Inv.initial : Inv S ⟨Mem.empty, empty⟩ := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ h => by simp [Mem.empty] at h⟩, fun t => ?_⟩
  have hv : (Mem.empty : Mem S.Vs).view t = fun _ => none := by
    funext i; simp [Mem.view, Mem.live, Mem.empty]
  have hr : recTotal S Mem.empty t = empty := rfl
  rw [hv, hr]
  show (S.C t).books _ (join empty empty)
  rw [unit]; exact (S.C t).books_empty

/-! ### How records move -/

/-- The holdings a step moves into memory: the stored value's. -/
def moveIn (S : Setting) : Op S.Vs → Holding S.F
  | .store _ _ v => S.gst (S.Vs.ghost v)
  | _ => empty

/-- The holdings a step moves out of memory: the taken value's. -/
def moveOut (S : Setting) : Op S.Vs → Reply S.Vs → Holding S.F
  | .take _ _, .val v => S.gst (S.Vs.ghost v)
  | _, _ => empty

theorem lt_next {m : Mem S.Vs} (hm : m.wf) {i : Nat} {b : Block S.Vs}
    (h : m.blocks i = some b) : i < m.next := by
  apply Nat.lt_of_not_le
  intro c
  rw [hm.1 i c] at h; cases h

/-- The records' total, with one block's part pulled out: the same rest
    `E` whatever that block is replaced by. -/
theorem recTotal_split {m : Mem S.Vs} (hm : m.wf) {i : Nat} {b : Block S.Vs}
    (h : m.blocks i = some b) (t : Nat) :
    ∃ E, recTotal S m t = join (blockRec S b t) E ∧
      ∀ b', recTotal S (m.set i b') t = join (blockRec S b' t) E := by
  have hi : i ∈ List.range m.next := List.mem_range.mpr (lt_next hm h)
  let f := fun j => match m.blocks j with | some b => blockRec S b t | none => empty
  refine ⟨big ((List.range m.next).erase i) f, ?_, fun b' => ?_⟩
  · have := big_erase (List.range m.next) f i hi List.nodup_range
    simp only [f, h] at this
    exact this
  · have := big_erase (List.range m.next)
      (fun j => match (m.set i b').blocks j with | some b => blockRec S b t | none => empty)
      i hi List.nodup_range
    simp only [Mem.set_blocks, ite_true] at this
    unfold recTotal
    simp only [Mem.set_blocks]
    rw [show (m.set i b').next = m.next from rfl, this]
    congr 1
    apply big_congr
    intro j hj
    have : j ≠ i := by
      intro e; subst e; exact (List.Nodup.not_mem_erase List.nodup_range) hj
    simp [Mem.set_blocks, this, f]

theorem filter_isAt {l : List (Rec S.Vs)} {off cell : Nat} {r : Rec S.Vs}
    (nd : (l.map Rec.key).Nodup) (h : l.find? (Block.isAt off cell) = some r) :
    l.filter (Block.isAt off cell) = [r] := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have nd' := List.nodup_cons.mp nd
    by_cases ha : Block.isAt off cell a = true
    · simp only [List.find?_cons, ha] at h
      cases h
      rw [List.filter_cons_of_pos ha]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro x hx hxa
      apply nd'.1
      refine List.mem_map.mpr ⟨x, hx, ?_⟩
      simp [Block.isAt, Rec.key] at ha hxa ⊢
      exact ⟨hxa.1.trans ha.1.symm, hxa.2.trans ha.2.symm⟩
    · have ha' : Block.isAt off cell a = false := by simpa using ha
      simp only [List.find?_cons, ha'] at h
      rw [List.filter_cons_of_neg ha]
      exact ih nd'.2 h

theorem observe_rec {b : Block S.Vs} {t : S.Vs.Ty} {a : Loc} {v : S.Vs.V}
    (h : b.observe t a = some v) :
    ∃ r, b.find a.addr.off a.cell = some r ∧ S.Vs.ghost v = r.g := by
  unfold Block.observe at h
  split at h
  · split at h
    · rename_i r hr
      split at h
      · exact ⟨r, hr, S.Vs.decode_ghost _ _ _ _ h⟩
      · cases h
    · cases h
  · cases h

/-- What each step does to the records' total: what comes in, what goes
    out, and `z`, what is dropped (records cleared by `copy`,
    `write_bytes` or a retire). -/
theorem step_flow {m m' : Mem S.Vs} {op : Op S.Vs} {r : Reply S.Vs}
    (s : Step m op r m') (hm : m.wf) (t : Nat) :
    ∃ z, join (recTotal S m t) (moveIn S op t) =
      join (join (recTotal S m' t) (moveOut S op r t)) z := by
  cases s with
  | load a ty v _ hc =>
    exact ⟨empty, by simp only [moveIn, moveOut, Holding.empty_apply, unit]⟩
  | take ty a v b hl ho =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    obtain ⟨rc, hf, hg⟩ := observe_rec ho
    refine ⟨empty, ?_⟩
    simp only [moveIn, moveOut, hg, Holding.empty_apply, unit]
    rw [e1, e2]
    have sp := big_split b.recs (Block.isAt a.addr.off a.cell) (fun r => S.gst r.g t)
    rw [filter_isAt (hm.2 _ _ hb).1 hf] at sp
    simp only [big_cons, big_nil, unit] at sp
    unfold blockRec
    rw [sp]
    simp only [Block.unrec]
    ac_rfl
  | store ty a v b _ hl _ _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    -- the records it replaces are dropped (they are copyable, so hold nothing)
    refine ⟨big (b.recs.filter (Block.hit a (S.Vs.size ty) 1)) (fun r => S.gst r.g t), ?_⟩
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    unfold blockRec
    rw [big_cons, big_split b.recs (Block.hit a (S.Vs.size ty) 1)]
    simp only [Block.kept]; ac_rfl
  | copy ty src dst n bs bd _ _ hl _ _ hsrc _ _ _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    refine ⟨big (bd.recs.filter (Block.hit dst (S.Vs.size ty) n)) (fun r => S.gst r.g t), ?_⟩
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    unfold blockRec
    -- the copied records are copyable, so they hold nothing
    have hc : big (Block.copied bs ty src dst n) (fun r => S.gst r.g t) = empty := by
      rw [big_congr _ _ (fun _ => empty) ?_, big_empty]
      intro r hr
      obtain ⟨i, hi, fi⟩ := List.mem_filterMap.mp hr
      simp only [Option.map_eq_some_iff] at fi
      obtain ⟨r0, h0, rfl⟩ := fi
      rw [S.gst_copy _ (hsrc i (List.mem_range.mp hi) r0 h0).2]; rfl
    rw [big_append, hc, unit_left, big_split bd.recs (Block.hit dst (S.Vs.size ty) n)]
    simp only [Block.kept]; ac_rfl
  | writeBytes ty dst n byte bd hl _ _ _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    refine ⟨big (bd.recs.filter (Block.hit dst (S.Vs.size ty) n)) (fun r => S.gst r.g t), ?_⟩
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    unfold blockRec
    have hc : big (Block.filled (Vs := S.Vs) ty dst n) (fun r => S.gst r.g t) = empty := by
      rw [big_congr _ _ (fun _ => empty) ?_, big_empty]
      intro r hr
      obtain ⟨i, _, fi⟩ := List.mem_filterMap.mp hr
      simp only [Option.map_eq_some_iff] at fi
      obtain ⟨g, hg, rfl⟩ := fi
      rw [S.gst_copy _ (S.Vs.plain_copyable _ _ hg)]; rfl
    rw [big_append, hc, unit_left, big_split bd.recs (Block.hit dst (S.Vs.size ty) n)]
    simp only [Block.kept]; ac_rfl
  | birth tag n al _ =>
    refine ⟨empty, ?_⟩
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    unfold recTotal
    simp only [Mem.grow, List.range_succ, big_append, big_cons, big_nil, ite_true]
    rw [show blockRec S (Block.fresh tag n al) t = empty from rfl, unit, unit]
    apply big_congr
    intro j hj
    have : j ≠ m.next := Nat.ne_of_lt (List.mem_range.mp hj)
    simp [this]
  | birthFails => exact ⟨empty, by simp only [moveIn, moveOut, Holding.empty_apply, unit]⟩
  | retire tag i b hl _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    refine ⟨blockRec S b t, ?_⟩
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    show _ = join (join (big [] _) E) _
    rw [big_nil, unit_left, comm]

/-! ### The one rule -/

/-- A step changes no other Corp's blocks. -/
def Touches (m m' : Mem S.Vs) (c : Nat) : Prop := ∀ d, d ≠ c → m'.view d = m.view d

/-- What Corp `c` proves about one memory operation: whatever the rest of
    its stakes, if its books hold with `x` then the operation does not
    fault, touches only `c`'s blocks, and the books hold with `y` and the
    same rest. -/
def Triple (S : Setting) (c : Nat) (x : S.F.S c) (op : Op S.Vs) (y : Reply S.Vs → S.F.S c) :
    Prop :=
  ∀ m rest, m.wf → (S.C c).books (m.view c) (join x rest) →
    ¬ Faults m op ∧ ∀ r m', Step m op r m' →
      Touches m m' c ∧ (S.C c).books (m'.view c) (join (y r) rest)

/-- The invariant after a step, from the books with a dropped part. -/
theorem books_after {t : Nat} {v : View S.Vs} {b mi o rec mo rec' z : S.F.S t}
    (h : (S.C t).books v (join b (join (join mi o) rec)))
    (fl : join rec mi = join (join rec' mo) z) :
    (S.C t).books v (join (join b (join mo o)) rec') := by
  have e : join b (join (join mi o) rec) = join (join (join b (join mo o)) rec') z := by
    calc join b (join (join mi o) rec) = join b (join o (join rec mi)) := by ac_rfl
      _ = join b (join o (join (join rec' mo) z)) := by rw [fl]
      _ = _ := by ac_rfl
  rw [e] at h
  exact (S.C t).books_drop _ _ _ h

/-- A Corp's triple, run by the program, keeps the global invariant and
    never faults: the program puts in `x` at `c` and the value it stores,
    and gets back `y` and the value it takes. -/
theorem triple_step {w : World S} (hw : Inv S w) {c : Nat} {x : S.F.S c} {op : Op S.Vs}
    {y : Reply S.Vs → S.F.S c} {o : Holding S.F} (T : Triple S c x op y)
    (ho : w.own = join (Holding.single c x) (join (moveIn S op) o)) :
    ¬ Faults w.mem op ∧ ∀ r m', Step w.mem op r m' →
      Inv S ⟨m', join (Holding.single c (y r)) (join (moveOut S op r) o)⟩ := by
  obtain ⟨hm, hb⟩ := hw
  have hc := hb c
  simp only [ho, Holding.join_apply, Holding.single_same] at hc
  rw [assoc] at hc
  obtain ⟨nf, ok⟩ := T w.mem _ hm hc
  refine ⟨nf, fun r m' s => ⟨s.wf hm, fun t => ?_⟩⟩
  obtain ⟨tch, hc'⟩ := ok r m' s
  obtain ⟨z, fl⟩ := step_flow (S := S) s hm t
  simp only [Holding.join_apply]
  by_cases e : c = t
  · subst e
    simp only [Holding.single_same]
    exact books_after hc' fl
  · rw [Holding.single_ne _ e, tch t (Ne.symm e)]
    have h := hb t
    simp only [ho, Holding.join_apply, Holding.single_ne _ e] at h
    rw [assoc] at h
    exact books_after h fl

/-! ### The environment -/

theorem view_birth {m : Mem S.Vs} (hm : m.wf) (c n al t : Nat) :
    (m.grow (Block.fresh c n al)).view t =
      if c = t then View.put (m.view t) m.next (Block.fresh c n al) else m.view t := by
  funext j
  by_cases ej : j = m.next
  · subst ej
    have : m.view t m.next = none := by
      simp [Mem.view, Mem.live, hm.1 m.next (Nat.le_refl _)]
    by_cases e : c = t <;> simp [Mem.grow, Mem.view, Mem.live, View.put, Block.fresh, e, this,
      hm.1 m.next (Nat.le_refl _)]
  · by_cases e : c = t <;> simp [Mem.grow, Mem.view, Mem.live, View.put, ej, e]

/-- What the program owns after a birth: the `born` stake, if one came. -/
def birthOwn (S : Setting) (own : Holding S.F) (c n al : Nat) : Reply S.Vs → Holding S.F
  | .born i => join own (Holding.single c ((S.C c).born ⟨i, 0⟩ n al))
  | _ => own

/-- A birth by a trusted declaration: the new block's Corp gives the
    program the stake `born`. -/
theorem birth_step {w : World S} (hw : Inv S w) {c n al : Nat} {r : Reply S.Vs} {m' : Mem S.Vs}
    (s : Step w.mem (.birth c n al) r m') :
    Inv S ⟨m', birthOwn S w.own c n al r⟩ := by
  obtain ⟨hm, hb⟩ := hw
  have wf' := s.wf hm
  cases s with
  | birthFails => exact ⟨hm, hb⟩
  | birth _ _ _ _ =>
    simp only [birthOwn]
    refine ⟨wf', fun t => ?_⟩
    obtain ⟨z, fl⟩ := step_flow (S := S) (Step.birth w.mem c n al (by assumption)) hm t
    simp only [moveIn, moveOut, Holding.empty_apply, unit] at fl
    have er : recTotal S (w.mem.grow (Block.fresh c n al)) t = recTotal S w.mem t := by
      -- the records' total is unchanged: the new block has no records
      unfold recTotal
      simp only [Mem.grow, List.range_succ, big_append, big_cons, big_nil, ite_true]
      rw [show blockRec S (Block.fresh c n al) t = empty from rfl, unit, unit]
      apply big_congr
      intro j hj
      have : j ≠ w.mem.next := Nat.ne_of_lt (List.mem_range.mp hj)
      simp [this]
    simp only [Holding.join_apply]
    rw [view_birth hm, er]
    by_cases e : c = t
    · subst e
      simp only [ite_true, Holding.single_same]
      have hv : w.mem.view c w.mem.next = none := by
        simp [Mem.view, Mem.live, hm.1 w.mem.next (Nat.le_refl _)]
      have := (S.C c).born_ok _ _ w.mem.next n al (hb c) hv
      have eq : join (join (w.own c) ((S.C c).born ⟨w.mem.next, 0⟩ n al)) (recTotal S w.mem c) =
          join (join (w.own c) (recTotal S w.mem c)) ((S.C c).born ⟨w.mem.next, 0⟩ n al) := by
        ac_rfl
      rw [eq]; exact this
    · simp only [e, ite_false, Holding.single_ne _ e, unit]
      exact hb t

theorem view_retire {m : Mem S.Vs} {i : Nat} {b : Block S.Vs} (hl : m.live i = some b)
    (t : Nat) :
    (m.set i { b with live := false, recs := [] }).view t =
      if b.tag = t then View.drop (m.view t) i else m.view t := by
  funext j
  by_cases ej : j = i
  · subst ej
    by_cases e : b.tag = t
    · simp [Mem.view, Mem.live, View.drop, Mem.set_blocks, e]
    · -- the other Corps never saw block `i`
      simp only [e, ite_false]
      have : m.view t j = none := by simp only [Mem.view, hl]; simp [e]
      rw [this]; simp [Mem.view, Mem.live, Mem.set_blocks]
  · by_cases e : b.tag = t <;> simp [Mem.view, Mem.live, View.drop, Mem.set_blocks, ej, e]

/-- A retire by a trusted declaration that takes the whole `born` stake
    back: it does not fault, and the invariant holds without the stake. -/
theorem retire_step {w : World S} (hw : Inv S w) {c i n al : Nat} {o : Holding S.F}
    (ho : w.own = join (Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) o) :
    ¬ Faults w.mem (.retire c i) ∧ ∀ r m', Step w.mem (.retire c i) r m' → Inv S ⟨m', o⟩ := by
  obtain ⟨hm, hb⟩ := hw
  have hc := hb c
  simp only [ho, Holding.join_apply, Holding.single_same] at hc
  have hc2 : (S.C c).books (w.mem.view c) (join (join (o c) (recTotal S w.mem c))
      ((S.C c).born ⟨i, 0⟩ n al)) := by
    have : join (join ((S.C c).born ⟨i, 0⟩ n al) (o c)) (recTotal S w.mem c) =
        join (join (o c) (recTotal S w.mem c)) ((S.C c).born ⟨i, 0⟩ n al) := by ac_rfl
    rw [← this]; exact hc
  refine ⟨?_, fun r m' s => ?_⟩
  · obtain ⟨b, hv⟩ := (S.C c).born_live _ _ i n al hc2
    unfold Mem.view at hv
    split at hv
    · rename_i b' hl
      by_cases e : b'.tag = c
      · exact fun h => h ⟨_, _, Step.retire w.mem c i b' hl e⟩
      · simp [e] at hv
    · cases hv
  · cases s with
    | retire _ _ b hl htag =>
      refine ⟨Step.wf (Step.retire w.mem c i b hl htag) hm, fun t => ?_⟩
      obtain ⟨z, fl⟩ := step_flow (S := S) (Step.retire w.mem c i b hl htag) hm t
      simp only [moveIn, moveOut, Holding.empty_apply, unit] at fl
      rw [view_retire hl]
      by_cases e : b.tag = t
      · have ec : c = t := htag ▸ e
        subst ec
        simp only [e, ite_true]
        have := (S.C c).retire_ok _ _ i n al hc2
        rw [fl, ← assoc] at this
        have := (S.C c).books_drop _ _ _ this
        simpa only [htag] using this
      · simp only [e, ite_false]
        have h := hb t
        have ne : c ≠ t := by rw [← htag]; exact e
        simp only [ho, Holding.join_apply, Holding.single_ne _ ne, unit_left] at h
        rw [fl, ← assoc] at h
        exact (S.C t).books_drop _ _ _ h

/-! ### Steps on stakes alone -/

/-- `exchange`: a change of stake that every state of the books allows. -/
theorem exchange_step {w : World S} (hw : Inv S w) {c : Nat} {x y : S.F.S c} {o : Holding S.F}
    (ho : w.own = join (Holding.single c x) o)
    (E : ∀ v rest, (S.C c).books v (join x rest) → (S.C c).books v (join y rest)) :
    Inv S ⟨w.mem, join (Holding.single c y) o⟩ := by
  obtain ⟨hm, hb⟩ := hw
  refine ⟨hm, fun t => ?_⟩
  have h := hb t
  simp only [ho, Holding.join_apply] at h ⊢
  by_cases e : c = t
  · subst e
    simp only [Holding.single_same] at h ⊢
    rw [assoc] at h ⊢
    exact E _ _ h
  · simp only [Holding.single_ne _ e] at h ⊢
    exact h

/-- Letting a Share go (RFC 0080 D25): a leak, never unsafe. -/
theorem drop_step {w : World S} (hw : Inv S w) {o z : Holding S.F} (ho : w.own = join o z) :
    Inv S ⟨w.mem, o⟩ := by
  obtain ⟨hm, hb⟩ := hw
  refine ⟨hm, fun t => ?_⟩
  have h := hb t
  simp only [ho, Holding.join_apply] at h
  have e : join (join (o t) (z t)) (recTotal S w.mem t) =
      join (join (o t) (recTotal S w.mem t)) (z t) := by ac_rfl
  rw [e] at h
  exact (S.C t).books_drop _ _ _ h

/-! ### Adequacy -/

/-- The runs a checked program can make: memory operations justified by a
    Corp's triple, births and retires through trusted declarations,
    exchanges, and dropped Shares. -/
inductive Run (S : Setting) : World S → World S → Prop
  | refl w : Run S w w
  | op {w w' : World S} (c : Nat) (x : S.F.S c) (op : Op S.Vs) (y : Reply S.Vs → S.F.S c)
      (o : Holding S.F) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S w w' → Triple S c x op y →
      w'.own = join (Holding.single c x) (join (moveIn S op) o) → Step w'.mem op r m' →
      Run S w ⟨m', join (Holding.single c (y r)) (join (moveOut S op r) o)⟩
  | birth {w w' : World S} (c n al : Nat) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S w w' → Step w'.mem (.birth c n al) r m' →
      Run S w ⟨m', birthOwn S w'.own c n al r⟩
  | retire {w w' : World S} (c i n al : Nat) (o : Holding S.F) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S w w' → w'.own = join (Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) o →
      Step w'.mem (.retire c i) r m' → Run S w ⟨m', o⟩
  | exchange {w w' : World S} (c : Nat) (x y : S.F.S c) (o : Holding S.F) :
      Run S w w' → w'.own = join (Holding.single c x) o →
      (∀ v rest, (S.C c).books v (join x rest) → (S.C c).books v (join y rest)) →
      Run S w ⟨w'.mem, join (Holding.single c y) o⟩
  | drop {w w' : World S} (o z : Holding S.F) :
      Run S w w' → w'.own = join o z → Run S w ⟨w'.mem, o⟩

/-- Adequacy: every run from a world where every book holds keeps every
    book, for every Corp at once. -/
theorem adequacy {w0 w : World S} (h0 : Inv S w0) (run : Run S w0 w) : Inv S w := by
  induction run with
  | refl => exact h0
  | op c x op y o r m' _ T ho s ih => exact (triple_step ih T ho).2 r m' s
  | birth c n al r m' _ s ih => exact birth_step ih s
  | retire c i n al o r m' _ ho s ih => exact (retire_step ih ho).2 r m' s
  | exchange c x y o _ ho E ih => exact exchange_step ih ho E
  | drop o z _ ho ih => exact drop_step ih ho

/-- No justified operation of a run faults. -/
theorem no_fault {w0 w : World S} (h0 : Inv S w0) (run : Run S w0 w) {c : Nat} {x : S.F.S c}
    {op : Op S.Vs} {y : Reply S.Vs → S.F.S c} {o : Holding S.F} (T : Triple S c x op y)
    (ho : w.own = join (Holding.single c x) (join (moveIn S op) o)) : ¬ Faults w.mem op :=
  (triple_step (adequacy h0 run) T ho).1

end Proverb.Machine

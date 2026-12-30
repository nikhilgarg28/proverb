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
    nothing says that the block a retire names is there). A retire also
    faults on a value that is not copyable: `CleanOnReturn` rules that out.

    No law says that the books still hold when a stake is gone. A claim is
    linear, so none ever goes, and with such a law `exchange` could turn a
    claim to anything into a claim to nothing: what it covers would be
    lost. A Corp's books may therefore say that all it holds is claimed
    (`ByteHeap.Accounted`). No law asks them to: books that allow a value
    nobody claims let a program lose that value. -/
structure Corp (Vs : Values) (F : Family) (t : Nat) where
  books : View Vs → F.S t → Prop
  born : Addr → Nat → Nat → F.S t
  books_empty : books (fun _ => none) empty
  books_valid : ∀ v x, books v x → valid x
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

/-- Records that may be lost hold nothing. -/
theorem big_copyable (l : List (Rec S.Vs)) (t : Nat) (h : ∀ r ∈ l, S.Vs.copyable r.g) :
    big l (fun r => S.gst r.g t) = empty := by
  rw [big_congr _ _ (fun _ => empty) fun r hr => by rw [S.gst_copy _ (h r hr)]; rfl, big_empty]

theorem big_clearable {b : Block S.Vs} {a : Loc} {sz n : Nat} (h : b.clearable a sz n) (t : Nat) :
    big (b.recs.filter (Block.hit a sz n)) (fun r => S.gst r.g t) = empty :=
  big_copyable _ t fun r hr => h r (List.mem_filter.mp hr).1 (List.mem_filter.mp hr).2

/-- What each step does to the records' total: what comes in and what goes
    out. No step loses any of it. -/
theorem step_flow {m m' : Mem S.Vs} {op : Op S.Vs} {r : Reply S.Vs}
    (s : Step m op r m') (hm : m.wf) (t : Nat) :
    join (recTotal S m t) (moveIn S op t) = join (recTotal S m' t) (moveOut S op r t) := by
  cases s with
  | load a ty v _ hc => simp only [moveIn, moveOut, Holding.empty_apply, unit]
  | take ty a v b hl ho =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    obtain ⟨rc, hf, hg⟩ := observe_rec ho
    simp only [moveIn, moveOut, hg, Holding.empty_apply, unit]
    rw [e1, e2]
    have sp := big_split b.recs (Block.isAt a.addr.off a.cell) (fun r => S.gst r.g t)
    rw [filter_isAt (hm.2 _ _ hb).1 hf] at sp
    simp only [big_cons, big_nil, unit] at sp
    unfold blockRec
    rw [sp]
    simp only [Block.unrec]
    ac_rfl
  | store ty a v b _ hl _ hc =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    -- the records it replaces are copyable, so they hold nothing
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    unfold blockRec
    rw [big_cons, big_split b.recs (Block.hit a (S.Vs.size ty) 1), big_clearable hc, unit_left]
    simp only [Block.kept]; ac_rfl
  | copy ty src dst n bs bd _ _ hl _ _ hsrc hdst _ _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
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
    rw [big_append, hc, unit_left, big_split bd.recs (Block.hit dst (S.Vs.size ty) n),
      big_clearable hdst, unit_left]
    rfl
  | writeBytes ty dst n byte bd hl _ hdst _ =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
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
    rw [big_append, hc, unit_left, big_split bd.recs (Block.hit dst (S.Vs.size ty) n),
      big_clearable hdst, unit_left]
    rfl
  | birth tag n al _ =>
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    unfold recTotal
    simp only [Mem.grow, List.range_succ, big_append, big_cons, big_nil, ite_true]
    rw [show blockRec S (Block.fresh tag n al) t = empty from rfl, unit, unit]
    apply big_congr
    intro j hj
    have : j ≠ m.next := Nat.ne_of_lt (List.mem_range.mp hj)
    simp [this]
  | birthFails => simp only [moveIn, moveOut, Holding.empty_apply, unit]
  | retire tag i b hl _ hc =>
    obtain ⟨hb, _⟩ := Mem.live_some hl
    obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
    simp only [moveIn, moveOut, Holding.empty_apply, unit]
    rw [e1, e2]
    show join (big b.recs _) E = join (big [] _) E
    rw [big_copyable _ t hc, big_nil]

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

/-- The invariant after a step, from what the records gained and lost. -/
theorem books_after {t : Nat} {v : View S.Vs} {b mi o rec mo rec' : S.F.S t}
    (h : (S.C t).books v (join b (join (join mi o) rec)))
    (fl : join rec mi = join rec' mo) :
    (S.C t).books v (join (join b (join mo o)) rec') := by
  have e : join b (join (join mi o) rec) = join (join b (join mo o)) rec' := by
    calc join b (join (join mi o) rec) = join b (join o (join rec mi)) := by ac_rfl
      _ = join b (join o (join rec' mo)) := by rw [fl]
      _ = _ := by ac_rfl
  rwa [e] at h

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
  have fl := step_flow (S := S) s hm t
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

/-- The extra condition on a Corp that gives a block back: with the block's
    whole claim in `x`, the block holds no record. That it is live does not
    say so. -/
def CleanOnReturn (S : Setting) (c i : Nat) (x : S.F.S c) : Prop :=
  ∀ v rest, (S.C c).books v (join rest x) → ∀ b, v i = some b → b.recs = []

/-- A retire by a trusted declaration that takes the whole `born` stake
    back: it does not fault, and the invariant holds without the stake. -/
theorem retire_step {w : World S} (hw : Inv S w) {c i n al : Nat} {o : Holding S.F}
    (clean : CleanOnReturn S c i ((S.C c).born ⟨i, 0⟩ n al))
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
      · have none := clean _ _ hc2 b' (by simp [Mem.view, hl, e])
        exact fun h => h ⟨_, _, Step.retire w.mem c i b' hl e (by simp [none])⟩
      · simp [e] at hv
    · cases hv
  · cases s with
    | retire _ _ b hl htag hrecs =>
      refine ⟨Step.wf (Step.retire w.mem c i b hl htag hrecs) hm, fun t => ?_⟩
      have fl := step_flow (S := S) (Step.retire w.mem c i b hl htag hrecs) hm t
      simp only [moveIn, moveOut, Holding.empty_apply, unit] at fl
      rw [view_retire hl]
      by_cases e : b.tag = t
      · have ec : c = t := htag ▸ e
        subst ec
        simp only [e, ite_true]
        have := (S.C c).retire_ok _ _ i n al hc2
        rw [fl] at this
        simpa only [htag] using this
      · simp only [e, ite_false]
        have h := hb t
        have ne : c ≠ t := by rw [← htag]; exact e
        simp only [ho, Holding.join_apply, Holding.single_ne _ ne, unit_left] at h
        rwa [fl] at h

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

/-- `exchange_beside`: a change that is right together with a claim `b`,
    which stays as it is. -/
theorem exchange_beside_step {w : World S} (hw : Inv S w) {c : Nat} {b x y : S.F.S c}
    {o : Holding S.F}
    (ho : w.own = join (Holding.single c b) (join (Holding.single c x) o))
    (E : ∀ v rest, (S.C c).books v (join (join b x) rest) →
      (S.C c).books v (join (join b y) rest)) :
    Inv S ⟨w.mem, join (Holding.single c b) (join (Holding.single c y) o)⟩ := by
  have two : ∀ z : S.F.S c, join (Holding.single c b) (join (Holding.single c z) o)
      = join (Holding.single (F := S.F) c (join b z)) o := by
    intro z
    funext t
    simp only [Holding.join_apply]
    by_cases e : c = t
    · subst e
      simp only [Holding.single_same, assoc]
    · simp only [Holding.single_ne _ e, unit_left]
  rw [two] at ho ⊢
  exact exchange_step hw ho E

/-- `no_claim` and `end_claim`: a claim to nothing, beside the others or not,
    is the same to the books. -/
theorem nothing_step (c : Nat) (o : Holding S.F) :
    join (Holding.single (F := S.F) c empty) o = o := by
  funext t
  simp only [Holding.join_apply]
  by_cases e : c = t
  · subst e
    simp only [Holding.single_same, unit_left]
  · simp only [Holding.single_ne _ e, unit_left]

/-! ### Adequacy -/

/-- The runs a checked program can make: memory operations justified by a
    Corp's triple, births and retires through trusted declarations, and
    exchanges. A Corp's claims are linear, so none is dropped. `Ok` is what
    else the rule for an operation asks (`Owns.lean`). -/
inductive Run (S : Setting)
    (Ok : (c : Nat) → Op S.Vs → (Reply S.Vs → S.F.S c) → Prop := fun _ _ _ => True) :
    World S → World S → Prop
  | refl w : Run S Ok w w
  | op {w w' : World S} (c : Nat) (x : S.F.S c) (op : Op S.Vs) (y : Reply S.Vs → S.F.S c)
      (o : Holding S.F) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S Ok w w' → Triple S c x op y → Ok c op y →
      w'.own = join (Holding.single c x) (join (moveIn S op) o) → Step w'.mem op r m' →
      Run S Ok w ⟨m', join (Holding.single c (y r)) (join (moveOut S op r) o)⟩
  | birth {w w' : World S} (c n al : Nat) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S Ok w w' → Step w'.mem (.birth c n al) r m' →
      Run S Ok w ⟨m', birthOwn S w'.own c n al r⟩
  | retire {w w' : World S} (c i n al : Nat) (o : Holding S.F) (r : Reply S.Vs) (m' : Mem S.Vs) :
      Run S Ok w w' → CleanOnReturn S c i ((S.C c).born ⟨i, 0⟩ n al) →
      w'.own = join (Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) o →
      Step w'.mem (.retire c i) r m' → Run S Ok w ⟨m', o⟩
  | exchange {w w' : World S} (c : Nat) (x y : S.F.S c) (o : Holding S.F) :
      Run S Ok w w' → w'.own = join (Holding.single c x) o →
      (∀ v rest, (S.C c).books v (join x rest) → (S.C c).books v (join y rest)) →
      Run S Ok w ⟨w'.mem, join (Holding.single c y) o⟩

/-- Adequacy: every run from a world where every book holds keeps every
    book, for every Corp at once. -/
theorem adequacy {Ok} {w0 w : World S} (h0 : Inv S w0) (run : Run S Ok w0 w) : Inv S w := by
  induction run with
  | refl => exact h0
  | op c x op y o r m' _ T _ ho s ih => exact (triple_step ih T ho).2 r m' s
  | birth c n al r m' _ s ih => exact birth_step ih s
  | retire c i n al o r m' _ clean ho s ih => exact (retire_step ih clean ho).2 r m' s
  | exchange c x y o _ ho E ih => exact exchange_step ih ho E

/-- No justified operation of a run faults. -/
theorem no_fault {Ok} {w0 w : World S} (h0 : Inv S w0) (run : Run S Ok w0 w) {c : Nat} {x : S.F.S c}
    {op : Op S.Vs} {y : Reply S.Vs → S.F.S c} {o : Holding S.F} (T : Triple S c x op y)
    (ho : w.own = join (Holding.single c x) (join (moveIn S op) o)) : ¬ Faults w.mem op :=
  (triple_step (adequacy h0 run) T ho).1

end Proverb.Machine

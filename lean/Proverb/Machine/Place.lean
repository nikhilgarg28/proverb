/-
Access through a permission (RFC 0082 `corp.trait` access, `place.trait`,
`ptr.via`): what it means for a stake to allow a read or a write, the
`Place`/`PlaceMut` obligations, and the theorem that makes `via` and
`via_mut` sound for every implementation whose obligations hold.
-/
import Proverb.Machine.Corp

namespace Proverb.Machine
open Charter

variable {S : Setting}

/-- `a` is in a live block of Corp `c`. -/
def inCorp (m : Mem S.Vs) (c : Nat) (a : Loc) : Prop := ∃ b, m.view c a.addr.blk = some b

/-- `reads<C, T>(x, a, v)`: in every memory the books accept with `x`,
    `observe<T>(m, a)` is `v`. -/
def reads (S : Setting) (c : Nat) (t : S.Vs.Ty) (x : S.F.S c) (a : Loc) (v : S.Vs.V) : Prop :=
  ∀ m rest, m.wf → (S.C c).books (m.view c) (join x rest) →
    inCorp m c a ∧ observe m t a = some v

/-- `replace<T>(m, a, v)`: a `take` and then a `store` (derived, not a
    primitive). It returns the old value. -/
def Replace (m : Mem S.Vs) (t : S.Vs.Ty) (a : Loc) (v old : S.Vs.V) (m2 : Mem S.Vs) : Prop :=
  ∃ m1, Step m (.take t a) (.val old) m1 ∧ Step m1 (.store t a v) .unit m2

/-- Room to store a `t` at `a` once its value is taken out: every other
    record the store would hit is copyable (D147). -/
def room (m : Mem S.Vs) (t : S.Vs.Ty) (a : Loc) : Prop :=
  ∀ b, m.live a.addr.blk = some b → ∀ r ∈ b.recs, Block.hit a (S.Vs.size t) 1 r = true →
    Block.isAt a.addr.off a.cell r = false → S.Vs.copyable r.g

/-- `writes<C, T>(x, a, v, y)`: in every memory the books accept with `x`,
    the cell holds a value with room around it, and replacing it by `v`
    leaves memory the books accept with `y` and the same rest. -/
def writes (S : Setting) (c : Nat) (t : S.Vs.Ty) (x : S.F.S c) (a : Loc) (v : S.Vs.V)
    (y : S.F.S c) : Prop :=
  ∀ m rest, m.wf → (S.C c).books (m.view c) (join x rest) →
    inCorp m c a ∧ (∃ old, observe m t a = some old) ∧ room m t a ∧
    ∀ old m2, Replace m t a v old m2 → (S.C c).books (m2.view c) (join y rest)

/-! ### Facts about `replace` -/

theorem find_unrec (b : Block S.Vs) (off cell : Nat) :
    ({ b with recs := b.unrec off cell } : Block S.Vs).find off cell = none := by
  simp only [Block.find, Block.unrec]
  apply List.find?_eq_none.mpr
  intro r hr
  simp only [List.mem_filter] at hr
  simpa using hr.2

theorem observe_live {m : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {v : S.Vs.V}
    (h : observe m t a = some v) : ∃ b, m.live a.addr.blk = some b ∧ b.observe t a = some v := by
  unfold observe at h
  cases hb : m.live a.addr.blk with
  | none => simp [hb] at h
  | some b => exact ⟨b, rfl, by simpa [hb] using h⟩

theorem observe_fits {b : Block S.Vs} {t : S.Vs.Ty} {a : Loc} {v : S.Vs.V}
    (h : b.observe t a = some v) : fits b t a.addr.off := by
  unfold Block.observe at h
  split at h
  · assumption
  · cases h

/-- A cell that holds a value can be replaced by any value of its type. -/
theorem replace_exists {m : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {v old : S.Vs.V}
    (h : observe m t a = some old) (hroom : room m t a) (ht : S.Vs.hasTy v t) :
    ∃ m2, Replace m t a v old m2 := by
  obtain ⟨b, hl, ho⟩ := observe_live h
  let b1 : Block S.Vs := { b with recs := b.unrec a.addr.off a.cell }
  have hl1 : (m.set a.addr.blk b1).live a.addr.blk = some b1 := by
    obtain ⟨_, lv⟩ := Mem.live_some hl
    simp [Mem.live, Mem.set_blocks, b1, lv]
  have hf0 : fits b t a.addr.off := observe_fits ho
  have hf : fits b1 t a.addr.off := hf0
  have hcl : b1.clearable a (S.Vs.size t) 1 := by
    intro r hr hh
    have hr' := List.mem_filter.mp hr
    exact hroom b hl r hr'.1 hh (by simpa using hr'.2)
  exact ⟨_, _, Step.take m t a old b hl ho, Step.store _ t a v b1 ht hl1 hf hcl⟩

/-- The value a `take` returns is the one `observe` sees. -/
theorem take_val {m m1 : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {old v : S.Vs.V}
    (s : Step m (.take t a) (.val old) m1) (h : observe m t a = some v) : old = v := by
  cases s with
  | take _ _ _ b hl ho =>
    simp only [observe, hl, Option.bind_some] at h
    rw [ho] at h
    exact Option.some.inj h

/-- `replace` changes only the block it writes, and keeps its tag. -/
theorem replace_touches {m m2 : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {v old : S.Vs.V} {c : Nat}
    (r : Replace m t a v old m2) (hc : inCorp m c a) : Touches m m2 c := by
  obtain ⟨m1, s1, s2⟩ := r
  obtain ⟨b0, hv⟩ := hc
  -- block `a.addr.blk` is live and tagged `c` before, and both steps keep that
  have tag0 : ∀ b, m.live a.addr.blk = some b → b.tag = c := by
    intro b hb
    simp only [Mem.view, hb] at hv
    by_cases e : b.tag = c
    · exact e
    · simp [e] at hv
  intro d hd
  cases s1 with
  | take _ _ _ b hl _ =>
    cases s2 with
    | store _ _ _ b1 _ hl1 _ _ =>
      have hb1 : b1 = { b with recs := b.unrec a.addr.off a.cell } := by
        have := Mem.live_some hl1
        simp [Mem.set_blocks] at this
        exact this.1.symm
      subst hb1
      have lv := (Mem.live_some hl).2
      funext j
      by_cases ej : j = a.addr.blk
      · subst ej
        have : m.view d a.addr.blk = none := by
          simp only [Mem.view, hl]; simp [tag0 b hl, Ne.symm hd]
        rw [this]
        simp [Mem.view, Mem.live, Mem.set_blocks, lv, tag0 b hl, Ne.symm hd]
      · simp [Mem.view, Mem.live, Mem.set_blocks, ej]

/-- What `replace` does to the records: the new value's holdings come in,
    the old value's go out. -/
theorem replace_flow {m m2 : Mem S.Vs} {t : S.Vs.Ty} {a : Loc} {v old : S.Vs.V}
    (r : Replace m t a v old m2) (hm : m.wf) (d : Nat) :
    ∃ z, join (recTotal S m d) (S.gst (S.Vs.ghost v) d) =
      join (join (recTotal S m2 d) (S.gst (S.Vs.ghost old) d)) z := by
  obtain ⟨m1, s1, s2⟩ := r
  obtain ⟨z1, f1⟩ := step_flow (S := S) s1 hm d
  obtain ⟨z2, f2⟩ := step_flow (S := S) s2 (s1.wf hm) d
  simp only [moveIn, moveOut, Holding.empty_apply, unit] at f1 f2
  refine ⟨join z1 z2, ?_⟩
  rw [f1]
  calc join (join (join (recTotal S m1 d) (S.gst (S.Vs.ghost old) d)) z1) (S.gst (S.Vs.ghost v) d)
      = join (join (join (recTotal S m1 d) (S.gst (S.Vs.ghost v) d)) (S.gst (S.Vs.ghost old) d)) z1 := by
        ac_rfl
    _ = _ := by rw [f2]; ac_rfl

/-- A write allowed by `writes` keeps the global invariant. The program
    puts in the permission's stakes `X` and the new value, and gets back
    the permission's stakes `X'` (changed only at `c`) and the old value. -/
theorem replace_step {w : World S} (hw : Inv S w) {c : Nat} {t : S.Vs.Ty} {a : Loc}
    {v : S.Vs.V} {X X' o : Holding S.F} (W : writes S c t (X c) a v (X' c))
    (same : ∀ d, d ≠ c → X' d = X d) (ht : S.Vs.hasTy v t)
    (ho : w.own = join X (join (S.gst (S.Vs.ghost v)) o)) :
    room w.mem t a ∧
    ∀ old m2, Replace w.mem t a v old m2 →
      Inv S ⟨m2, join X' (join (S.gst (S.Vs.ghost old)) o)⟩ := by
  obtain ⟨hm, hb⟩ := hw
  have hc := hb c
  simp only [ho, Holding.join_apply] at hc
  rw [assoc] at hc
  obtain ⟨inc, _, hroom, ok⟩ := W w.mem _ hm hc
  refine ⟨hroom, fun old m2 r => ?_⟩
  have wf2 : m2.wf := by
    obtain ⟨m1, s1, s2⟩ := r; exact s2.wf (s1.wf hm)
  refine ⟨wf2, fun d => ?_⟩
  obtain ⟨z, fl⟩ := replace_flow (S := S) r hm d
  simp only [Holding.join_apply]
  by_cases e : d = c
  · subst e
    exact books_after (ok old m2 r) fl
  · rw [same d e, replace_touches r inc d e]
    have h := hb d
    simp only [ho, Holding.join_apply] at h
    rw [assoc] at h
    exact books_after h fl

/-! ### `Place` and `PlaceMut` -/

/-- An implementation of `Place<T, a>` for a permission type `P`, at
    Corp `c`. `stakes` is the compiler's `stakes`, for every Corp. -/
structure PlaceImpl (S : Setting) (c : Nat) (t : S.Vs.Ty) (a : Loc) (P : Type _) where
  stakes : P → Holding S.F
  ready : P → Prop
  /-- Defined when `ready`: the value the place holds. -/
  value : (s : P) → ready s → S.Vs.V
  load_ok : ∀ s (h : ready s), reads S c t (stakes s c) a (value s h)

/-- An implementation of `PlaceMut<T, a>`. `frame` is the compiler's
    `frame<C>`; `frame_keeps` is what it keeps: the Shares of every other
    Corp (so a write cannot change them). -/
structure PlaceMutImpl (S : Setting) (c : Nat) (t : S.Vs.Ty) (a : Loc) (P : Type _)
    extends PlaceImpl S c t a P where
  Fr : Type
  frame : P → Fr
  frame_keeps : ∀ s s', frame s = frame s' → ∀ d, d ≠ c → stakes s d = stakes s' d
  set : P → S.Vs.V → P
  store_ok : ∀ s v, ready s → S.Vs.hasTy v t →
    writes S c t (stakes s c) a v (stakes (set s v) c)
  set_ready : ∀ s v, ready (set s v)
  set_value : ∀ s v, value (set s v) (set_ready s v) = v
  set_frame : ∀ s v, frame (set s v) = frame s

/-- `via`: the place a ready permission yields holds `value`, in the real
    memory. -/
theorem via_read {w : World S} (hw : Inv S w) {c : Nat} {t : S.Vs.Ty} {a : Loc} {P : Type _}
    (I : PlaceImpl S c t a P) {s : P} {o : Holding S.F} (hr : I.ready s)
    (ho : w.own = join (I.stakes s) o) : observe w.mem t a = some (I.value s hr) := by
  have hc := hw.2 c
  simp only [ho, Holding.join_apply] at hc
  rw [assoc] at hc
  exact (I.load_ok s hr w.mem _ hw.1 hc).2

/-- Copying the value out of the place (`load`) does not fault, returns
    `value`, and changes nothing. -/
theorem via_load {w : World S} (hw : Inv S w) {c : Nat} {t : S.Vs.Ty} {a : Loc} {P : Type _}
    (I : PlaceImpl S c t a P) {s : P} {o : Holding S.F} (hr : I.ready s)
    (ho : w.own = join (I.stakes s) o) (hc : S.Vs.copyable (S.Vs.ghost (I.value s hr))) :
    Step w.mem (.load t a) (.val (I.value s hr)) w.mem ∧
    ∀ r m', Step w.mem (.load t a) r m' → r = .val (I.value s hr) ∧ m' = w.mem := by
  have h := via_read hw I hr ho
  refine ⟨Step.load _ t a _ h hc, fun r m' s => ?_⟩
  cases s with
  | load _ _ v h' _ => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩

/-- `via_mut`: assigning `v` to the place a ready permission yields does
    not fault; it returns the old `value`; the invariant holds with the
    permission `set s v` and the old value; and `set s v` is ready, holds
    `v`, and has the same frame, so it owns the same Shares of every other
    Corp. -/
theorem via_write {w : World S} (hw : Inv S w) {c : Nat} {t : S.Vs.Ty} {a : Loc} {P : Type _}
    (I : PlaceMutImpl S c t a P) {s : P} {v : S.Vs.V} {o : Holding S.F}
    (hr : I.ready s) (ht : S.Vs.hasTy v t)
    (ho : w.own = join (I.stakes s) (join (S.gst (S.Vs.ghost v)) o)) :
    (∃ m2, Replace w.mem t a v (I.value s hr) m2) ∧
    (∀ old m2, Replace w.mem t a v old m2 →
      old = I.value s hr ∧
      Inv S ⟨m2, join (I.stakes (I.set s v)) (join (S.gst (S.Vs.ghost old)) o)⟩) ∧
    I.ready (I.set s v) ∧ I.value (I.set s v) (I.set_ready s v) = v ∧
    (∀ d, d ≠ c → I.stakes (I.set s v) d = I.stakes s d) := by
  have same : ∀ d, d ≠ c → I.stakes (I.set s v) d = I.stakes s d :=
    I.frame_keeps _ _ (I.set_frame s v)
  have rd := via_read hw I.toPlaceImpl hr (o := join (S.gst (S.Vs.ghost v)) o) ho
  obtain ⟨hroom, ok⟩ := replace_step hw (I.store_ok s v hr ht) same ht ho
  refine ⟨replace_exists rd hroom ht, fun old m2 r => ⟨?_, ok old m2 r⟩,
    I.set_ready s v, I.set_value s v, same⟩
  obtain ⟨m1, s1, _⟩ := r
  exact take_val s1 rd

-- A source write supplies a value of A. Only its image enters machine memory.
-- Arbitrary readable and unready states are allowed. Both A and P stay small.
structure TypedPlaceMut (S : Setting) (c : Nat) (t : S.Vs.Ty) (a : Loc) (A P : Type) where
  read : PlaceImpl S c t a P
  repr : A → S.Vs.V
  typed : ∀ x, S.Vs.hasTy (repr x) t
  set : P → A → P
  ready : ∀ p x, read.ready (set p x)
  result : ∀ p x, read.value (set p x) (ready p x) = repr x
  frame : ∀ p x d, d ≠ c → read.stakes (set p x) d = read.stakes p d
  write : ∀ p x, read.ready p →
    writes S c t (read.stakes p c) a (repr x) (read.stakes (set p x) c)

variable {c : Nat} {t : S.Vs.Ty} {a : Loc} {A P : Type}
theorem via_write_typed {w : World S} (h : Inv S w) (I : TypedPlaceMut S c t a A P) (p : P) (x : A)
    (hr : I.read.ready p) (o : Holding S.F)
    (own : w.own = join (I.read.stakes p) (join (S.gst (S.Vs.ghost (I.repr x))) o)) :
    (∃ m, Replace w.mem t a (I.repr x) (I.read.value p hr) m) ∧
    ∀ old m, Replace w.mem t a (I.repr x) old m →
      old = I.read.value p hr ∧
      Inv S ⟨m, join (I.read.stakes (I.set p x)) (join (S.gst (S.Vs.ghost old)) o)⟩ ∧
      observe m t a = some (I.repr x) := by
  have rd := via_read h I.read hr own
  obtain ⟨room,post⟩ := replace_step h (I.write p x hr) (I.frame p x) (I.typed x) own
  refine ⟨replace_exists rd room (I.typed x),?_⟩
  intro old m st
  have k := post _ _ st
  have back := via_read k I.read (I.ready p x) (o := join (S.gst (S.Vs.ghost old)) o) rfl
  rw [I.result] at back
  exact ⟨take_val st.choose_spec.1 rd,k,back⟩

-- Any semantic implementation can be restricted to a small indexed
-- representation closed under the selected writes. P need not be injective.
def PlaceMutImpl.restrict {Q : Type _} (J : PlaceMutImpl S c t a Q)
    (embed : P → Q) (repr : A → S.Vs.V) (ty : ∀ x, S.Vs.hasTy (repr x) t)
    (set : P → A → P) (closed : ∀ p x, J.set (embed p) (repr x) = embed (set p x)) :
    TypedPlaceMut S c t a A P where
  read := {
    stakes := fun p => J.stakes (embed p)
    ready := fun p => J.ready (embed p)
    value := fun p h => J.value (embed p) h
    load_ok := fun p h => J.load_ok (embed p) h }
  repr := repr
  typed := ty
  set := set
  ready p x := by
    change J.ready (embed (set p x))
    rw [← closed]; exact J.set_ready _ _
  result p x := by
    change J.value (embed (set p x)) _ = _
    have val : ∀ h, J.value (embed (set p x)) h = repr x := by
      rw [← closed]; exact fun _ => J.set_value _ _
    exact val _
  frame p x d hd := by
    change J.stakes (embed (set p x)) d = _
    rw [← closed]
    exact J.frame_keeps _ _ (J.set_frame _ _) d hd
  write p x hr := by
    change writes _ _ _ _ _ _ (J.stakes (embed (set p x)) c)
    rw [← closed]
    exact J.store_ok _ _ hr (ty x)
end Proverb.Machine

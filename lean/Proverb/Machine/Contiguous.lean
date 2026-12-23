/-
Contiguous typed allocations at layer 1. A uniform run can be initialized
without clearing a neighbouring record, even when all offsets coincide.
-/
import Proverb.Machine.HeapOps
import Proverb.Machine.StoreGuard

namespace Proverb.Machine.RunCells
variable {V : Values} {t : V.Ty} {base n i j : Nat} {b : Block V}

def atIndex (base width i : Nat) : Loc := ⟨⟨base, i * width⟩, i⟩

structure Layout (b : Block V) (t : V.Ty) (n : Nat) : Prop where
  size : b.size = n * V.size t
  align : V.align t ∣ b.align
  records : ∀ r ∈ b.recs, r.ty = t ∧ r.off = r.cell * V.size t ∧ r.cell < n

theorem fits_index (h : Layout b t n) (hi : i < n) : fits b t (i * V.size t) := by
  refine ⟨?_, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (V.align_dvd_size t) (Nat.dvd_mul_left _ i)), h.align⟩
  rw [h.size, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

private theorem apart (w : Nat) (e : i ≠ j) :
    i*w+w ≤ j*w ∨ j*w+w ≤ i*w := by
  rw [← Nat.succ_mul, ← Nat.succ_mul]
  rcases Nat.lt_or_gt_of_ne e with h | h
  · exact .inl (Nat.mul_le_mul_right _ h)
  · exact .inr (Nat.mul_le_mul_right _ h)

/-- Cells of the same width need not have the same type. A retagged
neighbour keeps its own type, ghost data and permission. -/
theorem untouched_of_width {w : Nat} (empty : b.find (i * w) i = none)
    {r : Rec V} (hr : r ∈ b.recs) (width : V.size r.ty = w) (off : r.off = r.cell * w) :
    Block.hit (atIndex base w i) w 1 r = false := by
  have ne : r.cell ≠ i := by
    intro e
    exact Block.find_none_key empty (List.mem_map.mpr ⟨r,hr,by simp [Rec.key,off,e]⟩)
  have dis := apart w ne
  simp [Block.hit, Block.over, Block.atRun, atIndex, off, width, ne, List.range_succ]
  omega

/-- The facts a single empty cell needs from a carve. The record map
only supplies widths and offsets. No block token or decoder is needed. -/
theorem storeGuard_of_carve
    (widths : ∀ r ∈ b.recs, V.size r.ty = V.size t ∧ r.off = r.cell * V.size t)
    (empty : b.find (i * V.size t) i = none)
    (bound : i * V.size t + V.size t ≤ b.size) (aligned : V.align t ∣ b.align) :
    storeGuard b t (atIndex base (V.size t) i) := by
  refine ⟨⟨bound, Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (V.align_dvd_size t) (Nat.dvd_mul_left _ i)), aligned⟩, ?_⟩
  intro off cell r found hit
  have hr := List.mem_of_find?_eq_some found
  obtain ⟨width, pos⟩ := widths r hr
  have miss := untouched_of_width (base := base) empty hr width pos
  have yes := (storeHits_iff _ _).mp hit
  rw [miss] at yes
  contradiction

/-- A store at an empty cell cannot hit any record in this carve. -/
theorem untouched (h : Layout b t n) (empty : b.find (i * V.size t) i = none)
    {r : Rec V} (hr : r ∈ b.recs) :
    Block.hit (atIndex base (V.size t) i) (V.size t) 1 r = false := by
  obtain ⟨ty, off, _⟩ := h.records r hr
  exact untouched_of_width empty hr (congrArg V.size ty) off

def put (b : Block V) (t : V.Ty) (i : Nat) (x : V.V) : Block V :=
  { b with bytes := b.write (i * V.size t) (V.encode x),
           recs := ⟨i * V.size t, i, t, V.ghost x⟩ :: b.recs }

theorem put_layout (h : Layout b t n) (hi : i < n) (x : V.V) :
    Layout (put b t i x) t n := by
  refine ⟨h.size,h.align,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨rfl,rfl,hi⟩
  · exact h.records r hr

theorem put_step {m : Mem V} (live : m.live base = some b)
    (h : Layout b t n) (hi : i < n) (empty : b.find (i * V.size t) i = none)
    {x : V.V} (hx : V.hasTy x t) :
    Step m (.store t (atIndex base (V.size t) i) x) .unit (m.set base (put b t i x)) := by
  let a := atIndex base (V.size t) i
  have no := fun r hr => untouched (base := base) h empty (r := r) hr
  have kept : b.kept a (V.size t) 1 = b.recs :=
    List.filter_eq_self.mpr fun r hr => by simp [a, no r hr]
  have st := Step.store m t a x b hx live (fits_index h hi) (by
    intro r hr hit
    rw [no r hr] at hit
    cases hit)
  rw [kept] at st
  exact st

theorem put_other {x : V.V} (hx : V.hasTy x t) (ne : i ≠ j) :
    (put b t i x).observe t (atIndex base (V.size t) j) =
      b.observe t (atIndex base (V.size t) j) := by
  have read : (put b t i x).read (j * V.size t) (V.size t) =
      b.read (j * V.size t) (V.size t) := by
    unfold Block.read Raw.Block.read
    apply List.map_congr_left
    intro k hk
    have bound := List.mem_range.mp hk
    have dis := apart (V.size t) ne
    simp only [put, Block.write, Raw.Block.write, V.encode_len _ _ hx]
    rw [ite_eq_right (by omega)]
  simp only [Block.observe, atIndex, read]
  simp [fits, Block.find, put, Block.isAt, ne]
  rfl

/-- A successful allocation and two actual stores from empty memory.
    The indices are arbitrary and may have equal byte offsets. -/
theorem reachable (hi : i < n) (hj : j < n) (ne : i ≠ j)
    {x y : V.V} (hx : V.hasTy x t) (hy : V.hasTy y t) :
    ∃ m₁ m₂ m₃ : Mem V,
      Step Mem.empty (.birth 0 (n * V.size t) (V.align t)) (.born 0) m₁ ∧
      Step m₁ (.store t (atIndex 0 (V.size t) i) x) .unit m₂ ∧
      Step m₂ (.store t (atIndex 0 (V.size t) j) y) .unit m₃ ∧
      observe m₃ t (atIndex 0 (V.size t) i) = some x ∧
      observe m₃ t (atIndex 0 (V.size t) j) = some y := by
  let start : Block V := Block.fresh 0 (n * V.size t) (V.align t)
  let first := put start t i x
  let both := put first t j y
  let m₁ := Mem.empty.grow start
  let m₂ := m₁.set 0 first
  let m₃ := m₂.set 0 both
  have shape : Layout start t n := ⟨rfl,Nat.dvd_refl _,by simp [start, Block.fresh]⟩
  have shape' := put_layout shape hi x
  have one : first.observe t (atIndex 0 (V.size t) i) = some x :=
    observe_store (fits_index shape hi) hx rfl (L := []) rfl rfl rfl
  have two : both.observe t (atIndex 0 (V.size t) j) = some y :=
    observe_store (fits_index shape' hj) hy rfl (L := first.recs) rfl rfl rfl
  refine ⟨m₁,m₂,m₃,Step.birth _ _ _ _ (V.align_pos t),
    put_step (b := start) rfl shape hi rfl hx,
    put_step (b := first) rfl shape' hj ?_ hy, ?_, two⟩
  · simp [first, put, start, Block.fresh, Block.find, Block.isAt, ne]
  · change both.observe t (atIndex 0 (V.size t) i) = some x
    rw [show both = put first t j y from rfl, put_other hy ne.symm]
    exact one

def clear (b : Block V) (t : V.Ty) (i : Nat) : Block V :=
  {b with recs := b.unrec (i * V.size t) i}

theorem clear_find :
    (clear b t i).find (i * V.size t) i = none := by
  apply List.find?_eq_none.mpr
  intro r hr
  simpa using (List.mem_filter.mp hr).2

theorem clear_other (ne : i ≠ j) :
    (clear b t i).observe t (atIndex base (V.size t) j) =
      b.observe t (atIndex base (V.size t) j) := by
  have eq (rs : List (Rec V)) :
      (rs.filter fun r => !Block.isAt (i * V.size t) i r).find? (Block.isAt (j * V.size t) j) =
        rs.find? (Block.isAt (j * V.size t) j) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      by_cases e : Block.isAt (i * V.size t) i r = true
      · have miss : Block.isAt (j * V.size t) j r = false := by
          simp [Block.isAt] at e
          simp [Block.isAt, e.2, ne]
        simp [e, miss, ih]
      · simp [e, List.find?_cons, ih]
  unfold Block.observe
  simp only [atIndex, Block.find, clear, Block.unrec, eq]
  rfl

/-- One iteration of growth. Source and target capacities can differ.
    The target must be empty even when the element could be copied.
    No copyability of the payload or of its nested claims is needed. -/
theorem move {m : Mem V} {src dst : Nat} {old new : Block V} {cap : Nat} {x : V.V}
    (diff : src ≠ dst) (ls : m.live src = some old) (ld : m.live dst = some new)
    (hs : Layout old t n) (hd : Layout new t cap) (si : i < n) (di : i < cap)
    (read : old.observe t (atIndex src (V.size t) i) = some x)
    (room : new.find (i * V.size t) i = none) :
    ∃ mid out : Mem V,
      Step m (.take t (atIndex src (V.size t) i)) (.val x) mid ∧
      Step mid (.store t (atIndex dst (V.size t) i) x) .unit out ∧
      out.live src = some (clear old t i) ∧ out.live dst = some (put new t i x) ∧
      Layout (clear old t i) t n ∧ Layout (put new t i x) t cap ∧
      observe out t (atIndex src (V.size t) i) = none ∧
      observe out t (atIndex dst (V.size t) i) = some x ∧
      ∀ j, i ≠ j →
        observe out t (atIndex src (V.size t) j) = observe m t (atIndex src (V.size t) j) ∧
        observe out t (atIndex dst (V.size t) j) = observe m t (atIndex dst (V.size t) j) := by
  let mid := m.set src (clear old t i)
  let out := mid.set dst (put new t i x)
  obtain ⟨_, _, _, dec⟩ := observe_parts read
  have hx := V.decode_ty _ _ _ _ dec
  have dmid : mid.live dst = some new := by
    simpa [mid, Mem.live, Mem.set, Ne.symm diff] using ld
  have os : out.live src = some (clear old t i) := by
    simp [out, mid, Mem.live, Mem.set, diff, clear, (Mem.live_some ls).2]
  have od : out.live dst = some (put new t i x) := by
    simp [out, Mem.live, Mem.set, put, (Mem.live_some ld).2]
  refine ⟨mid,out,Step.take _ _ _ _ old ls read,put_step dmid hd di room hx,os,od,
    ⟨hs.size,hs.align,fun r hr => hs.records r (List.mem_filter.mp hr).1⟩,
    put_layout hd di x,?_,?_,?_⟩
  · simp only [observe, atIndex, os, Option.bind_some]
    have fit : fits (clear old t i) t (i * V.size t) := fits_index (b := old) hs si
    simp [Block.observe,fit,clear_find]
  · simp only [observe, atIndex, od, Option.bind_some]
    exact observe_store (fits_index hd di) hx rfl (L := new.recs) rfl rfl rfl
  · intro j ne
    simp only [observe, atIndex, os, od, ls, ld, Option.bind_some]
    exact ⟨clear_other ne, put_other hx ne⟩

/-- The loop processes indices in ascending order. Each iteration is a
    pair of real machine steps. -/
inductive Moves (t : V.Ty) (src dst : Nat) (xs : Nat → V.V) :
    Nat → Mem V → Mem V → Prop where
  | nil m : Moves t src dst xs 0 m m
  | next {k m beforeMove mid out} :
      Moves t src dst xs k m beforeMove →
      Step beforeMove (.take t (atIndex src (V.size t) k)) (.val (xs k)) mid →
      Step mid (.store t (atIndex dst (V.size t) k) (xs k)) .unit out →
      Moves t src dst xs (k+1) m out

/-- Migration at unequal capacities. Preserve actual vacancy in the
    source, rather than relying on failure to decode a remaining record. -/
theorem grow {m : Mem V} {src dst : Nat} {old new : Block V} {cap : Nat}
    (diff : src ≠ dst) (ls : m.live src = some old) (ld : m.live dst = some new)
    (hs : Layout old t n) (hd : Layout new t cap) (xs : Nat → V.V)
    (len : Nat) (sn : len ≤ n) (dn : len ≤ cap)
    (read : ∀ k < len, old.observe t (atIndex src (V.size t) k) = some (xs k))
    (room : ∀ k < cap, new.find (k * V.size t) k = none) :
    ∃ out a b, Moves t src dst xs len m out ∧
      out.live src = some a ∧ out.live dst = some b ∧
      Layout a t n ∧ Layout b t cap ∧
      (∀ k < len, a.find (k * V.size t) k = none ∧
        b.observe t (atIndex dst (V.size t) k) = some (xs k)) ∧
      (∀ k, len ≤ k → a.observe t (atIndex src (V.size t) k) =
        old.observe t (atIndex src (V.size t) k)) ∧
      (∀ k, len ≤ k → k < cap → b.find (k * V.size t) k = none) := by
  induction len with
  | zero => exact ⟨m,old,new,.nil _,ls,ld,hs,hd,by simp,fun _ _ => rfl,fun k _ => room k⟩
  | succ i ih =>
    obtain ⟨pre,a,b,steps,sa,sb,la,lb,done,rest,holes⟩ :=
      ih (by omega) (by omega) (fun k hk => read k (by omega))
    have val := (rest i (Nat.le_refl i)).trans (read i (by omega))
    have free := holes i (Nat.le_refl i) (by omega)
    obtain ⟨mid,out,take,store,oa,ob,ha,hb,_,result,_⟩ :=
      move diff sa sb la lb (i := i) (by omega) (by omega) val free
    have ty := V.decode_ty _ _ _ _ (observe_parts val).2.choose_spec.2
    refine ⟨out,_,_,.next steps take store,oa,ob,ha,hb,?_,?_,?_⟩
    · intro k hk
      by_cases e : i = k
      · subst k
        simp only [observe, atIndex, ob, Option.bind_some] at result
        exact ⟨clear_find,result⟩
      obtain ⟨vacant,seen⟩ := done k (by omega)
      refine ⟨List.find?_eq_none.mpr ?_,(put_other ty e).trans seen⟩
      intro r hr
      exact List.find?_eq_none.mp vacant r (List.mem_filter.mp hr).1
    · intro k hk
      exact (clear_other (by omega : i ≠ k)).trans (rest k (by omega))
    · intro k hk bound
      have ne : i ≠ k := by omega
      simp only [put, Block.find, List.find?_cons]
      simp [Block.isAt, show (i == k) = false by simp [ne]]
      simpa [Block.find, Block.isAt] using holes k (by omega) bound

end Proverb.Machine.RunCells

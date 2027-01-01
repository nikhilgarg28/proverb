import Proverb.Machine.Coerce
import Proverb.Machine.ByteSequences
import Proverb.Machine.Corp

/-!
The record changes of RFC 0111 on an owned run. Both operations leave the
raw block, its allocation identity and its address alone. A coercion can
touch a subrange and preserves every ghost. A recast changes the cell
boundaries of a whole carve and replaces the records of the live prefix.
-/

namespace Proverb.Machine.OwnedCast
open Charter Proverb.Coerce

variable {V : Values} {s d : V.Ty} {b : Block V} {a : Loc} {n : Nat}

/-- Cell identity includes the logical index, also at stride zero. -/
def member (a : Loc) (stride n off cell : Nat) : Bool :=
  (List.range n).any fun i => off == a.addr.off + i * stride && cell == a.cell + i

theorem member_elem (a : Loc) (stride : Nat) {i : Nat} (h : i < n) :
    member a stride n (a.elem stride i).addr.off (a.elem stride i).cell = true := by
  exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr h, by simp [Loc.elem]⟩

theorem member_index (a : Loc) (stride n i : Nat) :
    member a stride n (a.elem stride i).addr.off (a.elem stride i).cell = true ↔ i < n := by
  refine ⟨fun h => ?_, member_elem _ _⟩
  obtain ⟨j, hj, same⟩ := List.any_eq_true.mp h
  simp [Loc.elem] at same
  exact same.2.symm ▸ List.mem_range.mp hj

def change (a : Loc) (stride n : Nat) (d : V.Ty) (r : Rec V) : Rec V :=
  if member a stride n r.off r.cell then {r with ty := d} else r

def coerceCells (b : Block V) (a : Loc) (n : Nat) (d : V.Ty) : Block V :=
  {b with recs := b.recs.map (change a (V.size d) n d)}

theorem coerce_find (off cell : Nat) :
    (coerceCells b a n d).find off cell =
      (b.find off cell).map fun r =>
        if member a (V.size d) n off cell then {r with ty := d} else r := by
  let f := change a (V.size d) n d
  have test : Block.isAt off cell ∘ f = Block.isAt off cell (Vs := V) := by
    funext r
    simp only [Function.comp_apply, f, change]
    split <;> rfl
  change (b.recs.map f).find? (Block.isAt off cell) = _
  rw [List.find?_map, test]
  unfold Block.find
  generalize he : b.recs.find? _ = r
  cases r with
  | none => rfl
  | some r =>
    have hr := List.find?_some he
    simp [Block.isAt] at hr
    simp [f, change, hr.1, hr.2]

theorem coerce_frame (l : Loc)
    (outside : member a (V.size d) n l.addr.off l.cell = false) (t : V.Ty) :
    (coerceCells b a n d).observe t l = b.observe t l := by
  simp [Block.observe, coerce_find, outside]
  <;> rfl

theorem coerce_holdings (S : Setting) (b : Block S.Vs) (d : S.Vs.Ty) (c : Nat) :
    blockRec S (coerceCells b a n d) c = blockRec S b c := by
  unfold blockRec coerceCells
  induction b.recs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, big_cons, ih, change]
    split <;> rfl

theorem coerce_empty {i : Nat} (size : V.size d = V.size s)
    (vacant : b.find (a.elem (V.size s) i).addr.off (a.elem (V.size s) i).cell = none) :
    (coerceCells b a n d).find (a.elem (V.size d) i).addr.off (a.elem (V.size d) i).cell = none := by
  rw [coerce_find, size, vacant]
  rfl

/-- Reading the destination at the very same location observes the
same parts. The initialized cell carries the source encoding and its
logical record. In particular the ghost need not be copyable. -/
theorem coerce_full {S : Basis} {e : PartEncoding S V} {A B : Shape S}
    (src : PartEncoding.Realizes e A s) (dst : PartEncoding.Realizes e B d)
    {x : A.Val} {y : B.Val} (same : Same A B x y)
    (size : V.size d = V.size s) (align : V.align d = V.align s)
    {i : Nat} (hi : i < n) (l : Loc) (atCell : l = a.elem (V.size s) i)
    (fit : fits b s l.addr.off)
    (stored : b.find l.addr.off l.cell = some ⟨l.addr.off, l.cell, s, V.ghost (src.repr x)⟩)
    (bytes : b.read l.addr.off (V.size s) = V.encode (src.repr x)) :
    (coerceCells b a n d).observe d l = some (dst.repr y) := by
  have inside : member a (V.size d) n l.addr.off l.cell = true := by
    rw [size, atCell]; exact member_elem a _ hi
  have fit' : fits (coerceCells b a n d) d l.addr.off := by
    simpa [fits, coerceCells, size, align] using fit
  rw [Block.observe, ite_eq_left fit', coerce_find, stored, Option.map_some, ite_eq_left inside]
  simp only [ite_true]
  change V.decode d (b.read _ _) _ = _
  rw [size, bytes]
  exact PartEncoding.read_as src dst same

/-- The two carves need not have the same number of cells. Take
out the old keys and rule out stale records at the new keys too. -/
def affected (a : Loc) (s d : V.Ty) (n m : Nat) (r : Rec V) : Bool :=
  member a (V.size s) n r.off r.cell || member a (V.size d) m r.off r.cell

def prefixRecs (a : Loc) (d : V.Ty) (g : V.G) (j : Nat) : List (Rec V) :=
  (List.range j).map fun i =>
    let l := a.elem (V.size d) i
    ⟨l.addr.off, l.cell, d, g⟩

def recast (b : Block V) (a : Loc) (s d : V.Ty) (g : V.G) (n m j : Nat) : Block V :=
  {b with recs := prefixRecs a d g j ++ b.recs.filter fun r => !affected a s d n m r}

variable {g : V.G} {m j : Nat}

theorem recast_storage :
    (recast b a s d g n m j).toBlock = b.toBlock ∧
    (recast b a s d g n m j).tag = b.tag := ⟨rfl, rfl⟩

theorem recast_holdings (S : Setting) (b : Block S.Vs) (s d : S.Vs.Ty)
    (x y : S.Vs.G) (plain : S.Vs.plain s = some x) (next : S.Vs.plain d = some y)
    (carve : ∀ r ∈ b.recs, affected a s d n m r = true → r.ty = s ∧ r.g = x) (c : Nat) :
    blockRec S (recast b a s d y n m j) c = blockRec S b c := by
  have old : big (b.recs.filter (affected a s d n m)) (fun r => S.gst r.g c) = empty := by
    apply big_copyable
    intro r hr
    obtain ⟨mem, hit⟩ := List.mem_filter.mp hr
    rw [(carve r mem hit).2]
    exact S.Vs.plain_copyable _ _ plain
  have new : big (prefixRecs a d y j) (fun r => S.gst r.g c) = empty := by
    apply big_copyable
    intro r hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact S.Vs.plain_copyable _ _ next
  simp only [blockRec, recast, big_append, new, unit_left]
  rw [big_split b.recs (affected a s d n m), old, unit_left]

/-- All live indices have exactly the target type and the target
plain ghost. The spare part of the new run has no live records. -/
theorem recast_find {i : Nat} (hi : i < m) :
    let l := a.elem (V.size d) i
    (recast b a s d g n m j).find l.addr.off l.cell =
      if i < j then some ⟨l.addr.off, l.cell, d, g⟩ else none := by
  intro l
  have cleared : (b.recs.filter fun r => !affected a s d n m r).find?
      (Block.isAt l.addr.off l.cell) = none := by
    apply List.find?_eq_none.mpr
    intro r hr h
    simp [Block.isAt] at h
    have miss := (List.mem_filter.mp hr).2
    simp [affected, h.1, h.2, l, member_elem a (V.size d) hi] at miss
  unfold Block.find recast
  rw [List.find?_append, cleared, Option.or_none]
  unfold prefixRecs
  rw [List.find?_map]
  have key : (Block.isAt l.addr.off l.cell (Vs := V) ∘ fun k =>
      (⟨(a.elem (V.size d) k).addr.off, (a.elem (V.size d) k).cell, d, g⟩ : Rec V)) =
      (fun k => i == k) := by
    funext k
    by_cases he : i = k
    · subst k; simp [Block.isAt, l]
    · apply Bool.eq_iff_iff.mpr
      simp [Block.isAt, l, Loc.elem, he, Ne.symm he]
  rw [key]
  by_cases h : i < j
  · have ok : (List.range j).find? (fun k => i == k) = some i := by
      cases he : (List.range j).find? (fun k => i == k) with
      | none => exact absurd (by simp) (List.find?_eq_none.mp he i (List.mem_range.mpr h))
      | some k => simp [eq_of_beq (List.find?_some he)]
    rw [ok, ite_eq_left h]
    rfl
  · have no : (List.range j).find? (fun k => i == k) = none := by
      exact List.find?_eq_none.mpr fun k hk eq =>
        h ((eq_of_beq eq).symm ▸ List.mem_range.mp hk)
    rw [no, ite_eq_right h]
    rfl

/-- The allocator may have given out a larger block, with other runs
on either side. Their records and therefore their observations stay. -/
theorem recast_frame (l : Loc) (cap : j ≤ m)
    (old : member a (V.size s) n l.addr.off l.cell = false)
    (new : member a (V.size d) m l.addr.off l.cell = false) :
    (recast b a s d g n m j).find l.addr.off l.cell = b.find l.addr.off l.cell := by
  have pre : (prefixRecs a d g j).find? (Block.isAt l.addr.off l.cell) = none := by
    apply List.find?_eq_none.mpr
    intro r hr h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simp [Block.isAt] at h
    rw [← h.1, ← h.2, member_elem a _ (Nat.lt_of_lt_of_le (List.mem_range.mp hi) cap)] at new
    contradiction
  unfold Block.find recast
  rw [List.find?_append, pre, Option.none_or]
  generalize b.recs = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : Block.isAt l.addr.off l.cell r = true
    · have miss : affected a s d n m r = false := by
        simp [Block.isAt] at h
        simp [affected, h.1, h.2, old, new]
      simp [miss, h]
    · cases hit : affected a s d n m r <;> simp [hit, h, ih]

/-- At a successful byte check every element has a result, including
a padding-tolerant reader. This conclusion needs no default value of B. -/
theorem reads_at {B : Type} (read : List AByte → Option B) (stride : Nat)
    {bs : List AByte} (ok : ByteSequences.valid read stride j bs) (i : Nat) (hi : i < j) :
    ∃ y, read (ByteSequences.part bs (i * stride) stride) = some y := by
  induction j generalizing bs i with
  | zero => omega
  | succ j ih =>
    obtain ⟨_, head, rest⟩ := ok
    cases i with
    | zero =>
      simp [ByteSequences.part]
      exact Option.isSome_iff_exists.mp head
    | succ i =>
      have tail := ih rest i (Nat.lt_of_succ_lt_succ hi)
      simpa [ByteSequences.part, List.drop_drop, Nat.succ_mul, Nat.add_comm] using tail

/-- The target reader can ignore padding. We prove a read from the
original source bytes, without equating them to a re-encoding of the
target. Capacity and initialized length are independent. -/
theorem recast_run {A B : Type} (src : Writer V s A) (dst : Reader V d B)
    {k : Nat} {xs : Nat → A}
    (source : ValueRun src.toReader b a k xs) (full : k ≤ n)
    (nonzero : 0 < V.size d)
    (capacity : n * V.size s = m * V.size d)
    (count : k * V.size s = j * V.size d)
    (space : a.addr.off + n * V.size s ≤ b.size) (aligned : b.aligned d a)
    (valid : ByteSequences.valid dst.read (V.size d) j (runBytes src.toReader k xs)) :
    j ≤ m ∧ (∀ i < j, ∃ y,
      dst.read (ByteSequences.part (runBytes src.toReader k xs) (i * V.size d) (V.size d)) = some y ∧
      (recast b a s d dst.g n m j).observe d (a.elem (V.size d) i) = some (dst.repr y)) ∧
    ∀ i, j ≤ i → i < m →
      let l := a.elem (V.size d) i
      (recast b a s d dst.g n m j).find l.addr.off l.cell = none := by
  have fitsCap : j ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ nonzero
    rw [← count, ← capacity]
    exact Nat.mul_le_mul_right _ full
  refine ⟨fitsCap, ?_, fun i spare hi => ?_⟩
  · intro i hi
    have inside : i * V.size d + V.size d ≤ k * V.size s := by
      rw [count, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have fit : fits (recast b a s d dst.g n m j) d (a.elem (V.size d) i).addr.off := by
      exact view_fits space (Nat.le_trans inside (Nat.mul_le_mul_right _ full)) aligned.1 aligned.2
    obtain ⟨y, hy⟩ := reads_at dst.read _ valid i hi
    refine ⟨y, hy, ?_⟩
    rw [Block.observe, ite_eq_left fit, recast_find (Nat.lt_of_lt_of_le hi fitsCap), ite_eq_left hi]
    simp only [ite_true]
    exact view_element (b := b) src dst source inside hy
  · intro l
    unfold l
    rw [recast_find hi, ite_eq_right (Nat.not_lt.mpr spare)]

end Proverb.Machine.OwnedCast

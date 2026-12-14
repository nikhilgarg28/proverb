/-
  RFC 0076. A single ledger carrier for all the types of a program.
  An observation records a location, a type and a slot snapshot. The
  identity is the origin and path, even for slots with no payload bytes.
  The observation carries no permissions held by the stored value.
-/
import Proverb.Identity
import Proverb.Partial

namespace Proverb.Partial.Heap
open Proverb.Charter

structure Schema where
  /-- One ledger asset for the program's heap (core.ghost.heap).
  Allocations differ by origin inside that asset. -/
  asset : Nat
  Ty : Type
  Snap : Ty → Type

structure Observation (s : Schema) where
  address : Nat
  ty : s.Ty
  state : Option (s.Snap ty)

/-- Shares are measured in units of one common denominator. A stake
records how many units it asserts at each identity and observation.
This makes even disagreeing joins total. Validity excludes them. -/
structure Stake (s : Schema) (den : Nat) where
  units : CellId → Observation s → Nat

variable {s : Schema} {den : Nat}

def add (a b : Stake s den) : Stake s den :=
  ⟨fun i o => a.units i o + b.units i o⟩

def Valid (a : Stake s den) : Prop :=
  ∀ i, (∀ o, a.units i o ≤ den) ∧
    ∀ x y, 0 < a.units i x → 0 < a.units i y → x = y

instance heapCharter : Charter (Stake s den) where
  join := add
  valid := Valid
  empty := ⟨fun _ _ => 0⟩
  comm a b := by simp [add, Nat.add_comm]
  assoc a b c := by simp [add, Nat.add_assoc]
  unit a := by simp [add]
  valid_part a b h := by
    intro i
    obtain ⟨bound, agree⟩ := h i
    constructor
    · intro o
      exact Nat.le_trans (Nat.le_add_right _ _) (bound o)
    · intro x y hx hy
      apply agree x y
      · exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _)
  valid_empty := by simp [Valid]

/-- Only the ghost model tests snapshot equality. -/
noncomputable def one (i : CellId) (o : Observation s) (n : Nat) : Stake s den :=
  by
    classical
    exact ⟨fun j p => if i = j ∧ o = p then n else 0⟩

theorem split (i : CellId) (o : Observation s) (m n : Nat) :
    one (den := den) i o (m+n) = join (one i o m) (one i o n) := by
  unfold join heapCharter add one
  congr 1
  funext j p
  by_cases h : i = j ∧ o = p <;> simp [h]

theorem agreement {i : CellId} {x y : Observation s} {m n : Nat}
    (hm : 0 < m) (hn : 0 < n)
    (h : valid (join (one (den := den) i x m) (one i y n))) :
    x = y ∧ m + n ≤ den := by
  obtain ⟨bound, agree⟩ := h i
  have same := agree x y (by simp [Charter.join, add, one]; omega) (by simp [Charter.join, add, one]; omega)
  subst y
  exact ⟨rfl, by simpa [Charter.join, add, one] using bound x⟩

theorem valid_one (i : CellId) (o : Observation s) (n : Nat) (b : n ≤ den) :
    valid (one (den := den) i o n) := by
  intro j
  constructor
  · intro y
    simp [one]
    split <;> omega
  · intro x y hx hy
    simp [one] at hx hy
    split at hx <;> split at hy <;> simp_all

/-- A competing read can always witness an attempt to change an
observation with only part of the authority. -/
theorem fraction_cannot_change (i : CellId) (x y : Observation s)
    {n : Nat} (hn : 0 < n) (smaller : n < den) (different : x ≠ y) :
    ¬ (∀ f : Stake s den, valid (join (one i x n) f) → valid (join (one i y n) f)) := by
  intro update
  have initial : valid (join (one (den := den) i x n) (one i x (den-n))) := by
    rw [← split]
    exact valid_one _ _ _ (by omega)
  exact different (agreement hn (Nat.sub_pos_of_lt smaller) (update _ initial)).1.symm

/-- In particular, the observations may be identical at zero stride.
Authority over two different paths still composes at full fraction. -/
theorem disjoint (i j : CellId) (distinct : i ≠ j) (x y : Observation s) :
    valid (join (one (den := den) i x den) (one j y den)) := by
  intro k
  by_cases eq : i = k
  · have ne : j ≠ k := fun h => distinct (eq.trans h.symm)
    simpa [Charter.join, add, one, ne] using valid_one i x den (Nat.le_refl _) k
  · simpa [Charter.join, add, one, eq] using valid_one j y den (Nat.le_refl _) k

/-- A full share excludes every positive frame at the same identity.
A frame can still own another identity at exactly the same address. -/
theorem isolated {i : CellId} {x : Observation s} {f : Stake s den}
    (pos : 0 < den) (h : valid (join (one i x den) f)) (y : Observation s) :
    f.units i y = 0 := by
  obtain ⟨bound, agree⟩ := h i
  have atX := bound x
  simp [Charter.join, add, one] at atX
  by_cases hy : 0 < f.units i y
  · have same := agree x y (by simp [Charter.join, add, one]; omega) (by simp [Charter.join, add, one]; omega)
    subst y
    omega
  · omega

/-- The frame premise of Update. The storage operation separately checks
the old and new contents and that it preserves the cell's location. -/
private theorem frame {i : CellId} (x y : Observation s) (pos : 0 < den)
    (f : Stake s den) (h : valid (join (one i x den) f)) :
    valid (join (one i y den) f) := by
  intro j
  by_cases e : i = j
  · subst j
    have zero := isolated pos h
    constructor
    · intro p
      simp [Charter.join, add, one, zero]
      split <;> omega
    · intro a b ha hb
      simp [Charter.join, add, one, zero] at ha hb
      split at ha <;> split at hb <;> simp_all
  · simpa [Charter.join, add, one, e] using h j

variable {t u : s.Ty}

def key (x : Cell α) : CellId := ⟨x.origin, [x.index]⟩

def observed (t : s.Ty) (x : Cell (s.Snap t)) : Observation s :=
  ⟨x.address, t, x.state⟩

noncomputable def deed (t : s.Ty) (x : Cell (s.Snap t)) : Stake s den :=
  one (key x) (observed t x) x.units

/-- The machine heap as observed through the program's snapshot types.
A missing cell is distinct from a present cell whose slot is empty. -/
abbrev Contents (s : Schema) := CellId → Option (Observation s)

/-- Agreement for a portion of the heap asset, including any framed
shares. The stored value, not the observation, owns its resources. -/
def Agrees (h : Contents s) (a : Stake s den) : Prop :=
  ∀ i o, 0 < a.units i o → h i = some o

/-- The sealed one-cell permission is just the existing heap deed.
Even a borrowed fraction fixes the tag and the exact payload. -/
theorem storage_ref (h : Contents s) (x : Cell (s.Snap t)) (f : Stake s den)
    (pos : 0 < x.units) (ok : Agrees h (join (deed t x) f)) :
    h (key x) = some (observed t x) := by
  apply ok
  simp [deed, Charter.join, add, one]
  omega

/-- Restoring the slot changes only this identity, even when another
cell occupies the same byte address. The final state is the actual
returned slot. It need not have the original tag. -/
theorem storage_mut (h : Contents s) (x : Cell (s.Snap t)) (f : Stake s den)
    (ex : Exclusive den x) (ok : Agrees h (join (deed t x) f))
    (v : valid (join (deed t x) f)) (final : Option (s.Snap t)) :
    let y := { x with state := final }
    let h' := fun i => if i = key x then some (observed t y) else h i
    h (key x) = some (observed t x) ∧
    h' (key x) = some (observed t y) ∧
    valid (join (deed t y) f) ∧ Agrees h' (join (deed t y) f) ∧
    ∀ j, j ≠ key x → h' j = h j := by
  classical
  intro y h'
  have start := storage_ref h x f (ex.1.symm ▸ ex.2) ok
  have same : key y = key x := rfl
  have full : y.units = den := ex.1
  unfold deed at v
  rw [ex.1] at v
  refine ⟨start, ?_, ?_, ?_, ?_⟩
  · simp [h']
  · unfold deed
    rw [same, full]
    exact frame _ _ ex.2 f v
  · intro i o present
    by_cases hit : i = key x
    · subst i
      have zero := isolated ex.2 v o
      simp [deed, Charter.join, add, one, same, zero] at present
      have eq : observed t y = o := by
        apply Classical.byContradiction
        intro ne
        simp [ne] at present
      simp [h', eq]
    · have rest : 0 < f.units i o := by
        simpa [deed, Charter.join, add, one, same, Ne.symm hit] using present
      simp only [h', ite_eq_right hit]
      exact ok _ _ (Nat.lt_of_lt_of_le rest (Nat.le_add_left _ _))
  · intro j different
    simp [h', different]

/-- Two distinct allocations can own full shares on this same asset,
even if their addresses and cell indices coincide. -/
theorem different_origins (x : Cell (s.Snap t)) (y : Cell (s.Snap u))
    (distinct : x.origin ≠ y.origin) (ex : Exclusive den x) (ey : Exclusive den y) :
    valid (join (deed (den := den) t x) (deed u y)) := by
  unfold deed
  rw [ex.1, ey.1]
  apply disjoint
  exact fun h => distinct (congrArg CellId.origin h)

theorem fractions_agree (x y : Cell (s.Snap t)) (same : key x = key y)
    (hx : 0 < x.units) (hy : 0 < y.units)
    (h : valid (join (deed (den := den) t x) (deed t y))) :
    Compatible den x y := by
  unfold deed at h
  rw [same] at h
  obtain ⟨e, bound⟩ := agreement hx hy h
  simp [key] at same
  simp [observed] at e
  exact ⟨same.1, same.2, e.1, e.2, hx, hy, bound⟩

theorem halves (x : Cell (s.Snap t)) (ex : Exclusive (2*n) x) :
    deed (den := 2*n) t x = join (deed t (share x n)) (deed t (share x n)) := by
  change one (key x) (observed t x) x.units = join
    (one (key x) (observed t x) n) (one (key x) (observed t x) n)
  rw [ex.1, Nat.two_mul, split]

/-- Interpretation of the two library constructors in std::mem.
A fraction alone is data. The deed supplies the units it names.
Cross multiplication avoids rounding when a ledger cannot represent
a requested fraction. -/
structure Frac where
  numerator : Nat
  denominator : Nat

namespace Frac

def whole : Frac := ⟨1, 1⟩
def half : Frac := ⟨1, 2⟩

def Describes (f : Frac) (den : Nat) (x : Cell α) : Prop :=
  0 < f.denominator ∧ 0 < x.units ∧ x.units ≤ den ∧
    f.denominator * x.units = f.numerator * den

theorem whole_iff : whole.Describes den x ↔ Exclusive den x := by
  simp only [Describes, whole, Exclusive, Nat.one_mul]
  omega

theorem half_iff : half.Describes den x ↔ 0 < x.units ∧ 2 * x.units = den := by
  simp only [Describes, half, Nat.one_mul]
  omega

theorem half_cannot_write (h : half.Describes den x) : ¬ Exclusive den x := by
  rw [half_iff] at h
  unfold Exclusive
  omega

theorem split_whole (x : Cell (s.Snap t)) (h : whole.Describes (2*n) x) :
    half.Describes (2*n) (share x n) ∧
    deed (den := 2*n) t x = join (deed t (share x n)) (deed t (share x n)) := by
  have ex := whole_iff.mp h
  refine ⟨half_iff.mpr ⟨?_, rfl⟩, halves x ex⟩
  change 0 < n
  have := ex.2
  omega

end Frac

/-- Shared arguments may alias, even at fraction one. Distinct observations
imply distinct stakes, so only that branch needs Validate-two. The result
says nothing about owning the sum of the two fractions. -/
theorem borrowed_observation {led : Ledger (Stake s den)} (inv : Inv led)
    (x : Cell (s.Snap t)) (y : Cell (s.Snap u)) (same : key x = key y)
    (hx : 0 < x.units) (hy : 0 < y.units)
    (first : deed t x ∈ led s.asset) (second : deed u y ∈ led s.asset) :
    observed t x = observed u y := by
  apply Classical.byContradiction
  intro different
  have apart : deed (den := den) t x ≠ deed u y := by
    intro h
    have atX := congrArg (fun a => a.units (key y) (observed t x)) h
    simp [deed, one, same, Ne.symm different] at atX
    exact (Nat.ne_of_gt hx) atX
  have both := validate_two_borrowed inv first second apart
  unfold deed at both
  rw [same] at both
  exact different (agreement hx hy both).1

/-- At one logical identity and fraction the entire storage description
agrees, including the tag and the exact payload. No equality or decidable
comparison on the payload is required from the program. -/
theorem borrowed_same {led : Ledger (Stake s den)} (inv : Inv led)
    {f : Frac} (x y : Cell (s.Snap t)) (same : key x = key y)
    (hx : f.Describes den x) (hy : f.Describes den y)
    (first : deed t x ∈ led s.asset) (second : deed t y ∈ led s.asset) : x = y := by
  have obs := borrowed_observation inv x y same hx.2.1 hy.2.1 first second
  have units := Nat.eq_of_mul_eq_mul_left hx.1 (hx.2.2.2.trans hy.2.2.2.symm)
  cases x
  cases y
  simp [key] at same
  simp [observed] at obs
  simp only at units
  simp [same, units, obs]

/-- A single exclusive deed can be inspected twice. Treating those two
reads as separately owned shares would contradict validity. -/
theorem exclusive_self_join_invalid (x : Cell (s.Snap t)) (ex : Exclusive den x) :
    ¬valid (join (deed (den := den) t x) (deed t x)) := by
  intro both
  have pos : 0 < x.units := ex.1.symm ▸ ex.2
  exact no_other_share ex (fractions_agree x x rfl pos pos both)

theorem split_halves (x : Cell (s.Snap t)) (ex : Exclusive (2*n) x)
    (w : World (Stake s (2*n))) (rest : List (Stake s (2*n)))
    (owned : (w.ledger s.asset).Perm (deed t x :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset (deed t (share x n) :: deed t (share x n) :: rest) } := by
  apply WorldStep.split
  rwa [← halves x ex]

theorem join_halves (x : Cell (s.Snap t)) (ex : Exclusive (2*n) x)
    (w : World (Stake s (2*n))) (rest : List (Stake s (2*n)))
    (owned : (w.ledger s.asset).Perm (deed t (share x n) :: deed t (share x n) :: rest)) :
    WorldStep w { w with ledger := w.ledger.set s.asset (deed t x :: rest) } := by
  have step := WorldStep.merge w s.asset (deed t (share x n)) (deed t (share x n)) rest owned
  rwa [← halves x ex] at step

variable (w : World (Stake s den)) (rest : List (Stake s den))

/-- Update cannot touch another identity or move the cell. The premises
of each operation below also fix the new typed state. -/
private theorem replace (x : Cell (s.Snap t)) (y : Cell (s.Snap u))
    (ex : Exclusive den x) (ey : Exclusive den y)
    (same : key x = key y) (_ : x.address = y.address)
    (owned : (w.ledger s.asset).Perm (deed t x :: rest)) :
    WorldStep w { w with ledger := w.ledger.set s.asset (deed u y :: rest) } := by
  apply WorldStep.update w s.asset (deed t x) (deed u y) rest owned
  unfold deed
  rw [ex.1, ey.1, same]
  exact frame _ _ ex.2

theorem write (x : Cell (s.Snap t)) (ex : Exclusive den x)
    (empty : x.state = none) (v : s.Snap t)
    (owned : (w.ledger s.asset).Perm (deed t x :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (deed t (writeCell x ex empty v) :: rest) } :=
  replace w rest x _ ex ex rfl rfl owned

theorem take (x : Cell (s.Snap t)) (ex : Exclusive den x)
    (full : x.state.isSome) (owned : (w.ledger s.asset).Perm (deed t x :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (deed t (takeCell x ex full).2 :: rest) } :=
  replace w rest x _ ex ex rfl rfl owned

variable {a : Layout (s.Snap t)} {b : Layout (s.Snap u)}

theorem finish (p : Conversion a b) (x : Cell (s.Snap t)) (ex : Exclusive den x)
    (v : s.Snap t) (hv : x.state = some v) (ready : p.full v)
    (owned : (w.ledger s.asset).Perm (deed t x :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (deed u (finishCell p x ex v hv ready) :: rest) } :=
  replace w rest x _ ex ex rfl rfl owned

theorem reopen (p : Conversion a b) (x : Cell (s.Snap u)) (ex : Exclusive den x)
    (v : s.Snap u) (hv : x.state = some v)
    (owned : (w.ledger s.asset).Perm (deed u x :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (deed t (openCell p x ex v hv) :: rest) } :=
  replace w rest x _ ex ex rfl rfl owned

variable {n : Nat}

/-- Lookup uses the region identity and the logical offset. No division
by a byte stride is involved, including for a zero-sized element. -/
def position (base : Site) (n : Nat) (id : CellId) : Option (Fin n) :=
  match id.path with
  | [k] => if h : id.origin = base.origin ∧ base.index ≤ k ∧ k < base.index + n
           then some ⟨k - base.index, by omega⟩ else none
  | _ => none

theorem position_cell (r : StorageRange α n) (l : Layout α) (i : Fin n) :
    position r.base n (key (r.cell l i)) = some i := by
  simp [position, key, StorageRange.cell, i.isLt]

/-- Recovered at a member identity, exactly the deed of the
corresponding cell. The stake is empty at all other identities. -/
noncomputable def region (t : s.Ty) (l : Layout (s.Snap t))
    (r : StorageRange (s.Snap t) n) : Stake s den :=
  ⟨fun id =>
    match position r.base n id with
    | none => fun _ => 0
    | some i => (one (den := den) id (observed t (r.cell l i)) r.units).units id⟩

theorem region_cell (r : StorageRange (s.Snap t) n) (i : Fin n) :
    let id := key (r.cell a i)
    (region (den := den) t a r).units id = (deed (den := den) t (r.cell a i)).units id := by
  simp only [region, position_cell]
  rfl

/-- A borrowed observation is visible in the ledger even when both
arguments denote the same physical deed. This is membership, not a
partition of the ledger into two pieces. -/
private theorem visible {all : List (Stake s den)} {p : Stake s den}
    {j : CellId} {o : Observation s} (member : p ∈ all)
    (pos : 0 < p.units j o) : 0 < (sum all).units j o := by
  induction all with
  | nil => cases member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (ih tail) (Nat.le_add_left _ _)

/-- The same identity observed in two borrowed regions has the same
location, payload type and exact slot state, even if the regions start
at different indices or the payloads have zero size. -/
theorem borrowed_region_cell {led : Ledger (Stake s den)} (inv : Inv led)
    (r : StorageRange (s.Snap t) n) {m : Nat} (q : StorageRange (s.Snap u) m)
    (i : Fin n) (j : Fin m) (same : key (r.cell a i) = key (q.cell b j))
    (hr : 0 < r.units) (hq : 0 < q.units)
    (left : region t a r ∈ led s.asset) (right : region u b q ∈ led s.asset) :
    observed t (r.cell a i) = observed u (q.cell b j) := by
  apply (inv s.asset (key (r.cell a i))).2
  · apply visible left
    simpa [region, position_cell, one] using hr
  · rw [same]
    apply visible right
    simpa [region, position_cell, one] using hq

/-- The snapshot of a StorageRange is the ordered list with a length
bound. Equality of backing addresses alone is insufficient. Fractions
may differ. Two empty intervals also agree. -/
theorem borrowed_region_same {led : Ledger (Stake s den)} (inv : Inv led)
    (r q : StorageRange (s.Snap t) n)
    (origin : r.base.origin = q.base.origin) (start : r.base.index = q.base.index)
    (hr : 0 < r.units) (hq : 0 < q.units)
    (left : region t a r ∈ led s.asset) (right : region t a q ∈ led s.asset) :
    r.state = q.state := by
  funext i
  have common : key (r.cell a i) = key (q.cell a i) := by
    simp [key, StorageRange.cell, origin, start]
  have result := borrowed_region_cell inv r q i i common hr hq left right
  simp [observed, StorageRange.cell] at result
  exact result.2

theorem zero_region (r : StorageRange (s.Snap t) 0) :
    region (den := den) t a r = empty := by
  have no (id : CellId) : position r.base 0 id = none := by
    cases position r.base 0 id with
    | none => rfl
    | some i => exact Fin.elim0 i
  simp [region, no, Charter.empty]

section Partition

variable {m : Nat}

/-- Partition a range at any element boundary. The offset of the
suffix changes both the logical index and the physical address. -/
def rangeHead (r : StorageRange α (m+n)) : StorageRange α m :=
  ⟨r.base, r.units, fun i => r.state (Fin.castAdd n i)⟩

def rangeTail (l : Layout α) (r : StorageRange α (m+n)) : StorageRange α n :=
  ⟨⟨r.base.origin, r.base.index + m, r.base.address + l.size * m⟩,
    r.units, fun i => r.state (Fin.natAdd m i)⟩

theorem prefix_cell (l : Layout α) (r : StorageRange α (m+n)) (i : Fin m) :
    (rangeHead r).cell l i = r.cell l (Fin.castAdd n i) := rfl

theorem suffix_cell (l : Layout α) (r : StorageRange α (m+n)) (i : Fin n) :
    (rangeTail l r).cell l i = r.cell l (Fin.natAdd m i) := by
  simp [rangeTail, StorageRange.cell, Nat.mul_add, Nat.add_assoc]

/-- A split is disjoint even for a zero-sized payload and for a range
whose first logical index is nonzero. Empty pieces contribute no stake. -/
theorem partition (r : StorageRange (s.Snap t) (m+n)) :
    region (den := den) t a r = join (region t a (rangeHead r)) (region t a (rangeTail a r)) := by
  change Stake.mk (region (den := den) t a r).units = Stake.mk (fun i o =>
    (region (den := den) t a (rangeHead r)).units i o + (region (den := den) t a (rangeTail a r)).units i o)
  congr 1
  funext id obs
  rcases id with ⟨origin, _ | ⟨k, _ | ⟨j, path⟩⟩⟩
  · simp [region, position]
  · by_cases left : origin = r.base.origin ∧ r.base.index ≤ k ∧ k < r.base.index + m
    · have whole : origin = r.base.origin ∧ r.base.index ≤ k ∧ k < r.base.index + (m+n) := by omega
      have right : ¬(origin = r.base.origin ∧ r.base.index+m ≤ k ∧ k < r.base.index+m+n) := by omega
      simp only [region, position, show (rangeHead r).base = r.base from rfl,
        show (rangeTail a r).base = ⟨r.base.origin, r.base.index+m, r.base.address+a.size*m⟩ from rfl,
        dite_eq_left whole, dite_eq_left left, dite_eq_right right, Nat.add_zero, prefix_cell]
      rfl
    · by_cases right : origin = r.base.origin ∧ r.base.index+m ≤ k ∧ k < r.base.index+m+n
      · have whole : origin = r.base.origin ∧ r.base.index ≤ k ∧ k < r.base.index + (m+n) := by omega
        have eq : (⟨k - r.base.index, by omega⟩ : Fin (m+n)) =
            Fin.natAdd m (⟨k - (r.base.index+m), by omega⟩ : Fin n) := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          omega
        simp only [region, position, show (rangeHead r).base = r.base from rfl,
          show (rangeTail a r).base = ⟨r.base.origin, r.base.index+m, r.base.address+a.size*m⟩ from rfl,
          dite_eq_left whole, dite_eq_right left, dite_eq_left right, Nat.zero_add, suffix_cell, eq]
        rfl
      · have whole : ¬(origin = r.base.origin ∧ r.base.index ≤ k ∧ k < r.base.index + (m+n)) := by omega
        simp [region, position, rangeHead, rangeTail, left, whole, right]
  · simp [region, position]

theorem split_range (r : StorageRange (s.Snap t) (m+n))
    (owned : (w.ledger s.asset).Perm (region t a r :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (region t a (rangeHead r) :: region t a (rangeTail a r) :: rest) } := by
  apply WorldStep.split
  rwa [← partition r]

theorem join_range (r : StorageRange (s.Snap t) (m+n))
    (owned : (w.ledger s.asset).Perm (region t a (rangeHead r) :: region t a (rangeTail a r) :: rest)) :
    WorldStep w { w with ledger := w.ledger.set s.asset (region t a r :: rest) } := by
  have step := WorldStep.merge w s.asset _ _ rest owned
  rwa [← partition r] at step

/-- Reassemble ranges after the pieces were independently changed.
Address adjacency alone cannot authorize this operation. -/
def appendStates (l : StorageRange α m) (r : StorageRange α n) : StorageRange α (m+n) :=
  ⟨l.base, l.units, Fin.addCases l.state r.state⟩

def Adjacent (layout : Layout α) (l : StorageRange α m) (r : StorageRange α n) : Prop :=
  r.base = ⟨l.base.origin, l.base.index + m, l.base.address + layout.size * m⟩ ∧
  r.units = l.units

theorem partition_roundtrip (layout : Layout α) (r : StorageRange α (m+n)) :
    appendStates (rangeHead r) (rangeTail layout r) = r := by
  change StorageRange.mk r.base r.units _ = StorageRange.mk r.base r.units r.state
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => simp [rangeHead]
  | right i => simp [rangeTail]

theorem append_head (l : StorageRange α m) (r : StorageRange α n) :
    rangeHead (appendStates l r) = l := by
  simp [appendStates, rangeHead]

theorem append_tail (layout : Layout α) (l : StorageRange α m) (r : StorageRange α n)
    (ok : Adjacent layout l r) : rangeTail layout (appendStates l r) = r := by
  simp [appendStates, rangeTail, ← ok.1, ← ok.2]

theorem append_range (l : StorageRange (s.Snap t) m) (r : StorageRange (s.Snap t) n)
    (ok : Adjacent a l r)
    (owned : (w.ledger s.asset).Perm (region t a l :: region t a r :: rest)) :
    WorldStep w { w with ledger := w.ledger.set s.asset (region t a (appendStates l r) :: rest) } := by
  apply join_range
  rwa [append_head, append_tail _ _ _ ok]

theorem different_index (layout : Layout α) (l : StorageRange α m) (r : StorageRange α n)
    (notNext : r.base.index ≠ l.base.index + m) : ¬ Adjacent layout l r := by
  intro h
  exact notNext (congrArg Site.index h.1)

theorem different_origin (layout : Layout α) (l : StorageRange α m) (r : StorageRange α n)
    (mismatch : r.base.origin ≠ l.base.origin) : ¬ Adjacent layout l r := by
  intro h
  have same := congrArg Site.origin h.1
  exact mismatch same

theorem different_share (layout : Layout α) (l : StorageRange α m) (r : StorageRange α n)
    (mismatch : r.units ≠ l.units) : ¬ Adjacent layout l r :=
  fun h => mismatch h.2

/-- A one-element interval holds precisely the deed for its first
cell. This uses the logical path even when all addresses coincide. -/
theorem singleton_region (r : StorageRange (s.Snap t) 1) :
    region (den := den) t a r = deed t (r.cell a 0) := by
  change Stake.mk (region (den := den) t a r).units = Stake.mk (deed (den := den) t (r.cell a 0)).units
  congr 1
  funext id
  by_cases h : id = key (r.cell a 0)
  · subst id
    exact region_cell r 0
  · have absent : position r.base 1 id = none := by
      rcases id with ⟨origin, _ | ⟨k, _ | ⟨j, path⟩⟩⟩
      · rfl
      · simp [key, StorageRange.cell] at h
        have outside : ¬ (origin = r.base.origin ∧ r.base.index ≤ k ∧ k < r.base.index + 1) := by
          rintro ⟨e, lo, hi⟩
          exact h e (by omega)
        simp [position, outside]
      · rfl
    funext obs
    simp [region, absent, deed, one, Ne.symm h]

theorem split_first (r : StorageRange (s.Snap t) (1+n))
    (owned : (w.ledger s.asset).Perm (region t a r :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (deed t (r.cell a (Fin.castAdd n (0 : Fin 1))) :: region t a (rangeTail a r) :: rest) } := by
  have step := split_range w rest r owned
  rwa [singleton_region, prefix_cell] at step

theorem split_last (r : StorageRange (s.Snap t) (n+1))
    (owned : (w.ledger s.asset).Perm (region t a r :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset
        (region t a (rangeHead r) :: deed t (r.cell a (Fin.last n)) :: rest) } := by
  have step := split_range w rest r owned
  rw [singleton_region, suffix_cell] at step
  exact step

end Partition

private theorem region_frame (r : StorageRange (s.Snap t) n)
    (q : StorageRange (s.Snap u) n) (ex : r.Owned den) (ey : q.Owned den)
    (same : r.base = q.base) (_ : a.size = b.size)
    (f : Stake s den) (h : valid (join (region t a r) f)) :
    valid (join (region u b q) f) := by
  intro j
  have hj := h j
  have hf := (valid_part _ _ (show valid (join f (region t a r)) by rw [comm]; exact h))
  simp only [Charter.join, add, region, ← same, ex.1, ey.1] at hj ⊢
  cases hp : position r.base n j with
  | none => simpa [hp] using hj
  | some i =>
    let x := observed t (r.cell a i)
    let y := observed u (q.cell b i)
    have old : valid (join (one j x den) f) := by
      intro k
      by_cases e : j = k
      · subst k
        simpa only [hp, Charter.join, add, x] using hj
      · simpa [Charter.join, add, one, e] using hf k
    simpa only [hp, Charter.join, add, y] using frame x y ex.2 f old j

private theorem replace_range (r : StorageRange (s.Snap t) n)
    (q : StorageRange (s.Snap u) n) (ex : r.Owned den) (ey : q.Owned den)
    (same : r.base = q.base) (bySize : a.size = b.size)
    (owned : (w.ledger s.asset).Perm (region t a r :: rest)) :
    WorldStep w { w with ledger := w.ledger.set s.asset (region u b q :: rest) } := by
  apply WorldStep.update w s.asset (region t a r) (region u b q) rest owned
  exact region_frame r q ex ey same bySize

/-- A shared range loan fixes every tag and payload at its own logical
offset. The statement includes nonzero starting positions, zero stride
and the unique empty sequence. -/
theorem storage_slice (h : Contents s) (r : StorageRange (s.Snap t) n) (f : Stake s den)
    (pos : 0 < r.units) (ok : Agrees h (join (region t a r) f)) :
    ∀ i : Fin n, h (key (r.cell a i)) = some (observed t (r.cell a i)) := by
  intro i
  apply ok
  simp [Charter.join, add, region, position_cell, one]
  omega

/-- Returning the exclusive slice replaces precisely its ordered
observations, including any newly filled or vacated slots. -/
def returnSlice (h : Contents s) (r : StorageRange (s.Snap t) n)
    (l : Layout (s.Snap t)) (j : CellId) : Option (Observation s) :=
  match position r.base n j with
  | some i => some (observed t (r.cell l i))
  | none => h j

theorem storage_slice_mut (h : Contents s) (r : StorageRange (s.Snap t) n)
    (f : Stake s den) (ex : r.Owned den) (ok : Agrees h (join (region t a r) f))
    (v : valid (join (region t a r) f)) (final : Fin n → Option (s.Snap t)) :
    let q := { r with state := final }
    let h' := returnSlice h q a
    (∀ i, h (key (r.cell a i)) = some (observed t (r.cell a i))) ∧
    (∀ i, h' (key (r.cell a i)) = some (observed t (q.cell a i))) ∧
    valid (join (region t a q) f) ∧ Agrees h' (join (region t a q) f) ∧
    ∀ j, position r.base n j = none → h' j = h j := by
  intro q h'
  have pos : 0 < r.units := ex.1.symm ▸ ex.2
  have fresh := region_frame (b := a) r q ex ex rfl rfl f v
  have same : q.base = r.base := rfl
  refine ⟨storage_slice h r f pos ok, ?_, fresh, ?_, ?_⟩
  · intro i
    simp only [h', returnSlice, same, position_cell]
  · intro j o present
    cases hp : position r.base n j with
    | none =>
      simp only [h', returnSlice, same, hp]
      apply ok
      simpa only [Charter.join, add, region, same, hp] using present
    | some i =>
      have atI : 0 < (join (region t a q) f).units j (observed t (q.cell a i)) := by
        simp [Charter.join, add, region, one, same, hp, show q.units = r.units from rfl]
        omega
      simp only [h', returnSlice, same, hp, (fresh j).2 _ _ atI present]
  · intro j hp
    simp only [h', returnSlice, same, hp]

theorem finish_range (p : Conversion a b) (r : StorageRange (s.Snap t) n)
    (ex : r.Owned den) (xs : Fin n → s.Snap t) (h : r.Holds xs) (full : ∀ i, p.full (xs i))
    (owned : (w.ledger s.asset).Perm (region t a r :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset (region u b (r.finishRange p ex xs h full) :: rest) } :=
  replace_range w rest r _ ex ex rfl p.size_eq owned

theorem open_range (p : Conversion a b) (r : StorageRange (s.Snap u) n)
    (ex : r.Owned den) (ys : Fin n → s.Snap u) (h : r.Holds ys)
    (owned : (w.ledger s.asset).Perm (region u b r :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset (region t a (r.openRange p ex ys h) :: rest) } :=
  replace_range w rest r _ ex ex rfl p.size_eq.symm owned

/-- An initialized prefix and its spare suffix describe one block. The
block owner remains separate and linear throughout this operation. -/
noncomputable def block (t : s.Ty) (l : Layout (s.Snap t))
    (r : Reserve (s.Snap t)) : Stake s den :=
  let states := r.live.map some ++ r.spare
  region t l (n := states.length) ⟨⟨r.block, 0, r.address⟩, den, states.get⟩

theorem commit_same_stake (r : Reserve (s.Snap t)) (vs : List (s.Snap t)) (h : Ready r vs) :
    block (den := den) t a (commit r vs h) = block t a r := by
  let all := fun (xs : List (Option (s.Snap t))) =>
    region (den := den) t a (n := xs.length) ⟨⟨r.block, 0, r.address⟩, den, xs.get⟩
  exact congrArg all (commit_spec r vs h).2.2.2.2.2

private theorem ofFn_region (base : Site) (xs : Fin n → Option (s.Snap t)) :
    region (den := den) t a (n := (List.ofFn xs).length) ⟨base, den, (List.ofFn xs).get⟩ =
      region t a ⟨base, den, xs⟩ := by
  have get : ∀ (ys : List (Option (s.Snap t))) (h : ys.length = n),
      region (den := den) t a (n := ys.length) ⟨base, den, ys.get⟩ =
      region t a (n := n) ⟨base, den, fun i => ys.get (Fin.cast h.symm i)⟩ := by
    intro ys h
    subst n
    rfl
  rw [get _ (List.length_ofFn (f := xs))]
  have same : (fun i : Fin n => (List.ofFn xs).get (Fin.cast (List.length_ofFn (f := xs)).symm i)) = xs := by
    funext i
    simp
  rw [same]

/-- Restore the exact final slot list at the old offsets. This changes
only the spare range, so it also permits returning a range with holes.
A later commit still needs the full prefix and empty suffix. -/
theorem restore_spare (r : Reserve (s.Snap t)) (updated : Fin r.spare.length → Option (s.Snap t))
    (pos : 0 < den) (owned : (w.ledger s.asset).Perm (region t a (r.slots a den) :: rest)) :
    WorldStep w { w with
      ledger := w.ledger.set s.asset (region t a ((r.release updated).slots a den) :: rest) } := by
  let slots := r.slots a den
  have after : region (den := den) t a ((r.release updated).slots a den) =
      region t a { slots with state := updated } := ofFn_region slots.base updated
  rw [after]
  exact replace_range w rest slots _ (r.slots_owned a pos) ⟨rfl, pos⟩ rfl rfl owned

end Proverb.Partial.Heap

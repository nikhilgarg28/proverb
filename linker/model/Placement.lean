import Std

/-! File offsets within one permission arena. Natural-number endpoints model
checked host arithmetic: overflow on conversion or addition rejects a row.
The decoder sorts by start and validates each arena independently. -/
namespace ProverbLink

structure Extent where
  start : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def Extent.stop (e : Extent) := e.start + e.capacity

def validate (limit cursor : Nat) : List Extent → Bool
  | [] => true
  | e :: rest =>
    decide (cursor ≤ e.start ∧ 0 < e.capacity ∧ e.stop ≤ limit) &&
    validate limit e.stop rest

theorem bounds {limit cursor : Nat} {xs : List Extent}
    (ok : validate limit cursor xs = true) (e : Extent) (mem : e ∈ xs) :
    cursor ≤ e.start ∧ 0 < e.capacity ∧ e.stop ≤ limit := by
  induction xs generalizing cursor with
  | nil => simp at mem
  | cons head rest ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1
    · obtain ⟨lower, positive, upper⟩ := ih ok.2 tail
      exact ⟨Nat.le_trans ok.1.1 (Nat.le_trans (Nat.le_add_right _ _) lower), positive, upper⟩

theorem disjoint {limit cursor : Nat} {xs : List Extent}
    (ok : validate limit cursor xs = true) :
    xs.Pairwise (fun a b => a.stop ≤ b.start) := by
  induction xs generalizing cursor with
  | nil => exact .nil
  | cons head rest ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .cons (fun b mem => (bounds ok.2 b mem).1) (ih ok.2)

-- The snapshot reader accepts exactly the three ELF protection classes.
-- Placement lookup uses the class requested by the current input section.
structure ArenaRow where
  flags : Nat
  owner : Nat
  extent : Extent

def reusable (r : ArenaRow) (flags owner size alignment : Nat) : Bool :=
  decide (4 ≤ r.flags ∧ r.flags ≤ 6 ∧ r.flags = flags ∧ r.owner = owner ∧
    0 < size ∧ size ≤ r.extent.capacity ∧ 0 < alignment ∧ r.extent.start % alignment = 0)

theorem reuse_matches_request {r : ArenaRow} {flags owner size alignment : Nat}
    (ok : reusable r flags owner size alignment = true) :
    (flags = 4 ∨ flags = 5 ∨ flags = 6) ∧ r.owner = owner ∧ r.flags = flags ∧
      size ≤ r.extent.capacity ∧ r.extent.start % alignment = 0 := by
  simp only [reusable, decide_eq_true_eq] at ok
  obtain ⟨lo, hi, cls, sameOwner, _, capacity, _, aligned⟩ := ok
  exact ⟨by omega, sameOwner, cls, capacity, aligned⟩

def arenaBase (flags : Nat) : Nat := 4096 + (flags - 4) * 268435456

theorem distinct_arenas_disjoint {a b : ArenaRow}
    (first : 4 ≤ a.flags) (order : a.flags < b.flags)
    (bounded : a.extent.stop ≤ 268435456) :
    arenaBase a.flags + a.extent.stop ≤ arenaBase b.flags + b.extent.start := by
  unfold arenaBase
  omega

-- A page has equal-sized slots. The positive class width is shared by all
-- live allocations until the last one is released.
def slot (width index : Nat) : Extent := ⟨index * width, width⟩

theorem slots_disjoint {width first second : Nat} (ordered : first < second) :
    (slot width first).stop ≤ (slot width second).start := by
  simpa [slot, Extent.stop, Nat.succ_mul] using Nat.mul_le_mul_right width ordered

theorem slot_in_bounds {width index count limit : Nat}
    (inside : index < count) (fits : count * width ≤ limit) :
    (slot width index).stop ≤ limit :=
  Nat.le_trans (slots_disjoint inside) fits

theorem slot_aligned (width index : Nat) : (slot width index).start % width = 0 := by
  simp [slot]

-- Model a checked byte writer independently of executable formats. The
-- payload has exactly n bytes; addresses outside the destination keep their
-- old value, even when the written byte equals the old one.
def patch (image : Nat → UInt8) (limit start n : Nat) (payload : Fin n → UInt8) :
    Option (Nat → UInt8) :=
  if start + n ≤ limit then
    some fun i => if h : start ≤ i ∧ i - start < n then payload ⟨i - start, h.2⟩ else image i
  else none

theorem patch_rejects {image : Nat → UInt8} {limit start n : Nat} {payload : Fin n → UInt8}
    (outside : limit < start + n) : patch image limit start n payload = none := by
  simp [patch, Nat.not_le_of_lt outside]

theorem patch_frame {image written : Nat → UInt8} {limit start n i : Nat}
    {payload : Fin n → UInt8} (ok : patch image limit start n payload = some written)
    (outside : i < start ∨ start + n ≤ i) : written i = image i := by
  unfold patch at ok
  split at ok
  · cases ok
    simp only [dite_eq_right_iff]
    intro h
    omega
  · contradiction

theorem patch_writes {image written : Nat → UInt8} {limit start n : Nat}
    {payload : Fin n → UInt8} (ok : patch image limit start n payload = some written)
    (i : Fin n) : written (start + i.val) = payload i := by
  unfold patch at ok
  split at ok
  · cases ok
    simp [i.isLt]
  · contradiction

def copyFrom (prior image : Nat → UInt8) (priorLimit imageLimit oldStart newStart n : Nat) :
    Option (Nat → UInt8) :=
  if oldStart + n ≤ priorLimit then
    patch image imageLimit newStart n (fun i => prior (oldStart + i.val))
  else none

-- The key is the vector of inputs to relocation, including virtual addresses.
-- File offsets on either side are independent of that key.
theorem copyFrom_matches_render {Inputs : Type} {n : Nat}
    {prior image : Nat → UInt8} {priorLimit imageLimit oldStart newStart : Nat}
    (render : Inputs → Fin n → UInt8) {oldInputs newInputs : Inputs}
    (readable : oldStart + n ≤ priorLimit) (sameInputs : oldInputs = newInputs)
    (audited : ∀ i : Fin n, prior (oldStart + i.val) = render oldInputs i) :
    copyFrom prior image priorLimit imageLimit oldStart newStart n =
      patch image imageLimit newStart n (render newInputs) := by
  have payload : (fun i : Fin n => prior (oldStart + i.val)) = render newInputs := by
    funext i
    rw [audited i, sameInputs]
  simp [copyFrom, readable, payload]

-- The decoder certifies a partial map from output positions to input bytes.
-- The remaining output bytes are fixed by the unchanged link metadata.
def overlay (sources : Nat → Option Nat) (before input : Nat → UInt8) (i : Nat) : UInt8 :=
  match sources i with
  | some j => input j
  | none => before i

theorem overlay_matches_render {sources : Nat → Option Nat}
    {oldInput newInput fixed previous : Nat → UInt8}
    (audited : previous = overlay sources fixed oldInput) :
    overlay sources previous newInput = overlay sources fixed newInput := by
  subst previous
  funext i
  cases h : sources i <;> simp [overlay, h]

-- A retained extent contains the new section followed by zero padding.
-- The same write handles both growth and shrinkage within the extent.
def slotPayload {size room : Nat} (payload : Fin size → UInt8) (i : Fin room) : UInt8 :=
  if h : i.val < size then payload ⟨i.val, h⟩ else 0

theorem retained_slot_padding {image written : Nat → UInt8} {limit start room size : Nat}
    {payload : Fin size → UInt8}
    (ok : patch image limit start room (slotPayload payload) = some written)
    (i : Fin room) (tail : size ≤ i.val) : written (start + i.val) = 0 := by
  rw [patch_writes ok i]
  simp [slotPayload, Nat.not_lt_of_ge tail]

theorem retained_slot_frame {image written : Nat → UInt8} {limit start room size i : Nat}
    {payload : Fin size → UInt8}
    (ok : patch image limit start room (slotPayload payload) = some written)
    (outside : i < start ∨ start + room ≤ i) : written i = image i :=
  patch_frame ok outside

-- Reclassification is permitted only when there are no live owners.
def reclassify (live : List Nat) (newWidth : Nat) : Option Nat :=
  if live.isEmpty && newWidth > 0 then some newWidth else none

theorem reclassify_empty {live : List Nat} {width selected : Nat}
    (ok : reclassify live width = some selected) : live = [] ∧ selected = width := by
  cases live <;> simp_all [reclassify] <;> split at ok <;> simp_all

#guard validate 64 0 [⟨0, 16⟩, ⟨32, 32⟩]
#guard !validate 64 0 [⟨0, 17⟩, ⟨16, 32⟩]
#guard !validate 64 0 [⟨0, 0⟩]
#guard !validate 64 0 [⟨48, 32⟩]
-- ARM64 B/BL's sign bit belongs to its 26-bit word displacement.
def branchTarget (site field : Int) : Int :=
  if field < 33554432 then site + 4 * field
  else site - 4 * (67108864 - field)

theorem branch26_exact (site target field : Int)
    (width : 0 ≤ field ∧ field < 67108864) :
    branchTarget site field = target ↔
      ((0 ≤ target - site ∧ target - site = 4 * field) ∨
       (target < site ∧ site - target = 4 * (67108864 - field))) ∧
      -134217728 ≤ target - site ∧ target - site ≤ 134217724 := by
  unfold branchTarget
  split <;> omega

theorem branch26_unique (site a b : Int)
    (ha : 0 ≤ a ∧ a < 67108864) (hb : 0 ≤ b ∧ b < 67108864)
    (same : branchTarget site a = branchTarget site b) : a = b := by
  unfold branchTarget at same
  split at same <;> split at same <;> omega

end ProverbLink

-- The Rust reader checks these same 400 pairs after authenticating their
-- actual on-disk representation. Keep this fixture generated by the model.
def main : IO Unit := do
  let mut results := ""
  let starts := [0, 1, 15, 16, (2^28 : Nat) - 1]
  let sizes := [0, 1, 2, 16]
  for a in starts do
    for n in sizes do
      for b in starts do
        for m in sizes do
          let x : ProverbLink.Extent := ⟨a, n⟩
          let y : ProverbLink.Extent := ⟨b, m⟩
          let ordered := if a ≤ b then [x, y] else [y, x]
          results := results.push (if ProverbLink.validate (2^28) 0 ordered then '1' else '0')
  IO.println results

import Proverb.CoreSpec.Run

/-! The Core heap as a partial map from block identities to sequences.
This is storage, before deciding which cells carry a value. In particular,
nothing in these lemmas licenses reading an uninitialized scalar. -/
namespace Reference.Validity.Storage
open Proverb.CoreSpec.Run

-- spec: core.dyn.state
def block (h : Heap) (i : Nat) : Option (List Cell) :=
  h.blocks[i]?.join.map Array.toList

/-- Frame condition common to all single-block changes, including
everything outside the block map. -/
-- spec: core.dyn.state core.dyn.steps
def Preserved (before after : Heap) (k : Nat) : Prop :=
  { before with blocks := after.blocks } = after ∧
  ∀ i, i ≠ k → block before i = block after i

/-- The identifier chosen by the implementation is fresh. Requiring
freshness leaves the choice of identifier out of the specification. -/
-- spec: core.dyn.steps core.dyn.state
theorem allocate (h : Heap) (cs : List Cell) :
    ∃ l next, alloc cs h = .ok (l, next) ∧ l.off = 0 ∧ block h l.block = none ∧
      block next l.block = some cs ∧ Preserved h next l.block := by
  refine ⟨⟨h.blocks.size, 0⟩, {h with blocks := h.blocks.push (some cs.toArray)},
    rfl, rfl, ?_, ?_, rfl, ?_⟩
  · simp [block, Option.join]
  · simp [block, Option.join]
  · intro i hi
    simp [block, Array.getElem?_push, hi]

-- spec: core.dyn.steps
theorem empty_local (h : Heap) (n : Nat) :
    ∃ l next cs, alloc (List.replicate n .empty) h = .ok (l, next) ∧
      l.off = 0 ∧ block h l.block = none ∧ block next l.block = some cs ∧
      cs.length = n ∧ (∀ c ∈ cs, c = .empty) ∧ Preserved h next l.block := by
  obtain ⟨l, next, run, off, fresh, data, same⟩ := allocate h (List.replicate n .empty)
  exact ⟨_, _, _, run, off, fresh, data, List.length_replicate, by simp, same⟩

-- spec: core.dyn.steps core.dyn.state
theorem release (h : Heap) (l : Loc) (live : block h l.block ≠ none) :
    ∃ next, free l h = .ok ((), next) ∧ block next l.block = none ∧
      Preserved h next l.block := by
  obtain ⟨b, found⟩ : ∃ b, h.blocks[l.block]? = some (some b) := by
    unfold block at live
    cases v : h.blocks[l.block]? with
    | none => simp [v] at live
    | some b => cases b <;> simp_all [Option.join]
  have bound := (Array.getElem?_eq_some_iff.mp found).choose
  refine ⟨{ h with blocks := h.blocks.set! l.block none }, ?_, ?_, rfl, ?_⟩
  · change ((match h.blocks[l.block]? with
      | some (some _) => set {h with blocks := h.blocks.set! l.block none}
      | _ => stuck "a free of a freed block") : M Unit) h = _
    rw [found]
    rfl
  · simp [block, bound, Option.join]
  · intro i hi
    simp [block, Ne.symm hi]

/-- No demand on the representation of inactive variant cells. This
lemma describes moving the raw sequence of cells only. -/
-- spec: core.dyn.steps core.dyn.state
private theorem span (b : Array Cell) (off n : Nat) (ok : off + n ≤ b.size) :
    (List.range n).map (fun i => b[off + i]!) = (b.toList.drop off).take n := by
  apply List.ext_getElem
  · simp; omega
  intro i hi hj
  simp at hi
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      Array.getElem_toList, getElem!_pos b _ (by omega)]

-- spec: core.dyn.steps core.dyn.stuck core.dyn.state
theorem read_storage (h : Heap) (l : Loc) (n : Nat) :
    readCells l n h =
      match block h l.block with
      | none => .error (Stop.stuck "a freed or unallocated block")
      | some cells =>
        if l.off + n ≤ cells.length then .ok ((cells.drop l.off).take n, h)
        else .error (Stop.stuck "a read P outside its block") := by
  change ((do
    let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
    if l.off + n > b.size then stuck "a read P outside its block"
    pure ((List.range n).map fun i => b[l.off + i]!)) : M (List Cell)) h = _
  unfold block
  cases h.blocks[l.block]? with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some b =>
      by_cases fits : l.off + n ≤ b.size
      · simp [Option.join, fits, Nat.not_lt.mpr fits, span b l.off n fits]
        <;> rfl
      · simp [Option.join, fits, Nat.lt_of_not_ge fits]
        <;> rfl

-- spec: core.dyn.stuck core.dyn.steps
theorem read_after_free (h : Heap) (l : Loc) (live : block h l.block ≠ none) :
    ∃ next, free l h = .ok ((), next) ∧ ∀ off n,
      readCells ⟨l.block, off⟩ n next = .error (Stop.stuck "a freed or unallocated block") := by
  obtain ⟨next, run, gone, _⟩ := release h l live
  refine ⟨_, run, fun off n => ?_⟩
  rw [read_storage]
  simp [gone]

/-- Fold invariant for the implementation's in-place cell updates.
The part already traversed is part of the preserved prefix. -/
-- spec: core.dyn.steps core.dyn.state
private theorem overwrite (off : Nat) (cs front tail : List Cell) (start : Nat)
    (atStart : front.length = off + start) (fits : cs.length ≤ tail.length) :
    (cs.zipIdx start).foldl (fun b (c, i) => b.set! (off + i) c) (front ++ tail).toArray =
      (front ++ cs ++ tail.drop cs.length).toArray := by
  induction cs generalizing front tail start with
  | nil => simp
  | cons c cs ih =>
    cases tail with
    | nil => simp at fits
    | cons old tail =>
      have put : (front ++ old :: tail).toArray.set! (off + start) c =
          ((front ++ [c]) ++ tail).toArray := by
        rw [← Array.toList_inj, Array.toList_set!]
        simp [atStart]
      simp only [List.zipIdx_cons, List.foldl_cons, put]
      rw [ih (front ++ [c]) tail (start + 1) (by simp [atStart, Nat.add_assoc]) (by simpa using fits)]
      simp

-- spec: core.dyn.steps core.dyn.state
theorem store (h : Heap) (l : Loc) (cs old : List Cell)
    (live : block h l.block = some old) (fits : l.off + cs.length ≤ old.length) :
    ∃ next, writeCells l cs h = .ok ((), next) ∧ Preserved h next l.block ∧
      block next l.block =
        some (old.take l.off ++ cs ++ old.drop (l.off + cs.length)) := by
  obtain ⟨b, found, rfl⟩ : ∃ b, h.blocks[l.block]? = some (some b) ∧ b.toList = old := by
    unfold block at live
    cases v : h.blocks[l.block]? with
    | none => simp [v] at live
    | some b => cases b <;> simp_all [Option.join]
  let new := cs.zipIdx.foldl (fun b (c, i) => b.set! (l.off + i) c) b
  have bound := (Array.getElem?_eq_some_iff.mp found).choose
  refine ⟨{h with blocks := h.blocks.set! l.block (some new)}, ?_, ⟨rfl, ?_⟩, ?_⟩
  · change ((do
      let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
      if l.off + cs.length > b.size then stuck "a write P outside its block"
      let b := cs.zipIdx.foldl (fun b (c, i) => b.set! (l.off + i) c) b
      set {h with blocks := h.blocks.set! l.block (some b)}) : M Unit) h = _
    have ok : ¬ l.off + cs.length > b.size := by simpa using Nat.not_lt.mpr fits
    simp only [found, ok, ↓reduceIte]
    rfl
  · intro i hi
    simp [block, Ne.symm hi]
  · have hfront := List.length_take_of_le (show l.off ≤ b.toList.length by omega)
    have update := overwrite l.off cs (b.toList.take l.off) (b.toList.drop l.off) 0
      hfront (by rw [List.length_drop]; omega)
    rw [List.take_append_drop, Array.toArray_toList, List.drop_drop] at update
    simp [block, bound, Option.join, new, update]

-- spec: core.dyn.steps core.dyn.state
theorem read_after_write (h : Heap) (l : Loc) (cs old : List Cell)
    (live : block h l.block = some old) (fits : l.off + cs.length ≤ old.length) :
    ∃ next, writeCells l cs h = .ok ((), next) ∧ Preserved h next l.block ∧
      readCells l cs.length next = .ok (cs, next) := by
  obtain ⟨next, run, frame, contents⟩ := store h l cs old live fits
  refine ⟨next, run, frame, ?_⟩
  rw [read_storage, contents]
  have front := List.length_take_of_le (show l.off ≤ old.length by omega)
  have enough : l.off + cs.length ≤
      (old.take l.off ++ cs ++ old.drop (l.off + cs.length)).length := by
    simp only [List.length_append, front]
    omega
  simp only [enough, ↓reduceIte]
  rw [List.append_assoc]
  have drop (suffix : List Cell) : (old.take l.off ++ suffix).drop l.off = suffix := by
    simpa only [front] using List.drop_left (l₁ := old.take l.off) (l₂ := suffix)
  rw [drop, List.take_left]

-- spec: core.dyn.stuck core.dyn.steps
theorem invalid_write (h : Heap) (l : Loc) (cs : List Cell)
    (bad : ¬ ∃ old, block h l.block = some old ∧ l.off + cs.length ≤ old.length) :
    ∃ why, writeCells l cs h = .error (.stuck why) := by
  change ∃ why, ((do
    let some (some b) := h.blocks[l.block]? | stuck "a freed or unallocated block"
    if l.off + cs.length > b.size then stuck "a write P outside its block"
    let b := cs.zipIdx.foldl (fun b (c, i) => b.set! (l.off + i) c) b
    set {h with blocks := h.blocks.set! l.block (some b)}) : M Unit) h =
      Except.error (Stop.stuck why)
  unfold block at bad
  cases eq : h.blocks[l.block]? with
  | none => exact ⟨_, rfl⟩
  | some entry =>
    cases entry with
    | none => exact ⟨_, rfl⟩
    | some b =>
      have outside : l.off + cs.length > b.size := by
        apply Classical.byContradiction
        intro inside
        exact bad ⟨b.toList, by simp [eq, Option.join], by simp; omega⟩
      simp only [outside, ↓reduceIte]
      exact ⟨_, rfl⟩

/-- On the domain of cell transfers the only preconditions are a
live block and enough room. The output relation deliberately forgets
diagnostic text. The frame and cell effects follow separately from store. -/
-- spec: core.dyn.stuck core.dyn.steps
theorem write_iff (h : Heap) (l : Loc) (cs : List Cell) :
    (∃ next, writeCells l cs h = .ok ((), next)) ↔
      ∃ old, block h l.block = some old ∧ l.off + cs.length ≤ old.length := by
  constructor
  · rintro ⟨next, ok⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨why, fail⟩ := invalid_write h l cs bad
    rw [fail] at ok
    contradiction
  · rintro ⟨old, live, fits⟩
    obtain ⟨next, run, _⟩ := store h l cs old live fits
    exact ⟨next, run⟩

end Reference.Validity.Storage

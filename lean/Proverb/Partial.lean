/-
  Structural semantics for RFCs 0075–0077. The front end must separately
  check nominal designation and visibility. The observer includes logical
  resources even when the corresponding value has zero machine words.
-/
namespace Proverb.Partial

structure Image where
  cells : List (Option Nat)
  held : List Nat
  cleanup : List Nat
  deriving DecidableEq, Repr

def Image.append (a b : Image) : Image :=
  ⟨a.cells ++ b.cells, a.held ++ b.held, a.cleanup ++ b.cleanup⟩

def Clean (a : Image) : Prop := a.held = [] ∧ a.cleanup = []

theorem clean_append {a b : Image} (ha : Clean a) (hb : Clean b) :
    Clean (a.append b) := by
  simp [Clean, Image.append, ha.1, ha.2, hb.1, hb.2]

structure Layout (α : Type) where
  size : Nat
  align : Nat
  observe : α → Image

def Layout.slot (a : Layout α) : Layout (Option α) :=
  ⟨a.size, a.align, fun
    | none => ⟨List.replicate a.size none, [], []⟩
    | some x => a.observe x⟩

def roundUp (x n : Nat) : Nat := (x + n - 1) / n * n

def Layout.pair (a : Layout α) (b : Layout β) : Layout (α × β) :=
  let align := max a.align b.align
  let offset := roundUp a.size b.align
  let size := roundUp (offset + b.size) align
  -- The image records payloads in order. Alignment gaps have no value.
  ⟨size, align, fun (x, y) => (a.observe x).append (b.observe y)⟩

def images (xs : List Image) : Image := xs.foldr Image.append ⟨[], [], []⟩

theorem images_clean {xs : List Image} (h : ∀ x ∈ xs, Clean x) : Clean (images xs) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    exact clean_append (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

def Layout.array (a : Layout α) (n : Nat) : Layout (Fin n → α) :=
  ⟨n * a.size, a.align, fun xs => images ((List.finRange n).map (fun i => a.observe (xs i)))⟩

/-- A certificate must preserve both layout and observed contents, not merely size.
    Its fields include the two inverse laws and the disposal side condition. -/
structure Conversion {α β : Type} (a : Layout α) (b : Layout β) where
  full : α → Prop
  empty : α → Prop
  finish : (x : α) → full x → β
  opened : β → α
  opened_full : ∀ y, full (opened y)
  fin_opened : ∀ y, finish (opened y) (opened_full y) = y
  opened_fin : ∀ x h, opened (finish x h) = x
  size_eq : a.size = b.size
  align_eq : a.align = b.align
  image_eq : ∀ x h, b.observe (finish x h) = a.observe x
  empty_clean : ∀ x, empty x → Clean (a.observe x)

namespace Conversion

def same (a : Layout α) : Conversion a a where
  full _ := True
  empty x := Clean (a.observe x)
  finish x _ := x
  opened x := x
  opened_full _ := trivial
  fin_opened _ := rfl
  opened_fin _ _ := rfl
  size_eq := rfl
  align_eq := rfl
  image_eq _ _ := rfl
  empty_clean _ h := h

def slot (b : Layout β) : Conversion b.slot b where
  full x := x.isSome
  empty x := x = none
  finish x h := x.get h
  opened := some
  opened_full _ := rfl
  fin_opened _ := rfl
  opened_fin x h := by cases x <;> simp_all
  size_eq := rfl
  align_eq := rfl
  image_eq x h := by cases x with
    | none => contradiction
    | some _ => rfl
  empty_clean x h := by subst x; exact ⟨rfl,rfl⟩

variable {a : Layout α} {b : Layout β} {c : Layout γ} {d : Layout δ}

/-- Tuples and designated structs both fold over fields in declaration order. -/
def pair (p : Conversion a b) (q : Conversion c d) : Conversion (a.pair c) (b.pair d) where
  full x := p.full x.1 ∧ q.full x.2
  empty x := p.empty x.1 ∧ q.empty x.2
  finish x h := (p.finish x.1 h.1, q.finish x.2 h.2)
  opened y := (p.opened y.1, q.opened y.2)
  opened_full y := ⟨p.opened_full y.1, q.opened_full y.2⟩
  fin_opened y := by simp [p.fin_opened, q.fin_opened]
  opened_fin x h := by simp [p.opened_fin, q.opened_fin]
  size_eq := by simp [Layout.pair, p.size_eq, p.align_eq, q.size_eq, q.align_eq]
  align_eq := by simp [Layout.pair, p.align_eq, q.align_eq]
  image_eq x h := by simp [Layout.pair, p.image_eq, q.image_eq]
  empty_clean x h := clean_append (p.empty_clean _ h.1) (q.empty_clean _ h.2)

def array (p : Conversion a b) (n : Nat) : Conversion (a.array n) (b.array n) where
  full xs := ∀ i, p.full (xs i)
  empty xs := ∀ i, p.empty (xs i)
  finish xs h i := p.finish (xs i) (h i)
  opened ys i := p.opened (ys i)
  opened_full ys i := p.opened_full (ys i)
  fin_opened ys := funext fun i => p.fin_opened (ys i)
  opened_fin xs h := funext fun i => p.opened_fin (xs i) (h i)
  size_eq := by simp [Layout.array, p.size_eq]
  align_eq := p.align_eq
  image_eq xs h := by simp [Layout.array, p.image_eq]
  empty_clean xs h := by
    apply images_clean
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact p.empty_clean _ (h i)

theorem opened_image (p : Conversion a b) (y : β) :
    a.observe (p.opened y) = b.observe y := by
  rw [← p.image_eq (p.opened y) (p.opened_full y), p.fin_opened]

end Conversion

/-- A place in a held region. The slot index still distinguishes elements
    when their addresses coincide. The surrounding hold supplies exclusion
    and does not grant the loan any additional authority. -/
structure Site where
  origin : Nat
  index : Nat
  address : Nat
  deriving DecidableEq

inductive Access where
  | shared
  | exclusive
  deriving DecidableEq

structure Place (α : Type) where
  site : Site
  mode : Access
  value : α

namespace Place

/-- A transition inside an existing hold. A shared loan cannot change the
    snapshot, and neither mode can replace the root or change access mode. -/
def Step (x y : Place α) : Prop :=
  y.site = x.site ∧ y.mode = x.mode ∧ (x.mode = .shared → y.value = x.value)

def element (a : Layout α) (x : Place (Fin n → α)) (i : Fin n) : Place α :=
  ⟨⟨x.site.origin, x.site.index + i.val, x.site.address + a.size * i.val⟩,
    x.mode, x.value i⟩

theorem distinct_elements (a : Layout α) (x : Place (Fin n → α))
    (i j : Fin n) (h : i ≠ j) : (element a x i).site ≠ (element a x j).site := by
  intro eq
  have e := congrArg Site.index eq
  exact h (Fin.ext (Nat.add_left_cancel e))

end Place

namespace Conversion

variable {a : Layout α} {b : Layout β}

/-- The loan uses the existing place. These functions describe logical
    snapshots at entry and release, including the final mutable payload. -/
def lend (p : Conversion a b) (x : Place α) (h : p.full x.value) : Place β :=
  ⟨x.site, x.mode, p.finish x.value h⟩

def restore (p : Conversion a b) (y : Place β) : Place α :=
  ⟨y.site, y.mode, p.opened y.value⟩

theorem lend_image (p : Conversion a b) (x : Place α) (h : p.full x.value) :
    b.observe (p.lend x h).value = a.observe x.value :=
  p.image_eq _ h

theorem restore_lend (p : Conversion a b) (x : Place α) (h : p.full x.value) :
    p.restore (p.lend x h) = x := by
  simp [lend, restore, p.opened_fin]

/-- The child place may be released only along a valid step. The parent
    remains full and observes the child's final holdings and cleanup. -/
theorem release (p : Conversion a b) (x : Place α) (h : p.full x.value)
    (y : Place β) (step : (p.lend x h).Step y) :
    x.Step (p.restore y) ∧ p.full (p.restore y).value ∧
    a.observe (p.restore y).value = b.observe y.value ∧
    p.lend (p.restore y) (p.opened_full y.value) = y := by
  refine ⟨⟨step.1, step.2.1, ?_⟩, p.opened_full _, p.opened_image _, ?_⟩
  · intro shared
    change p.opened y.value = _
    rw [step.2.2 shared]
    exact p.opened_fin _ _
  · simp [lend, restore, p.fin_opened]

theorem lend_element (p : Conversion a b) (x : Place (Fin n → α))
    (h : (p.array n).full x.value) (i : Fin n) :
    Place.element b ((p.array n).lend x h) i =
      p.lend (Place.element a x i) (h i) := by
  simp [Place.element, lend, array, p.size_eq]

theorem restore_element (p : Conversion a b) (y : Place (Fin n → β)) (i : Fin n) :
    Place.element a ((p.array n).restore y) i =
      p.restore (Place.element b y i) := by
  simp [Place.element, restore, array, p.size_eq]

/-- A reverse mutable loan from B to Slot B would allow this step.
    It has no B to restore, even if B occupies no bytes. -/
theorem reverse_hole (b : Layout β) (s : Site) (y : β) :
    Place.Step ⟨s, .exclusive, some y⟩ ⟨s, .exclusive, none⟩ ∧
    ¬ (slot b).full none := by
  exact ⟨⟨rfl, rfl, by simp⟩, by simp [slot]⟩

end Conversion

/-- A single heap cell. Shares are expressed in units of a fixed denominator.
    The slot identity is independent of the machine address. -/
structure Cell (α : Type) where
  origin : Nat
  index : Nat
  address : Nat
  units : Nat
  state : Option α

def Compatible (den : Nat) (x y : Cell α) : Prop :=
  x.origin = y.origin ∧ x.index = y.index ∧ x.address = y.address ∧
  x.state = y.state ∧ 0 < x.units ∧ 0 < y.units ∧ x.units + y.units ≤ den

def Exclusive (den : Nat) (x : Cell α) : Prop := x.units = den ∧ 0 < den

theorem no_other_share {den : Nat} {x y : Cell α} (h : Exclusive den x) :
    ¬ Compatible den x y := by
  rintro ⟨_, _, _, _, _, hy, hxy⟩
  have := h.1
  omega

variable {a : Layout α} {b : Layout β} {den : Nat}

/-- Heap permissions are observations of one cell. Splitting preserves the
    snapshot, including the distinction between Empty and Full(Empty). -/
def share (x : Cell α) (n : Nat) : Cell α := { x with units := n }

def combine (x y : Cell α) (_ : Compatible den x y) : Cell α :=
  share x (x.units + y.units)

theorem share_compatible (x : Cell α) (_h : Exclusive den x) (k : Nat)
    (hk : 0 < k) (lt : k < den) : Compatible den (share x k) (share x (den-k)) := by
  refine ⟨rfl, rfl, rfl, rfl, hk, Nat.sub_pos_of_lt lt, ?_⟩
  change k + (den-k) ≤ den
  omega

theorem recombine (x : Cell α) (h : Exclusive den x) (k : Nat)
    (hk : 0 < k) (lt : k < den) :
    combine (share x k) (share x (den-k)) (share_compatible x h k hk lt) = x := by
  have e : k + (den-k) = x.units := by have := h.1; omega
  simp [combine, share, e]

def writeCell (x : Cell α) (_ : Exclusive den x) (_ : x.state = none) (v : α) : Cell α :=
  { x with state := some v }

def takeCell (x : Cell α) (_ : Exclusive den x) (h : x.state.isSome) : α × Cell α :=
  (x.state.get h, { x with state := none })

theorem write_take (x : Cell α) (h : Exclusive den x) (e : x.state = none) (v : α) :
    takeCell (den := den) (writeCell x h e v) h rfl = (v,x) := by
  cases x
  simp_all [takeCell, writeCell]
  exact e.symm

/-- A cell conversion changes only the typed observation of a full cell.
    No primitive for arbitrary retyping is exported. -/
private def Cell.move (x : Cell α) (_ : Exclusive den x) (v : β) : Cell β :=
  ⟨x.origin, x.index, x.address, x.units, some v⟩

def finishCell (p : Conversion a b) (x : Cell α) (ex : Exclusive den x)
    (v : α) (_ : x.state = some v) (h : p.full v) : Cell β :=
  x.move ex (p.finish v h)

def openCell (p : Conversion a b) (x : Cell β) (ex : Exclusive den x)
    (v : β) (_ : x.state = some v) : Cell α :=
  x.move ex (p.opened v)

theorem open_finish_cell (p : Conversion a b) (x : Cell β) (ex : Exclusive den x)
    (v : β) (hx : x.state = some v) :
    finishCell (den := den) p (openCell p x ex v hx) ex (p.opened v) rfl (p.opened_full v) = x := by
  cases x
  simp_all [Cell.move, finishCell, openCell, p.fin_opened]
  exact hx.symm

theorem cell_preserves (p : Conversion a b) (x : Cell α) (ex : Exclusive den x)
    (v : α) (hx : x.state = some v) (h : p.full v) :
    let y := finishCell p x ex v hx h
    y.origin = x.origin ∧ y.index = x.index ∧ y.address = x.address ∧
    Exclusive den y ∧ b.slot.observe y.state = a.slot.observe x.state := by
  refine ⟨rfl, rfl, rfl, ex, ?_⟩
  change b.observe (p.finish v h) = _
  rw [hx, p.image_eq]
  rfl

theorem cell_roundtrip (p : Conversion a b) (x : Cell α) (ex : Exclusive den x)
    (v : α) (hx : x.state = some v) (h : p.full v) :
    openCell (den := den) p (finishCell p x ex v hx h) ex (p.finish v h) rfl = x := by
  cases x
  simp_all [Cell.move, finishCell, openCell, p.opened_fin]
  exact hx.symm

theorem split_join (xs : List (Cell α)) (n : Nat) : xs.take n ++ xs.drop n = xs :=
  List.take_append_drop n xs

/-- A reservation stores the original block and prefix separately from the
    mutable spare capacity. Commit accounts for every spare slot. -/
structure Reserve (α : Type) where
  block : Nat
  address : Nat
  live : List α
  spare : List (Option α)

def Ready (r : Reserve α) (xs : List α) : Prop :=
  r.spare = xs.map some ++ List.replicate (r.spare.length - xs.length) none

def commit (r : Reserve α) (xs : List α) (_ : Ready r xs) : Reserve α :=
  { r with live := r.live ++ xs, spare := List.replicate (r.spare.length - xs.length) none }

theorem commit_spec (r : Reserve α) (xs : List α) (h : Ready r xs) :
    let v := commit r xs h
    xs.length ≤ r.spare.length ∧ v.block = r.block ∧ v.address = r.address ∧
    v.live.length = r.live.length + xs.length ∧
    v.live.length + v.spare.length = r.live.length + r.spare.length ∧
    v.live.map some ++ v.spare = r.live.map some ++ r.spare := by
  have l := congrArg List.length h
  simp only [List.length_append, List.length_map, List.length_replicate] at l
  refine ⟨by omega, rfl, rfl, List.length_append, ?_, ?_⟩
  · simp only [commit, List.length_append, List.length_replicate]; omega
  · simp only [commit, List.map_append, List.append_assoc]
    exact congrArg (r.live.map some ++ ·) h.symm

example : ¬ Ready ⟨0, 0, [], [some 1, none, some 2]⟩ [1] := by unfold Ready; decide
example : ¬ Ready ⟨0, 0, [], [none, some 2]⟩ [1,2] := by unfold Ready; decide
example : Ready (α := Nat) ⟨0, 0, [], []⟩ [] := by unfold Ready; decide

/-- A builder's only runtime metadata is its length. The values below are
    the logical witness for the full prefix, including zero-sized elements. -/
structure Filling (α : Type) (n : Nat) where
  written : List α
  bound : written.length ≤ n

namespace Filling

variable {n : Nat}

def empty : Filling α n := ⟨[], Nat.zero_le _⟩
def slots (f : Filling α n) : List (Option α) :=
  f.written.map some ++ List.replicate (n - f.written.length) none

theorem length (f : Filling α n) : f.slots.length = n := by
  simp only [slots, List.length_append, List.length_map, List.length_replicate]
  have := f.bound
  omega

def push (f : Filling α n) (x : α) (h : f.written.length < n) : Filling α n :=
  ⟨f.written ++ [x], by simp; omega⟩

theorem next_empty (f : Filling α n) (h : f.written.length < n) :
    f.slots[f.written.length]? = some none := by
  have eq : n - f.written.length = (n - (f.written.length + 1)) + 1 := by omega
  rw [slots, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self, eq]
  simp [List.replicate_succ]

theorem push_slots (f : Filling α n) (x : α) (h : f.written.length < n) :
    (f.push x h).slots = f.slots.set f.written.length (some x) := by
  have eq : n - f.written.length = (n - (f.written.length + 1)) + 1 := by omega
  simp only [slots, push, List.map_append, List.length_append, List.length_singleton, eq]
  rw [List.set_append_right f.written.length (some x) (by simp), List.length_map, Nat.sub_self, List.replicate_succ]
  simp

theorem initialized (f : Filling α n) (i : Nat) (h : i < f.written.length) :
    f.slots[i]? = some (some f.written[i]) := by
  rw [slots, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem ready (f : Filling α n) (block address : Nat) (live : List α) :
    Ready ⟨block,address,live,f.slots⟩ f.written := by
  unfold Ready
  rw [length]
  rfl

def finish (f : Filling α n) (_ : f.written.length = n) : List α := f.written

theorem finish_slots (f : Filling α n) (h : f.written.length = n) :
    (f.finish h).map some = f.slots := by simp [finish, slots, h]

end Filling

/-- A consuming map visits the head first, takes it, threads the state of
    the step, then writes one output slot. Failure indicates a hole. -/
def mapSlots (step : σ → α → σ × β) (s : σ) :
    List (Option α) → Option (σ × List (Option α) × List (Option β))
  | [] => some (s, [], [])
  | none :: _ => none
  | some x :: xs => do
    let (next, y) := step s x
    let (last, taken, outputs) ← mapSlots step next xs
    return (last, none :: taken, some y :: outputs)

def orderedMap (step : σ → α → σ × β) (s : σ) : List α → σ × List β
  | [] => (s, [])
  | x :: xs =>
    let (next, y) := step s x
    let (last, ys) := orderedMap step next xs
    (last, y :: ys)

theorem map_slots_spec (step : σ → α → σ × β) (s : σ) (xs : List α) :
    mapSlots step s (xs.map some) =
      some ((orderedMap step s xs).1, List.replicate xs.length none,
            (orderedMap step s xs).2.map some) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp [mapSlots, orderedMap, ih, List.replicate_succ]

example : mapSlots (fun (s x : Nat) => (10*s+x, s)) 0 [some 2, some 7] =
    some (27, [none, none], [some 0, some 2]) := by decide
example : mapSlots (fun (s x : Nat) => (s, x)) 0 [some 2, none] = none := by decide

end Proverb.Partial

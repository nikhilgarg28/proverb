import Proverb.Machine.Bytes

/-
Layer 1 of RFC 0082's machine model: typed memory (`mach.value`), in
`foundation`. It sits on the raw bytes of layer 0 (`Machine/Bytes.lean`)
and adds what the language needs to read them: types with their
`encode`/`decode`, a ghost record per block of the logical parts of the
values stored in it, and the Corp each block belongs to. Its typed
operations are layer-0 steps plus ghost bookkeeping (`Step.lowers`).
The ghost records are global, shared by every Corp, so a permission stored
in memory is counted once wherever it is.

Left for later steps of the plan: `move` (memmove, which carries ghost
records; step 1h, with the range permission), field-level records (a
record answers only for the whole value stored at its location; places of
fields are projections of the whole value's place), and exact layout.
-/
namespace Proverb.Machine

/-- A location: an address and a cell identity (`Loc`, RFC 0082). Two
    zero-sized cells side by side have one address and two locations. -/
structure Loc where
  addr : Addr
  cell : Nat
  deriving DecidableEq, Repr

/-- The program's values: their types, their runtime bytes and their
    logical parts (`mach.value`). Layout is opaque: only these laws are
    known. -/
structure Values.{u} where
  Ty : Type u
  V : Type u
  G : Type u
  [tyEq : DecidableEq Ty]
  size : Ty → Nat
  align : Ty → Nat
  hasTy : V → Ty → Prop
  encode : V → List AByte
  /-- The logical part: union tags, logical and proof fields, `Phantom`
      parts (permissions included). It has no bytes. -/
  ghost : V → G
  decode : Ty → List AByte → G → Option V
  /-- A ghost part that holds nothing linear and no Share: values with it
      may be copied by `load`. -/
  copyable : G → Prop
  /-- The ghost part of every value of a type with no logical part (an
      integer, a struct of them), and `none` for any other type. A byte
      fill gives such a type its record; whether the bytes then decode is
      the type's own business (`2` is no `bool`). -/
  plain : Ty → Option G
  plain_copyable : ∀ t g, plain t = some g → copyable g
  align_pos : ∀ t, 0 < align t
  /-- A type's size is a multiple of its alignment, so every element of a
      run is aligned when the first is. -/
  align_dvd_size : ∀ t, align t ∣ size t
  encode_len : ∀ v t, hasTy v t → (encode v).length = size t
  roundtrip : ∀ v t, hasTy v t → decode t (encode v) (ghost v) = some v
  decode_ty : ∀ t bs g v, decode t bs g = some v → hasTy v t
  decode_ghost : ∀ t bs g v, decode t bs g = some v → ghost v = g

attribute [instance] Values.tyEq

variable {Vs : Values}

/-- One entry of a block's ghost record: the logical part of the value
    stored at offset `off` in cell `cell`, with its type. -/
structure Rec (Vs : Values) where
  off : Nat
  cell : Nat
  ty : Vs.Ty
  g : Vs.G

def Rec.key (r : Rec Vs) : Nat × Nat := (r.off, r.cell)

/-- Element `i` of a run of values of size `sz` starting at `a`. Each
    element has a cell of its own, so zero-sized elements stay distinct;
    `offset` (step 1h) must give exactly this location. -/
def Loc.elem (a : Loc) (sz i : Nat) : Loc :=
  ⟨⟨a.addr.blk, a.addr.off + i * sz⟩, a.cell + i⟩

/-- A layer-0 block with what typed memory adds to it: its Corp and its
    ghost record. -/
structure Block (Vs : Values) extends Raw.Block where
  tag : Nat           -- the Corp the block belongs to
  recs : List (Rec Vs)

namespace Block

def read (b : Block Vs) (off n : Nat) : List AByte := b.toBlock.read off n

def write (b : Block Vs) (off : Nat) (bs : List AByte) : Nat → AByte := b.toBlock.write off bs

def isAt (off cell : Nat) (r : Rec Vs) : Bool := r.off == off && r.cell == cell

def find (b : Block Vs) (off cell : Nat) : Option (Rec Vs) := b.recs.find? (isAt off cell)

/-- The record at a location, taken out. -/
def unrec (b : Block Vs) (off cell : Nat) : List (Rec Vs) :=
  b.recs.filter (fun r => !isAt off cell r)

/-- Does a record lie over bytes `[off, off + n)`? An empty range covers
    nothing. A zero-sized record counts as one byte wide, so it is cleared
    with the bytes at its offset. -/
def over (off n : Nat) (r : Rec Vs) : Bool :=
  decide (0 < n ∧ r.off < off + n ∧ off < r.off + max (Vs.size r.ty) 1)

/-- Is the record at one of the first `n` element locations of a run of
    values of size `sz` at `a`? -/
def atRun (a : Loc) (sz n : Nat) (r : Rec Vs) : Bool :=
  (List.range n).any (fun i => r.off == a.addr.off + i * sz && r.cell == a.cell + i)

/-- The records a write of `n` values of size `sz` at `a` replaces: those
    over its bytes, and those at its elements' locations. -/
def hit (a : Loc) (sz n : Nat) (r : Rec Vs) : Bool := over a.addr.off (n * sz) r || atRun a sz n r

def kept (b : Block Vs) (a : Loc) (sz n : Nat) : List (Rec Vs) := b.recs.filter (fun r => !hit a sz n r)

/-- The records a bulk write may replace: only copyable ones, whose loss
    loses nothing. -/
def clearable (b : Block Vs) (a : Loc) (sz n : Nat) : Prop :=
  ∀ r ∈ b.recs, hit a sz n r = true → Vs.copyable r.g

/-- The records a typed `copy` of `n` values of `t` gives the destination:
    each source element's, moved to the matching destination element. -/
def copied (bs : Block Vs) (t : Vs.Ty) (src dst : Loc) (n : Nat) : List (Rec Vs) :=
  (List.range n).filterMap fun i =>
    (bs.find (src.elem (Vs.size t) i).addr.off (src.elem (Vs.size t) i).cell).map
      fun r => ⟨(dst.elem (Vs.size t) i).addr.off, (dst.elem (Vs.size t) i).cell, t, r.g⟩

/-- Every source element of a typed `copy` holds a copyable `t`, or
    nothing. -/
def copySource (bs : Block Vs) (t : Vs.Ty) (src : Loc) (n : Nat) : Prop :=
  ∀ i < n, ∀ r, bs.find (src.elem (Vs.size t) i).addr.off (src.elem (Vs.size t) i).cell = some r →
    r.ty = t ∧ Vs.copyable r.g

/-- A run of `t`s may start at `a`: its address is aligned for `t`. -/
def aligned (b : Block Vs) (t : Vs.Ty) (a : Loc) : Prop :=
  a.addr.off % Vs.align t = 0 ∧ Vs.align t ∣ b.align

/-- The records a byte fill of `n` values of `t` gives: the plain ghost
    part at each element, for a type that has one. -/
def filled (t : Vs.Ty) (dst : Loc) (n : Nat) : List (Rec Vs) :=
  (List.range n).filterMap fun i =>
    (Vs.plain t).map fun g => ⟨(dst.elem (Vs.size t) i).addr.off, (dst.elem (Vs.size t) i).cell, t, g⟩

def fresh (tag n al : Nat) : Block Vs :=
  { tag, size := n, align := al, live := true, bytes := fun _ => .uninit, recs := [] }

end Block

structure Mem (Vs : Values) where
  blocks : Nat → Option (Block Vs)
  next : Nat

namespace Mem

def empty : Mem Vs := { blocks := fun _ => none, next := 0 }

/-- Ids at or past `next` were never born; each record key appears once;
    dead blocks have no records. -/
def wf (m : Mem Vs) : Prop :=
  (∀ i, m.next ≤ i → m.blocks i = none) ∧
  (∀ i b, m.blocks i = some b → (b.recs.map Rec.key).Nodup ∧ (b.live = false → b.recs = []))

def live (m : Mem Vs) (i : Nat) : Option (Block Vs) :=
  match m.blocks i with
  | some b => if b.live then some b else none
  | none => none

/-- Memory with a fresh block born at `next`. -/
def grow (m : Mem Vs) (b : Block Vs) : Mem Vs :=
  { blocks := fun j => if j = m.next then some b else m.blocks j, next := m.next + 1 }

def set (m : Mem Vs) (i : Nat) (b : Block Vs) : Mem Vs :=
  { m with blocks := fun j => if j = i then some b else m.blocks j }

/-- The blocks Corp `t` may see: its own live blocks (`Mem<C>`). -/
def view (m : Mem Vs) (t : Nat) : Nat → Option (Block Vs) := fun i =>
  match m.live i with
  | some b => if b.tag = t then some b else none
  | none => none

end Mem

/-- A `T` fits at offset `off` of block `b`: in bounds and aligned. -/
def fits (b : Block Vs) (t : Vs.Ty) (off : Nat) : Prop :=
  off + Vs.size t ≤ b.size ∧ off % Vs.align t = 0 ∧ Vs.align t ∣ b.align

instance (b : Block Vs) (t : Vs.Ty) (off : Nat) : Decidable (fits b t off) := by
  unfold fits; infer_instance

/-- What a block holds at a location, read as a `T`: the bytes decoded with
    the ghost record. -/
def Block.observe (b : Block Vs) (t : Vs.Ty) (a : Loc) : Option Vs.V :=
  if fits b t a.addr.off then
    match b.find a.addr.off a.cell with
    | some r => if r.ty = t then Vs.decode t (b.read a.addr.off (Vs.size t)) r.g else none
    | none => none
  else none

/-- `observe<T>(m, a)` (logic only): the value at `a`, without moving or
    copying it. -/
def observe (m : Mem Vs) (t : Vs.Ty) (a : Loc) : Option Vs.V :=
  (m.live a.addr.blk).bind (fun b => b.observe t a)

inductive Op (Vs : Values) where
  | load (t : Vs.Ty) (a : Loc)
  | take (t : Vs.Ty) (a : Loc)
  | store (t : Vs.Ty) (a : Loc) (v : Vs.V)
  /-- `n` values of `t`, counted in values (owner's decision D145). -/
  | copy (t : Vs.Ty) (src dst : Loc) (n : Nat)
  | writeBytes (t : Vs.Ty) (dst : Loc) (n : Nat) (byte : UInt8)
  -- effects of the environment
  | birth (tag size align : Nat)
  | retire (tag blk : Nat)

inductive Reply (Vs : Values) where
  | unit
  | val (v : Vs.V)
  | born (blk : Nat)
  | failed

/-- One step of the machine. Where no step exists, the operation faults. -/
inductive Step : Mem Vs → Op Vs → Reply Vs → Mem Vs → Prop
  /-- A copy: bytes and record stay. Only for a copyable logical part. -/
  | load m t a v :
      observe m t a = some v → Vs.copyable (Vs.ghost v) →
      Step m (.load t a) (.val v) m
  /-- A move: the record is cleared; its holdings leave with the value. -/
  | take m t a v b :
      m.live a.addr.blk = some b → b.observe t a = some v →
      Step m (.take t a) (.val v)
        (m.set a.addr.blk { b with recs := b.unrec a.addr.off a.cell })
  /-- The records the store hits, at its location or over its bytes, are
      replaced, and must be copyable (owner's decision D147): a value
      holding anything linear or a Share is never overwritten. -/
  | store m t a v b :
      Vs.hasTy v t → m.live a.addr.blk = some b → fits b t a.addr.off →
      b.clearable a (Vs.size t) 1 →
      Step m (.store t a v) .unit
        (m.set a.addr.blk { b with bytes := b.write a.addr.off (Vs.encode v),
                                   recs := ⟨a.addr.off, a.cell, t, Vs.ghost v⟩ :: b.kept a (Vs.size t) 1 })
  /-- `memcpy` of `n` values of `t`: each source element's record goes
      with its bytes, so the copy is readable. Only copyable records are
      copied and only copyable ones replaced, so nothing linear is
      duplicated or lost. -/
  | copy m t src dst n bs bd :
      m.live src.addr.blk = some bs → src.addr.off + n * Vs.size t ≤ bs.size →
      m.live dst.addr.blk = some bd → dst.addr.off + n * Vs.size t ≤ bd.size →
      (src.addr.blk ≠ dst.addr.blk ∨ src.addr.off + n * Vs.size t ≤ dst.addr.off ∨
        dst.addr.off + n * Vs.size t ≤ src.addr.off) →
      bs.copySource t src n → bd.clearable dst (Vs.size t) n →
      bs.aligned t src → bd.aligned t dst →
      Step m (.copy t src dst n) .unit
        (m.set dst.addr.blk
          { bd with bytes := bd.write dst.addr.off (bs.read src.addr.off (n * Vs.size t)),
                    recs := Block.copied bs t src dst n ++ bd.kept dst (Vs.size t) n })
  /-- `memset` over `n` values of `t`. -/
  | writeBytes m t dst n byte bd :
      m.live dst.addr.blk = some bd → dst.addr.off + n * Vs.size t ≤ bd.size →
      bd.clearable dst (Vs.size t) n → bd.aligned t dst →
      Step m (.writeBytes t dst n byte) .unit
        (m.set dst.addr.blk
          { bd with bytes := bd.write dst.addr.off (List.replicate (n * Vs.size t) (.data byte)),
                    recs := Block.filled t dst n ++ bd.kept dst (Vs.size t) n })
  | birth m tag n al :
      0 < al →
      Step m (.birth tag n al) (.born m.next) (m.grow (Block.fresh tag n al))
  /-- The environment may refuse (the allocator returns null). -/
  | birthFails m tag n al : Step m (.birth tag n al) .failed m
  /-- Retiring a dead block, or another Corp's, faults. So does retiring one
      that still holds a record that may not be lost, as for `store`. -/
  | retire m tag i b :
      m.live i = some b → b.tag = tag → (∀ r ∈ b.recs, Vs.copyable r.g) →
      Step m (.retire tag i) .unit (m.set i { b with live := false, recs := [] })

def Faults (m : Mem Vs) (op : Op Vs) : Prop := ¬ ∃ r m', Step m op r m'

/-! ### Basic facts -/

theorem Mem.live_some {m : Mem Vs} {i : Nat} {b : Block Vs} (h : m.live i = some b) :
    m.blocks i = some b ∧ b.live = true := by
  unfold Mem.live at h
  split at h
  · rename_i b' e; by_cases l : b'.live <;> simp_all
  · simp at h

theorem Mem.set_blocks (m : Mem Vs) (i j : Nat) (b : Block Vs) :
    (m.set i b).blocks j = if j = i then some b else m.blocks j := rfl

theorem Block.find_none_key {b : Block Vs} {off cell : Nat} (h : b.find off cell = none) :
    (off, cell) ∉ b.recs.map Rec.key := by
  intro hm
  obtain ⟨r, hr, e⟩ := List.mem_map.mp hm
  have := List.find?_eq_none.mp h r hr
  simp [Block.isAt, Rec.key] at this e
  exact this e.1 e.2

theorem nodup_filter_keys {l : List (Rec Vs)} (p : Rec Vs → Bool) (h : (l.map Rec.key).Nodup) :
    ((l.filter p).map Rec.key).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := List.nodup_cons.mp h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih h'.2⟩
      intro hm
      apply h'.1
      obtain ⟨r, hr, e⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, e⟩
    · rw [List.filter_cons_of_neg hp]; exact ih h'.2

/-- New records at the elements of a run, one per element at most, with
    the records the run left: each key still appears once. -/
theorem run_nodup {b : Block Vs} {a : Loc} {sz n : Nat} {f : Nat → Option (Rec Vs)}
    (hf : ∀ i r, f i = some r → r.off = a.addr.off + i * sz ∧ r.cell = a.cell + i)
    (nd : (b.recs.map Rec.key).Nodup) :
    ((((List.range n).filterMap f) ++ b.kept a sz n).map Rec.key).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, nodup_filter_keys _ nd, ?_⟩
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    refine List.Pairwise.filterMap f (R := fun x y => x < y) ?_ List.pairwise_lt_range
    intro i j hij r hr r' hr' e
    have := (hf i r hr).2; have := (hf j r' hr').2
    simp [Rec.key] at e; omega
  · intro k hk k' hk' e
    subst e
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    obtain ⟨r', hr', e'⟩ := List.mem_map.mp hk'
    obtain ⟨i, hi, fi⟩ := List.mem_filterMap.mp hr
    have hk2 := (List.mem_filter.mp hr').2
    have ht : Block.atRun a sz n r' = true := by
      obtain ⟨h1, h2⟩ := hf i r fi
      simp [Rec.key] at e'
      exact List.any_eq_true.mpr ⟨i, hi, by simp [e'.1, e'.2, h1, h2]⟩
    simp [Block.hit, ht] at hk2

/-- Every step keeps memory well formed. -/
theorem Step.wf {m m' : Mem Vs} {op : Op Vs} {r : Reply Vs} (s : Step m op r m') (hm : m.wf) :
    m'.wf := by
  obtain ⟨hn, hb⟩ := hm
  -- a step that replaces one existing block `i` by `b'`
  have setOk : ∀ i b b', m.blocks i = some b →
      ((b'.recs.map Rec.key).Nodup ∧ (b'.live = false → b'.recs = [])) → (m.set i b').wf := by
    intro i b b' hi ok
    refine ⟨fun j hj => ?_, fun j c hj => ?_⟩
    · have : j ≠ i := by
        intro e; subst e; rw [hn j hj] at hi; cases hi
      simp [Mem.set_blocks, this, hn j hj]
    · rw [Mem.set_blocks] at hj
      by_cases e : j = i
      · simp [e] at hj; subst hj; exact ok
      · simp [e] at hj; exact hb j c hj
  cases s with
  | load => exact ⟨hn, hb⟩
  | take t a v b hl _ =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    exact setOk _ _ _ hbl ⟨nodup_filter_keys _ (hb _ _ hbl).1, by simp [lv]⟩
  | store t a v b _ hl _ hf =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    refine setOk _ _ _ hbl ⟨?_, by simp [lv]⟩
    have e : (List.range 1).filterMap (fun i => if i = 0 then
        some (⟨a.addr.off, a.cell, t, Vs.ghost v⟩ : Rec Vs) else none) =
        [⟨a.addr.off, a.cell, t, Vs.ghost v⟩] := by simp
    have := run_nodup (b := b) (a := a) (sz := Vs.size t) (n := 1)
      (f := fun i => if i = 0 then some (⟨a.addr.off, a.cell, t, Vs.ghost v⟩ : Rec Vs) else none)
      (by intro i r h; split at h <;> simp_all) (hb _ _ hbl).1
    rwa [e] at this
  | copy t src dst n bs bd _ _ hl _ _ _ _ _ _ =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    refine setOk _ _ _ hbl ⟨run_nodup ?_ (hb _ _ hbl).1, by simp [lv]⟩
    intro i r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | writeBytes t dst n byte bd hl _ _ _ =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    refine setOk _ _ _ hbl ⟨run_nodup ?_ (hb _ _ hbl).1, by simp [lv]⟩
    intro i r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | birth tag n al _ =>
    refine ⟨fun j hj => ?_, fun j c hj => ?_⟩
    · have : j ≠ m.next := by simp [Mem.grow] at hj; omega
      simp [Mem.grow, this, hn j (by simp [Mem.grow] at hj; omega)]
    · by_cases e : j = m.next
      · simp [Mem.grow, e] at hj; subst hj; simp [Block.fresh]
      · simp [Mem.grow, e] at hj; exact hb j c hj
  | birthFails => exact ⟨hn, hb⟩
  | retire tag i b hl _ =>
    obtain ⟨hbl, _⟩ := Mem.live_some hl
    exact setOk _ _ _ hbl ⟨by simp, by simp⟩

/-! ### Typed memory is built on the machine

Forgetting tags and ghost records maps typed memory to layer 0, and each
typed operation to the layer-0 operation it performs: a typed load or take
reads the value's bytes, a typed store writes its encoding. -/

def Mem.raw (m : Mem Vs) : Raw.Mem :=
  { blocks := fun i => (m.blocks i).map Block.toBlock, next := m.next }

def Op.lower : Op Vs → Raw.Op
  | .load t a | .take t a => .read a.addr (Vs.size t) (Vs.align t)
  | .store t a v => .write a.addr (Vs.encode v) (Vs.align t)
  | .copy t src dst n => .copy src.addr dst.addr (n * Vs.size t)
  | .writeBytes t dst n byte => .writeBytes dst.addr (n * Vs.size t) byte
  | .birth _ n al => .birth n al
  | .retire _ i => .retire i

theorem Mem.raw_live {m : Mem Vs} {i : Nat} {b : Block Vs} (h : m.live i = some b) :
    m.raw.live i = some b.toBlock := by
  obtain ⟨hb, lv⟩ := Mem.live_some h
  simp [Mem.raw, Raw.Mem.live, hb, lv]

theorem Mem.raw_set (m : Mem Vs) (i : Nat) (b : Block Vs) :
    (m.set i b).raw = m.raw.set i b.toBlock := by
  simp only [Mem.raw, Mem.set, Raw.Mem.set, Raw.Mem.mk.injEq, and_true]
  funext j; split <;> rfl

theorem Mem.raw_grow (m : Mem Vs) (b : Block Vs) :
    (m.grow b).raw = m.raw.grow b.toBlock := by
  simp only [Mem.raw, Mem.grow, Raw.Mem.grow, Raw.Mem.mk.injEq, and_true]
  funext j; split <;> simp_all

/-- What a typed reply and the raw reply under it have in common: a load
    or take returns the value its bytes decode to with its ghost record;
    a birth returns the same block at both layers. -/
def Agrees (m : Mem Vs) : Op Vs → Reply Vs → Raw.Reply → Prop
  | .load t a, .val v, .bytes bs | .take t a, .val v, .bytes bs =>
      ∃ b r, m.live a.addr.blk = some b ∧ b.find a.addr.off a.cell = some r ∧
        Vs.decode t bs r.g = some v
  | .birth .., .born i, .born j => i = j
  | .birth .., .failed, .failed => True
  | _, .unit, .unit => True
  | _, _, _ => False

theorem observe_parts {b : Block Vs} {t : Vs.Ty} {a : Loc} {v : Vs.V}
    (h : b.observe t a = some v) :
    fits b t a.addr.off ∧ ∃ r, b.find a.addr.off a.cell = some r ∧
      Vs.decode t (b.read a.addr.off (Vs.size t)) r.g = some v := by
  unfold Block.observe at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    split at h
    · rename_i r hr
      split at h
      · rename_i e; subst e; exact ⟨r, hr, h⟩
      · cases h
    · cases h
  · cases h

/-- Every typed step is a step of the machine on the raw memory, with a
    reply that agrees. -/
theorem Step.lowers {m m' : Mem Vs} {op : Op Vs} {r : Reply Vs} (s : Step m op r m') :
    ∃ r₀, Raw.Step m.raw op.lower r₀ m'.raw ∧ Agrees m op r r₀ := by
  cases s with
  | load t a v ho _ =>
    simp only [observe, Option.bind_eq_some_iff] at ho
    obtain ⟨b, hl, hb⟩ := ho
    obtain ⟨hf, rc, hr, hd⟩ := observe_parts hb
    exact ⟨_, .read _ _ _ _ _ (Mem.raw_live hl) ⟨hf.1, hf.2.1, hf.2.2⟩, b, rc, hl, hr, hd⟩
  | take t a v b hl hb =>
    obtain ⟨hf, rc, hr, hd⟩ := observe_parts hb
    refine ⟨.bytes (b.read a.addr.off (Vs.size t)), ?_, b, rc, hl, hr, hd⟩
    have e : (m.set a.addr.blk { b with recs := b.unrec a.addr.off a.cell }).raw = m.raw := by
      rw [Mem.raw_set]
      simp only [Raw.Mem.set, Mem.raw]
      congr 1; funext j; split
      · rename_i e; subst e; have := (Mem.live_some hl).1; simp [this]
      · rfl
    rw [e]; exact .read _ _ _ _ _ (Mem.raw_live hl) ⟨hf.1, hf.2.1, hf.2.2⟩
  | store t a v b ht hl hf _ =>
    refine ⟨.unit, ?_, trivial⟩
    rw [Mem.raw_set]
    exact .write _ _ _ _ _ (Mem.raw_live hl) ⟨by rw [Vs.encode_len v t ht]; exact hf.1, hf.2.1, hf.2.2⟩
  | copy t src dst n bs bd h1 h2 h3 h4 h5 _ _ _ _ =>
    refine ⟨.unit, ?_, trivial⟩
    rw [Mem.raw_set]
    exact .copy _ _ _ _ _ _ (Mem.raw_live h1) h2 (Mem.raw_live h3) h4 h5
  | writeBytes t dst n byte bd h1 h2 _ _ =>
    refine ⟨.unit, ?_, trivial⟩
    rw [Mem.raw_set]
    exact .writeBytes _ _ _ _ _ (Mem.raw_live h1) h2
  | birth tag n al h =>
    refine ⟨.born m.next, ?_, rfl⟩
    rw [Mem.raw_grow]
    exact .birth _ _ _ h
  | birthFails => exact ⟨.failed, .birthFails _ _ _, trivial⟩
  | retire tag i b hl _ _ =>
    refine ⟨.unit, ?_, trivial⟩
    rw [Mem.raw_set]
    exact .retire _ _ _ (Mem.raw_live hl)

/-! ### Zero values

A bulk operation on zero values changes nothing, raw or typed. (Zero
values are not ten zero-sized ones: those have no bytes but do have
locations, so a copy of them moves records.) -/

theorem Block.zero_write (b : Block Vs) (off : Nat) : b.write off [] = b.bytes := by
  funext k; simp only [Block.write, Raw.Block.write, List.length_nil, Nat.add_zero]
  split <;> first | omega | rfl

theorem Block.kept_zero (b : Block Vs) (a : Loc) (sz : Nat) : b.kept a sz 0 = b.recs := by
  simp [Block.kept, Block.hit, Block.over, Block.atRun]

theorem Mem.set_same {m : Mem Vs} {i : Nat} {b : Block Vs} (h : m.blocks i = some b) :
    m.set i b = m := by
  cases m; simp only [Mem.set, Mem.mk.injEq, and_true]
  funext j; split
  · rename_i e; subst e; exact h.symm
  · rfl

theorem Step.copy_zero {m m' : Mem Vs} {t : Vs.Ty} {src dst : Loc} {r : Reply Vs}
    (s : Step m (.copy t src dst 0) r m') : m' = m := by
  cases s with
  | copy _ _ _ _ bs bd _ _ hl _ _ _ _ _ _ =>
    have hb := (Mem.live_some hl).1
    have : Block.copied bs t src dst 0 = [] := by simp [Block.copied]
    simp only [Nat.zero_mul, this, List.nil_append, Block.kept_zero]
    rw [show bs.read src.addr.off 0 = [] by simp [Block.read, Raw.Block.read], Block.zero_write]
    exact Mem.set_same hb

theorem Step.writeBytes_zero {m m' : Mem Vs} {t : Vs.Ty} {dst : Loc} {byte : UInt8} {r : Reply Vs}
    (s : Step m (.writeBytes t dst 0 byte) r m') : m' = m := by
  cases s with
  | writeBytes _ _ _ _ bd hl _ _ _ =>
    have hb := (Mem.live_some hl).1
    have : Block.filled (Vs := Vs) t dst 0 = [] := by simp [Block.filled]
    simp only [Nat.zero_mul, this, List.nil_append, Block.kept_zero, List.replicate_zero]
    rw [Block.zero_write]
    exact Mem.set_same hb

/-! ### A typed copy is readable -/

theorem find_of_mem {l : List (Rec Vs)} {r : Rec Vs} {off cell : Nat}
    (nd : (l.map Rec.key).Nodup) (hr : r ∈ l) (hk : Block.isAt off cell r = true) :
    l.find? (Block.isAt off cell) = some r := by
  induction l with
  | nil => cases hr
  | cons a l ih =>
    have nd' := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hr with e | hr'
    · subst e; simp [List.find?_cons, hk]
    · have ha : Block.isAt off cell a = false := by
        cases h : Block.isAt off cell a
        · rfl
        · exfalso; apply nd'.1
          refine List.mem_map.mpr ⟨r, hr', ?_⟩
          simp [Block.isAt, Rec.key] at h hk ⊢
          exact ⟨hk.1.trans h.1.symm, hk.2.trans h.2.symm⟩
      simp only [List.find?_cons, ha]
      exact ih nd'.2 hr'

/-- After `copy` of `n` values of `t`, element `i < n` of the destination
    reads as element `i` of the source did. -/
theorem Step.copy_observe {m m' : Mem Vs} {t : Vs.Ty} {src dst : Loc} {n i : Nat} {r : Reply Vs}
    {v : Vs.V} (s : Step m (.copy t src dst n) r m') (hm : m.wf) (hi : i < n)
    (ho : observe m t (src.elem (Vs.size t) i) = some v) :
    observe m' t (dst.elem (Vs.size t) i) = some v := by
  have hw := s.wf hm
  cases s with
  | copy _ _ _ _ bs bd hl1 _ hl2 hb2 _ hsrc _ _ hal2 =>
    -- what the source holds
    simp only [observe, Option.bind_eq_some_iff] at ho
    obtain ⟨bs', hl1', hob⟩ := ho
    have e : bs' = bs := by
      simp only [Loc.elem] at hl1'; rw [hl1] at hl1'; cases hl1'; rfl
    subst e
    obtain ⟨_, rc, hrc, hd⟩ := observe_parts hob
    -- the destination block after the copy
    obtain ⟨hbd, lv⟩ := Mem.live_some hl2
    generalize hB : ({ bd with bytes := bd.write dst.addr.off (bs'.read src.addr.off (n * Vs.size t)), recs := Block.copied bs' t src dst n ++ bd.kept dst (Vs.size t) n } : Block Vs) = bd' at hw ⊢
    have hl' : (m.set dst.addr.blk bd').live (dst.elem (Vs.size t) i).addr.blk = some bd' := by
      subst hB; simp [Mem.live, Mem.set, Loc.elem, lv]
    simp only [observe, hl', Option.bind_some]
    have hsz : i * Vs.size t + Vs.size t ≤ n * Vs.size t := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    unfold Block.observe
    have hfit : fits bd' t (dst.elem (Vs.size t) i).addr.off := by
      subst hB
      refine ⟨?_, ?_, hal2.2⟩
      · simp only [Loc.elem]; omega
      · simp only [Loc.elem]
        obtain ⟨k, hk⟩ := Vs.align_dvd_size t
        rw [hk, Nat.mul_left_comm, Nat.add_mul_mod_self_left]; exact hal2.1
    rw [if_pos hfit]
    -- the record copied to element `i`
    have hmem : (⟨(dst.elem (Vs.size t) i).addr.off, (dst.elem (Vs.size t) i).cell, t, rc.g⟩ : Rec Vs)
        ∈ bd'.recs := by
      subst hB
      refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
      simp only [Loc.elem] at hrc ⊢
      simp [hrc]
    have hnd := (hw.2 dst.addr.blk bd' (by simp [Mem.set])).1
    have hf := find_of_mem (off := (dst.elem (Vs.size t) i).addr.off)
      (cell := (dst.elem (Vs.size t) i).cell) hnd hmem (by simp [Block.isAt])
    simp only [Block.find]; rw [hf]
    simp only [if_true]
    -- its bytes are the source element's
    have hbytes : bd'.read (dst.elem (Vs.size t) i).addr.off (Vs.size t) =
        bs'.read (src.elem (Vs.size t) i).addr.off (Vs.size t) := by
      subst hB
      simp only [Block.read, Raw.Block.read, Block.write, Raw.Block.write, Loc.elem]
      apply List.map_congr_left
      intro k hk
      have hk' := List.mem_range.mp hk
      simp only [List.length_map, List.length_range]
      rw [if_pos (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [show dst.addr.off + i * Vs.size t + k - dst.addr.off = i * Vs.size t + k by omega]
      rw [List.getElem?_range (show i * Vs.size t + k < n * Vs.size t by omega)]
      simp [Nat.add_assoc]
    rw [hbytes]
    simpa [Loc.elem] using hd

end Proverb.Machine

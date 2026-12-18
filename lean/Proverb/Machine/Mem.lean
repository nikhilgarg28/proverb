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
structure Values where
  Ty : Type
  V : Type
  G : Type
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
  align_pos : ∀ t, 0 < align t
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

/-- Does a record lie over bytes `[off, off + n)`? A zero-sized record
    counts as one byte wide, so it is cleared with the bytes at its
    offset. -/
def over (off n : Nat) (r : Rec Vs) : Bool :=
  decide (r.off < off + n ∧ off < r.off + max (Vs.size r.ty) 1)

/-- The records left when bytes `[off, off + n)` are overwritten. -/
def unrange (b : Block Vs) (off n : Nat) : List (Rec Vs) :=
  b.recs.filter (fun r => !over off n r)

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
  | copy (src dst : Addr) (n : Nat)
  | writeBytes (dst : Addr) (n : Nat) (byte : UInt8)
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
  /-- Needs an empty record: a stored value is never overwritten silently. -/
  | store m t a v b :
      Vs.hasTy v t → m.live a.addr.blk = some b → fits b t a.addr.off →
      b.find a.addr.off a.cell = none →
      Step m (.store t a v) .unit
        (m.set a.addr.blk { b with bytes := b.write a.addr.off (Vs.encode v),
                                   recs := ⟨a.addr.off, a.cell, t, Vs.ghost v⟩ :: b.recs })
  /-- `memcpy`: the destination's records are cleared, so a value with
      logical parts is never duplicated by copying its bytes. -/
  | copy m src dst n bs bd :
      m.live src.blk = some bs → src.off + n ≤ bs.size →
      m.live dst.blk = some bd → dst.off + n ≤ bd.size →
      (src.blk ≠ dst.blk ∨ src.off + n ≤ dst.off ∨ dst.off + n ≤ src.off) →
      Step m (.copy src dst n) .unit
        (m.set dst.blk { bd with bytes := bd.write dst.off (bs.read src.off n),
                                 recs := bd.unrange dst.off n })
  | writeBytes m dst n byte bd :
      m.live dst.blk = some bd → dst.off + n ≤ bd.size →
      Step m (.writeBytes dst n byte) .unit
        (m.set dst.blk { bd with bytes := bd.write dst.off (List.replicate n (.data byte)),
                                 recs := bd.unrange dst.off n })
  | birth m tag n al :
      0 < al →
      Step m (.birth tag n al) (.born m.next) (m.grow (Block.fresh tag n al))
  /-- The environment may refuse (the allocator returns null). -/
  | birthFails m tag n al : Step m (.birth tag n al) .failed m
  /-- Retiring a dead block, or another Corp's, faults. -/
  | retire m tag i b :
      m.live i = some b → b.tag = tag →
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
    simp only [List.map_cons]
    exact List.nodup_cons.mpr ⟨Block.find_none_key hf, (hb _ _ hbl).1⟩
  | copy src dst n bs bd _ _ hl _ _ =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    exact setOk _ _ _ hbl ⟨nodup_filter_keys _ (hb _ _ hbl).1, by simp [lv]⟩
  | writeBytes dst n byte bd hl _ =>
    obtain ⟨hbl, lv⟩ := Mem.live_some hl
    exact setOk _ _ _ hbl ⟨nodup_filter_keys _ (hb _ _ hbl).1, by simp [lv]⟩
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
  | .copy src dst n => .copy src dst n
  | .writeBytes dst n byte => .writeBytes dst n byte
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

/-- Every typed step is a step of the machine on the raw memory. -/
theorem Step.lowers {m m' : Mem Vs} {op : Op Vs} {r : Reply Vs} (s : Step m op r m') :
    ∃ r₀, Raw.Step m.raw op.lower r₀ m'.raw := by
  cases s with
  | load t a v ho _ =>
    simp only [observe, Option.bind_eq_some_iff] at ho
    obtain ⟨b, hl, hb⟩ := ho
    unfold Block.observe at hb
    split at hb
    · rename_i hf
      exact ⟨_, .read _ _ _ _ _ (Mem.raw_live hl) ⟨hf.1, hf.2.1, hf.2.2⟩⟩
    · cases hb
  | take t a v b hl hb =>
    unfold Block.observe at hb
    split at hb
    · rename_i hf
      refine ⟨.bytes (b.read a.addr.off (Vs.size t)), ?_⟩
      have e : (m.set a.addr.blk { b with recs := b.unrec a.addr.off a.cell }).raw = m.raw := by
        rw [Mem.raw_set]
        simp only [Raw.Mem.set, Mem.raw]
        congr 1; funext j; split
        · rename_i e; subst e; have := (Mem.live_some hl).1; simp [this]
        · rfl
      rw [e]; exact .read _ _ _ _ _ (Mem.raw_live hl) ⟨hf.1, hf.2.1, hf.2.2⟩
    · cases hb
  | store t a v b ht hl hf _ =>
    refine ⟨.unit, ?_⟩
    rw [Mem.raw_set]
    exact .write _ _ _ _ _ (Mem.raw_live hl) ⟨by rw [Vs.encode_len v t ht]; exact hf.1, hf.2.1, hf.2.2⟩
  | copy src dst n bs bd h1 h2 h3 h4 h5 =>
    refine ⟨.unit, ?_⟩
    rw [Mem.raw_set]
    exact .copy _ _ _ _ _ _ (Mem.raw_live h1) h2 (Mem.raw_live h3) h4 h5
  | writeBytes dst n byte bd h1 h2 =>
    refine ⟨.unit, ?_⟩
    rw [Mem.raw_set]
    exact .writeBytes _ _ _ _ _ (Mem.raw_live h1) h2
  | birth tag n al h =>
    refine ⟨.born m.next, ?_⟩
    rw [Mem.raw_grow]
    exact .birth _ _ _ h
  | birthFails => exact ⟨.failed, .birthFails _ _ _⟩
  | retire tag i b hl _ =>
    refine ⟨.unit, ?_⟩
    rw [Mem.raw_set]
    exact .retire _ _ _ (Mem.raw_live hl)

end Proverb.Machine

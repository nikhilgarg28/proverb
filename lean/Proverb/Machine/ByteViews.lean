/-
Values read from bytes, and views of a run of values at another type
(RFC 0111: `transmute`, `view`, `view_mut`). `Machine/Reinterpret.lean`
asks that writing a value back gives the same bytes. That leaves out a type
with padding, and it speaks of one value of one size. Here:

* a `Reader` says which bytes are a value and which one (`TryFromBytes`).
  It asks nothing about bytes that belong to no field;
* a `Writer` has only bytes of data, and gives them back (`IntoBytes`);
* a run of values is read as one list of bytes, cut anywhere;
* a write through a part of a view changes the bytes of that part alone.
-/
import Proverb.Machine.Reinterpret

namespace Proverb.Machine

def AByte.isData : AByte → Prop
  | .data _ => True
  | _ => False

/-- `TryFromBytes`: `read bs = some x` is `reads(bs, x)`, and `valid(bs)` is
    that some `x` is read. -/
structure Reader (V : Values) (t : V.Ty) (A : Type) where
  repr : A → V.V
  inj : ∀ x y, repr x = repr y → x = y
  typed : ∀ x, V.hasTy (repr x) t
  g : V.G
  fixed : V.plain t = some g
  canonical : ∀ v, V.hasTy v t → V.ghost v = g
  read : List AByte → Option A
  agrees : ∀ bs, (read bs).map repr = V.decode t bs g

/-- `IntoBytes`: every byte is data, and the value has no others. -/
structure Writer (V : Values) (t : V.Ty) (A : Type) extends Reader V t A where
  exact : ∀ bs x, read bs = some x → V.encode (repr x) = bs
  data : ∀ x, ∀ c ∈ V.encode (repr x), c.isData

/-- `FromBytes`: any bytes of data of the right number are a value. -/
def Reader.Any {V : Values} {t : V.Ty} {A : Type} (d : Reader V t A) : Prop :=
  ∀ bs, bs.length = V.size t → (∀ c ∈ bs, c.isData) → ∃ x, d.read bs = some x

section
variable {V : Values} {t u : V.Ty} {A B : Type}

theorem Reader.decodes (d : Reader V t A) {bs : List AByte} {x : A} (h : d.read bs = some x) :
    V.decode t bs d.g = some (d.repr x) := by
  rw [← d.agrees, h]; rfl

theorem Reader.of_decode (d : Reader V t A) {bs : List AByte} {v : V.V}
    (h : V.decode t bs d.g = some v) : ∃ x, d.read bs = some x ∧ d.repr x = v := by
  rw [← d.agrees] at h
  exact Option.map_eq_some_iff.mp h

/-- `reads_bytes`: a value is read from its own bytes, padding or not. -/
theorem Reader.inverse (d : Reader V t A) (x : A) : d.read (V.encode (d.repr x)) = some x := by
  have h := V.roundtrip _ _ (d.typed x)
  rw [d.canonical _ (d.typed x)] at h
  obtain ⟨y, hy, e⟩ := d.of_decode h
  rw [hy, d.inj _ _ e]

/-- `transmute`: where the source's bytes are valid for the target, the
    machine's decoding is defined, it is a value of the target, and it is
    the one value that `reads` states. The target may have padding. -/
theorem transmute (src : Writer V t A) (dst : Reader V u B) (x : A)
    (valid : ∃ y, dst.read (V.encode (src.repr x)) = some y) :
    ∃ y, dst.read (V.encode (src.repr x)) = some y ∧
      V.decode u (V.encode (src.repr x)) dst.g = some (dst.repr y) ∧
      V.hasTy (dst.repr y) u ∧
      ∀ z, dst.read (V.encode (src.repr x)) = some z → z = y := by
  obtain ⟨y, h⟩ := valid
  exact ⟨y, h, dst.decodes h, dst.typed y, fun z hz => by rw [h] at hz; exact (Option.some.inj hz).symm⟩

/-- `bytes_read`: only a target that is a `Writer` too gives the bytes back. -/
theorem there_and_back (src : Writer V t A) (dst : Writer V u B) {x : A} {y : B}
    (h : dst.read (V.encode (src.repr x)) = some y) :
    src.read (V.encode (dst.repr y)) = some x := by
  rw [dst.exact _ _ h, src.inverse]

/-! ### Runs of values, as bytes -/

theorem Block.read_length (b : Block V) (off n : Nat) : (b.read off n).length = n := by
  simp [Block.read, Raw.Block.read]

theorem Block.read_get (b : Block V) (off n i : Nat) (h : i < (b.read off n).length) :
    (b.read off n)[i] = b.bytes (off + i) := by
  simp [Block.read, Raw.Block.read]

theorem Block.read_mem {b : Block V} {off n : Nat} {c : AByte} (h : c ∈ b.read off n) :
    ∃ i < n, c = b.bytes (off + i) := by
  simp only [Block.read, Raw.Block.read, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi, e.symm⟩

theorem Block.read_append (b : Block V) (off n m : Nat) :
    b.read off (n + m) = b.read off n ++ b.read (off + n) m := by
  simp only [Block.read, Raw.Block.read, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

/-- A part of a run of bytes. -/
theorem Block.read_part (b : Block V) (off n k m : Nat) (h : k + m ≤ n) :
    b.read (off + k) m = ((b.read off n).drop k).take m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [b.read_append off (k + m) r, b.read_append off k m, List.append_assoc,
    List.drop_append_of_le_length (by rw [b.read_length]; exact Nat.le_refl _),
    List.drop_of_length_le (by rw [b.read_length]; exact Nat.le_refl _), List.nil_append,
    List.take_append_of_le_length (by rw [b.read_length]; exact Nat.le_refl _),
    List.take_of_length_le (by rw [b.read_length]; exact Nat.le_refl _)]

/-- The place holds the `n` values `xs`, one after another: a slice, an
    array, or one value. -/
def ValueRun (d : Reader V t A) (b : Block V) (a : Loc) (n : Nat) (xs : Nat → A) : Prop :=
  ∀ i < n, b.observe t (a.elem (V.size t) i) = some (d.repr (xs i))

/-- The bytes of a run in a proof: those of its elements, in order. -/
def runBytes (d : Reader V t A) (n : Nat) (xs : Nat → A) : List AByte :=
  (List.range n).flatMap fun i => V.encode (d.repr (xs i))

theorem elem_read (d : Writer V t A) {b : Block V} {a : Loc} {x : A}
    (h : b.observe t a = some (d.repr x)) :
    b.read a.addr.off (V.size t) = V.encode (d.repr x) := by
  obtain ⟨_, r, _, dec⟩ := observe_parts h
  have e := V.decode_ghost _ _ _ _ dec
  rw [d.canonical _ (d.typed x)] at e
  rw [← e] at dec
  obtain ⟨y, hy, ey⟩ := d.of_decode dec
  rw [← ey, d.exact _ _ hy]

theorem run_read (d : Writer V t A) {b : Block V} {a : Loc} {n : Nat} {xs : Nat → A}
    (h : ValueRun d.toReader b a n xs) :
    b.read a.addr.off (n * V.size t) = runBytes d.toReader n xs := by
  induction n with
  | zero => simp [runBytes, Block.read, Raw.Block.read]
  | succ n ih =>
    rw [Nat.succ_mul, b.read_append, ih fun i hi => h i (Nat.lt_succ_of_lt hi), runBytes, runBytes,
      List.range_succ, List.flatMap_append]
    congr 1
    have := elem_read d (h n (Nat.lt_succ_self n))
    simpa [Loc.elem] using this

/-- `view`: an element of the target, `k` bytes into a run of the source, is
    what the machine decodes there. The elements of the two need not line
    up: one may be cut in several, or be joined from several. -/
theorem view_element (src : Writer V t A) (dst : Reader V u B) {b : Block V} {a : Loc} {n k : Nat}
    {xs : Nat → A} {y : B} (h : ValueRun src.toReader b a n xs) (inside : k + V.size u ≤ n * V.size t)
    (hy : dst.read (((runBytes src.toReader n xs).drop k).take (V.size u)) = some y) :
    V.decode u (b.read (a.addr.off + k) (V.size u)) dst.g = some (dst.repr y) := by
  rw [b.read_part _ _ _ _ inside, run_read src h]
  exact dst.decodes hy

/-! ### Writing through a part -/

/-- An access of the compiled program through a part of a view: the bytes of
    that part, at layer 0. The ghost records stay. -/
def Block.poke (b : Block V) (off : Nat) (bs : List AByte) : Block V :=
  { b with bytes := b.write off bs }

theorem Block.poke_inside (b : Block V) (off : Nat) (bs : List AByte) (i : Nat) (h : i < bs.length) :
    (b.poke off bs).bytes (off + i) = bs[i] := by
  simp [Block.poke, Block.write, Raw.Block.write, h]

/-- No other byte changes. -/
theorem Block.poke_outside (b : Block V) (off : Nat) (bs : List AByte) (k : Nat)
    (h : k < off ∨ off + bs.length ≤ k) : (b.poke off bs).bytes k = b.bytes k := by
  have : ¬ (off ≤ k ∧ k < off + bs.length) := by omega
  simp [Block.poke, Block.write, Raw.Block.write, this]

/-- Two parts that do not overlap: both writes stay, in either order. -/
theorem Block.poke_comm (b : Block V) (o₁ o₂ : Nat) (bs₁ bs₂ : List AByte)
    (h : o₁ + bs₁.length ≤ o₂ ∨ o₂ + bs₂.length ≤ o₁) :
    (b.poke o₁ bs₁).poke o₂ bs₂ = (b.poke o₂ bs₂).poke o₁ bs₁ := by
  have e : ((b.poke o₁ bs₁).poke o₂ bs₂).bytes = ((b.poke o₂ bs₂).poke o₁ bs₁).bytes := by
    funext k
    simp only [Block.poke, Block.write, Raw.Block.write]
    split <;> split <;> first | rfl | omega
  simp only [Block.poke] at e ⊢
  rw [e]

/-- It is a step of the machine at layer 0, so it touches these bytes only. -/
theorem Block.poke_step {m : Mem V} {i : Nat} {b : Block V} {off : Nat} {bs : List AByte}
    (h : m.live i = some b) (fit : off + bs.length ≤ b.size) :
    Raw.Step m.raw (.write ⟨i, off⟩ bs 1) .unit (m.set i (b.poke off bs)).raw := by
  rw [Mem.raw_set]
  exact .write _ _ _ _ _ (Mem.raw_live h) ⟨fit, Nat.mod_one _, Nat.one_dvd _⟩

theorem run_data (d : Writer V t A) {b : Block V} {a : Loc} {n : Nat} {xs : Nat → A}
    (h : ValueRun d.toReader b a n xs) {k : Nat} (hk : k < n * V.size t) :
    (b.bytes (a.addr.off + k)).isData := by
  have e := run_read d h
  have l : k < (b.read a.addr.off (n * V.size t)).length := by rw [b.read_length]; exact hk
  have m := List.getElem_mem l
  rw [b.read_get] at m
  rw [e] at m
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp m
  exact d.data _ _ hi

/-- `view_mut`: bytes of data written anywhere inside a run leave a run, if
    any bytes are a value of its type (`FromBytes`). Its new values are those
    of the bytes that are now there. The write may cover a part of an
    element, or parts of several. -/
theorem write_part (d : Writer V t A) (any : d.toReader.Any) {b : Block V} {a : Loc} {n k : Nat}
    {xs : Nat → A} {bs : List AByte} (h : ValueRun d.toReader b a n xs)
    (data : ∀ c ∈ bs, c.isData) :
    ∃ ys, ValueRun d.toReader (b.poke (a.addr.off + k) bs) a n ys ∧
      runBytes d.toReader n ys = (b.poke (a.addr.off + k) bs).read a.addr.off (n * V.size t) := by
  have all : ∀ j < n * V.size t, ((b.poke (a.addr.off + k) bs).bytes (a.addr.off + j)).isData := by
    intro j hj
    by_cases c : k ≤ j ∧ j < k + bs.length
    · have e : a.addr.off + j = a.addr.off + k + (j - k) := by omega
      rw [e, Block.poke_inside _ _ _ _ (by omega)]
      exact data _ (List.getElem_mem _)
    · rw [Block.poke_outside _ _ _ _ (by omega)]
      exact run_data d h hj
  have one : ∀ i, ∃ y, i < n →
      (b.poke (a.addr.off + k) bs).observe t (a.elem (V.size t) i) = some (d.repr y) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨fit, r, find, dec⟩ := observe_parts (h i hi)
      have ghost := V.decode_ghost _ _ _ _ dec
      rw [d.canonical _ (d.typed _)] at ghost
      have ty : r.ty = t := by
        have o := h i hi
        unfold Block.observe at o
        rw [ite_eq_left fit, find] at o
        by_cases c : r.ty = t
        · exact c
        · simp [c] at o
      have step : i * V.size t + V.size t ≤ n * V.size t := by
        have := Nat.mul_le_mul_right (V.size t) (Nat.succ_le_of_lt hi)
        rwa [Nat.succ_mul] at this
      obtain ⟨y, hy⟩ := any
        ((b.poke (a.addr.off + k) bs).read (a.elem (V.size t) i).addr.off (V.size t))
        (Block.read_length ..) (by
          intro c hc
          obtain ⟨j, hj, rfl⟩ := Block.read_mem hc
          have := all (i * V.size t + j) (by omega)
          simpa [Loc.elem, Nat.add_assoc] using this)
      refine ⟨y, fun _ => ?_⟩
      have fit' : fits (b.poke (a.addr.off + k) bs) t (a.elem (V.size t) i).addr.off := fit
      have find' : (b.poke (a.addr.off + k) bs).find (a.elem (V.size t) i).addr.off
          (a.elem (V.size t) i).cell = some r := find
      unfold Block.observe
      rw [ite_eq_left fit', find']
      simp only [ty, ite_true, ← ghost]
      exact d.decodes hy
    · exact ⟨xs 0, fun c => absurd c hi⟩
  refine ⟨fun i => (one i).choose, fun i hi => (one i).choose_spec hi, ?_⟩
  exact (run_read d fun i hi => (one i).choose_spec hi).symm

/-! ### Accessing a view

The offset of an access is in bytes, even if the original place and the
view have different strides. Its alignment belongs to the destination
type. No record for that type is installed at the projected location. -/

/-- The alignment of a view at its base is enough for each of its
    elements. This also covers a slice split on a destination boundary. -/
theorem view_fits {b : Block V} {a n i : Nat}
    (bounds : a + n ≤ b.size) (inside : i * V.size u + V.size u ≤ n)
    (base : a % V.align u = 0) (aligned : V.align u ∣ b.align) :
    fits b u (a + i * V.size u) := by
  refine ⟨by omega, Nat.mod_eq_zero_of_dvd ?_, aligned⟩
  exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero base)
    (Nat.dvd_trans (V.align_dvd_size u) (Nat.dvd_mul_left _ i))

/-- A read is one machine step on precisely the destination bytes.
    Padding of the destination is allowed. -/
theorem view_read_step (src : Writer V t A) (dst : Reader V u B)
    {m : Mem V} {b : Block V} {a : Loc} {n k : Nat} {xs : Nat → A} {y : B}
    (live : m.live a.addr.blk = some b) (run : ValueRun src.toReader b a n xs)
    (inside : k + V.size u ≤ n * V.size t) (fit : fits b u (a.addr.off + k))
    (read : dst.read (((runBytes src.toReader n xs).drop k).take (V.size u)) = some y) :
    ∃ bs, Raw.Step m.raw (.read ⟨a.addr.blk, a.addr.off + k⟩ (V.size u) (V.align u))
      (.bytes bs) m.raw ∧ V.decode u bs dst.g = some (dst.repr y) := by
  exact ⟨_, .read _ _ _ _ _ (Mem.raw_live live) fit, view_element src dst run inside read⟩

theorem Block.read_poke (b : Block V) (off : Nat) (bs : List AByte) :
    (b.poke off bs).read off bs.length = bs := by
  apply List.ext_getElem (by rw [Block.read_length])
  intro i _ hi
  rw [Block.read_get, Block.poke_inside _ _ _ _ hi]

/-- A write through a view followed by a read sees the new value. The
    original typed run still exists, including its exact type records.
    No other byte, even in a partly overwritten source element, changes. -/
theorem view_write_step (src : Writer V t A) (dst : Writer V u B) (any : src.toReader.Any)
    {m : Mem V} {b : Block V} {a : Loc} {n k : Nat} {xs : Nat → A} (y : B)
    (live : m.live a.addr.blk = some b) (run : ValueRun src.toReader b a n xs)
    (inside : k + V.size u ≤ n * V.size t) (fit : fits b u (a.addr.off + k)) :
    let off := a.addr.off + k
    let bs := V.encode (dst.repr y)
    let after := b.poke off bs
    Raw.Step m.raw (.write ⟨a.addr.blk, off⟩ bs (V.align u)) .unit
      (m.set a.addr.blk after).raw ∧
    after.recs = b.recs ∧ after.tag = b.tag ∧
    (∀ j, j < off ∨ off + V.size u ≤ j → after.bytes j = b.bytes j) ∧
    ∃ ys, ValueRun src.toReader after a n ys ∧
      dst.read (((runBytes src.toReader n ys).drop k).take (V.size u)) = some y := by
  have width := V.encode_len _ _ (dst.typed y)
  obtain ⟨ys, hr, hb⟩ := write_part (k := k) src any run (dst.data y)
  refine ⟨?_, rfl, rfl, ?_, ys, hr, ?_⟩
  · rw [Mem.raw_set]
    exact .write _ _ _ _ _ (Mem.raw_live live) ⟨by rw [width]; exact fit.1, fit.2⟩
  · intro j hj
    exact Block.poke_outside _ _ _ _ (by rw [width]; exact hj)
  · rw [hb, ← Block.read_part _ _ _ _ _ inside]
    have back := Block.read_poke b (a.addr.off + k) (V.encode (dst.repr y))
    rw [width] at back
    rw [back]
    exact dst.toReader.inverse y

/-- When the loan of one value ends, its parts add up to one write of the
    whole value: the memory is the one that a store of the new value gives.
    So `Machine/Reinterpret.lean`'s `writeback` accounts for all of them, and
    no write of the whole happens while the parts are lent. -/
theorem parts_are_whole (d : Writer V t A) {b : Block V} {a : Loc} {x : A}
    (h : b.observe t a = some (d.repr x)) : b.write a.addr.off (V.encode (d.repr x)) = b.bytes := by
  funext k
  have e := elem_read d h
  have l : (V.encode (d.repr x)).length = V.size t := V.encode_len _ _ (d.typed x)
  simp only [Block.write, Raw.Block.write]
  split
  · rename_i c
    have lt : k - a.addr.off < (V.encode (d.repr x)).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem lt, Option.getD_some]
    have := b.read_get a.addr.off (V.size t) (k - a.addr.off) (by rw [b.read_length]; omega)
    simp only [e] at this
    rw [this]
    congr 1; omega
  · rfl

end

/-! ### A type with padding

`struct Gap { a: u8, b: u8 at offset 2 }`, of four bytes. Bytes 1 and 3 are
padding. It is a `Reader`, two lists of bytes give one value, and so it is
no `ByteRepr`. -/

namespace Gap

def dec : List AByte → Option (UInt8 × UInt8)
  | [.data a, _, .data b, _] => some (a, b)
  | _ => none

def enc (v : UInt8 × UInt8) : List AByte := [.data v.1, .uninit, .data v.2, .uninit]

def V : Values where
  Ty := Unit
  V := UInt8 × UInt8
  G := Unit
  size _ := 4
  align _ := 1
  hasTy _ _ := True
  encode := enc
  ghost _ := ()
  decode _ bs _ := dec bs
  copyable _ := True
  plain _ := some ()
  plain_copyable _ _ _ := trivial
  align_pos _ := Nat.one_pos
  align_dvd_size _ := ⟨4, rfl⟩
  encode_len _ _ _ := rfl
  roundtrip _ _ _ := rfl
  decode_ty _ _ _ _ _ := trivial
  decode_ghost _ _ _ _ _ := rfl

def reader : Reader V () (UInt8 × UInt8) where
  repr x := x
  inj _ _ h := h
  typed _ := trivial
  g := ()
  fixed := rfl
  canonical _ _ := rfl
  read := dec
  agrees _ := by simp [V]

theorem padding_is_free (p q r s : UInt8) :
    reader.read [.data 7, .data p, .data 9, .data q] = some (7, 9) ∧
    reader.read [.data 7, .data r, .data 9, .data s] = some (7, 9) := ⟨rfl, rfl⟩

theorem not_exact (A : Type) (d : ByteRepr V () A) : False := by
  have h := d.exactBytes [.data 7, .data 1, .data 9, .data 1] (7, 9) rfl
  simp [V, enc] at h

end Gap
end Proverb.Machine

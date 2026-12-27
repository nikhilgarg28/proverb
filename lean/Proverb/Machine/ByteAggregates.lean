import Proverb.Machine.ByteSequences

/-!
# Building the readers of `bytes.value`

A derive composes readers of the fields, then checks propositions in
declaration order. The value of a checked record carries their proofs.
Each variant can have its own type of payload. Only the selected reader
is run, and that reader need not consume padding.
-/

namespace Proverb.Machine.ByteAggregates

open ByteSequences (part)

variable {A B : Type}

/-- A rule on a representable type. The propositions give the meaning of
the generated check, separately from its implementation. -/
structure Rule (A : Type) where
  valid : List AByte → Prop
  read : List AByte → Option A
  correct : ∀ b, valid b ↔ ∃ x, read b = some x

theorem Rule.reads_one (r : Rule A) {b : List AByte} {x y : A}
    (hx : r.read b = some x) (hy : r.read b = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem Rule.check (r : Rule A) (b : List AByte) :
    (r.read b).isSome = true ↔ r.valid b := by
  rw [r.correct]
  cases r.read b <;> simp

/-- Restrict the input length before projecting fields. A slice can
use the bounded stride predicate in place of a fixed width. -/
def Rule.fits (r : Rule A) (p : Nat → Prop) [DecidablePred p] : Rule A where
  valid b := p b.length ∧ r.valid b
  read b := if p b.length then r.read b else none
  correct b := by by_cases h : p b.length <;> simp [h, r.correct]

def unit : Rule Unit where
  valid b := b = []
  read b := if b.isEmpty then some () else none
  correct b := by cases b <;> simp

def Rule.field (r : Rule A) (offset size : Nat) : Rule A where
  valid b := r.valid (part b offset size)
  read b := r.read (part b offset size)
  correct _ := r.correct _

/-- Both arguments see the original representation. Each field reader
projects its own part. There is no test for a gap between those parts. -/
def pair (a : Rule A) (b : Rule B) : Rule (A × B) where
  valid bs := a.valid bs ∧ b.valid bs
  read bs := do
    let x ← a.read bs
    let y ← b.read bs
    return (x, y)
  correct bs := by
    rw [a.correct, b.correct]
    cases a.read bs <;> cases b.read bs <;> simp

/-- A test runs on values already read. A later test receives the proofs
of all preceding tests as part of its input. -/
def Rule.guard (r : Rule A) (p : A → Prop) (test : A → Bool)
    (sound : ∀ x, test x = true ↔ p x) : Rule {x : A // p x} where
  valid b := ∃ x, r.read b = some x ∧ p x
  read b := do
    let x ← r.read b
    if h : test x then some ⟨x, (sound x).mp h⟩ else none
  correct b := by
    cases r.read b with
    | none => simp
    | some x =>
      by_cases h : test x = true
      · simp [h, (sound x).mp h]
      · simp [h, mt (sound x).mpr h]

/-- The tag reader rejects unassigned bit patterns. The payload rules
include the offset of the payload union in their field projections. -/
def tagged (tag : Rule A) {payload : A → Type} (variant : ∀ i, Rule (payload i)) :
    Rule (Sigma payload) where
  valid b := ∃ i, tag.read b = some i ∧ (variant i).valid b
  read b := do
    let i ← tag.read b
    let x ← (variant i).read b
    return ⟨i, x⟩
  correct b := by
    cases tag.read b with
    | none => simp
    | some i =>
      simp only [Option.bind_some, pure, Option.bind_eq_bind, Option.some.injEq, exists_eq_left']
      rw [(variant i).correct]
      cases (variant i).read b <;> simp

/-- A field can be read by a machine decoder. Verify the rule against
the machine's decode relation, even if it discards padding. -/
def ofReader {V : Values} {t : V.Ty} (d : Reader V t A) : Rule A where
  valid b := ∃ v, V.decode t b d.g = some v
  read := d.read
  correct b := by
    constructor
    · rintro ⟨v, h⟩
      obtain ⟨x, hx, _⟩ := d.of_decode h
      exact ⟨x, hx⟩
    · rintro ⟨x, h⟩
      exact ⟨d.repr x, d.decodes h⟩

/-- A field's value may be copied out of an unaligned byte slice
after checking its exact representation. We only read the selected
part. No fact about the representation of the enclosing record, or
the alignment of the input slice, is used. -/
theorem read_field {V : Values} {t : V.Ty} (d : Reader V t A)
    (bs : List AByte) (i : Nat) (bound : i + V.size t ≤ bs.length)
    (valid : ((ofReader d).field i (V.size t)).valid bs) :
    let field := part bs i (V.size t)
    field.length = V.size t ∧
    ∃ x, d.read field = some x ∧
         V.decode t field d.g = some (d.repr x) ∧
         V.hasTy (d.repr x) t ∧
         ∀ y, d.read field = some y → y = x := by
  refine ⟨?_, ?_⟩
  · simp [part, Nat.min_eq_left (show V.size t ≤ bs.length - i by omega)]
  · obtain ⟨v, h⟩ := valid
    obtain ⟨x, hx, eq⟩ := d.of_decode h
    exact ⟨x, hx, by rw [eq]; exact h, d.typed x,
      fun _ hy => (ofReader d).reads_one hy hx⟩

/-- Repeated application of a reader, including at stride zero. -/
def Rule.array (r : Rule A) (stride count : Nat) : Rule (List A) where
  valid := ByteSequences.valid r.read stride count
  read := ByteSequences.decode r.read stride count
  correct := ByteSequences.valid_iff_reads r.read stride count

local instance (stride limit n : Nat) : Decidable (ByteSequences.sliceFits stride limit n) := by
  unfold ByteSequences.sliceFits
  infer_instance

/-- For slices, recover a bounded element count before reading. -/
def Rule.slice (r : Rule A) (stride limit : Nat) : Rule (List A) where
  valid b := ByteSequences.sliceFits stride limit b.length ∧
    (r.array stride (b.length / stride)).valid b
  read b := if ByteSequences.sliceFits stride limit b.length then
    (r.array stride (b.length / stride)).read b else none
  correct b := by
    by_cases h : ByteSequences.sliceFits stride limit b.length
    · rw [ite_eq_left h, (r.array _ _).correct, and_iff_right h]
    · rw [ite_eq_right h]
      exact iff_of_false (fun a => h a.1) (by simp)

theorem array_reads_bytes {V : Values} {t : V.Ty} (d : Reader V t A) (xs : List A) :
    ((ofReader d).array (V.size t) xs.length).read
      (ByteSequences.bytes (fun x => V.encode (d.repr x)) xs) = some xs :=
  ByteSequences.reads_bytes _ d.read (V.size t)
    (fun x => V.encode_len _ _ (d.typed x)) d.inverse xs

theorem array_bytes_read {V : Values} {t : V.Ty} (d : Writer V t A)
    (n : Nat) (b : List AByte) (xs : List A)
    (h : ((ofReader d.toReader).array (V.size t) n).read b = some xs) :
    ByteSequences.bytes (fun x => V.encode (d.repr x)) xs = b :=
  ByteSequences.bytes_read _ d.read (V.size t) d.exact n b xs h

theorem array_any {V : Values} {t : V.Ty} (d : Reader V t A) (total : d.Any)
    (n : Nat) (b : List AByte) (h : b.length = n * V.size t)
    (data : ∀ c ∈ b, c.isData) : ((ofReader d).array (V.size t) n).valid b :=
  ByteSequences.valid_any d.read (V.size t) total n b h data

/-- When the bytes fit a slice, the element count is forced. In particular
an empty slice can be read exactly when the stride is positive. -/
theorem Rule.read_slice (r : Rule A) (stride limit : Nat) (b : List AByte) (xs : List A) :
    (r.slice stride limit).read b = some xs ↔
    ByteSequences.sliceFits stride limit b.length ∧
      (r.array stride (b.length / stride)).read b = some xs := by
  simp only [slice]
  split
  · rename_i h
    exact (and_iff_right h).symm
  · rename_i h
    exact iff_of_false (by simp) (fun a => h a.1)

theorem slice_reads_bytes {V : Values} {t : V.Ty} (d : Reader V t A)
    (limit : Nat) (xs : List A) (bounded : xs.length ≤ limit) :
    ((ofReader d).slice (V.size t) limit).read
      (ByteSequences.bytes (fun x => V.encode (d.repr x)) xs) = some xs ↔ 0 < V.size t := by
  rw [Rule.read_slice, ByteSequences.bytes_len _ (V.size t)
    (fun x => V.encode_len _ _ (d.typed x)), ByteSequences.slice_value_fits _ _ _ bounded]
  refine ⟨And.left, fun pos => ⟨pos, ?_⟩⟩
  rw [Nat.mul_div_cancel _ pos]
  exact array_reads_bytes d xs

theorem slice_bytes_read {V : Values} {t : V.Ty} (d : Writer V t A)
    (limit : Nat) (b : List AByte) (xs : List A)
    (h : ((ofReader d.toReader).slice (V.size t) limit).read b = some xs) :
    ByteSequences.bytes (fun x => V.encode (d.repr x)) xs = b :=
  array_bytes_read d _ b xs ((Rule.read_slice ..).mp h).2

theorem slice_any {V : Values} {t : V.Ty} (d : Reader V t A) (total : d.Any)
    (limit : Nat) (b : List AByte) (fit : ByteSequences.sliceFits (V.size t) limit b.length)
    (data : ∀ c ∈ b, c.isData) : ((ofReader d).slice (V.size t) limit).valid b := by
  refine ⟨fit, array_any d total _ b ?_ data⟩
  have eq := Nat.mod_add_div b.length (V.size t)
  rw [fit.2.1, Nat.zero_add, Nat.mul_comm] at eq
  exact eq.symm

theorem valid_parts (a : Rule A) (b : Rule B) (bs : List AByte)
    (ha : a.valid bs) (hb : b.valid bs) : (pair a b).valid bs := ⟨ha, hb⟩

theorem valid_guard (r : Rule A) (p : A → Prop) (test : A → Bool)
    (sound : ∀ x, test x = true ↔ p x) (bs : List AByte) (h : r.valid bs)
    (proof : ∀ x, r.read bs = some x → p x) : (r.guard p test sound).valid bs := by
  obtain ⟨x, hx⟩ := (r.correct bs).mp h
  exact ⟨x, hx, proof x hx⟩

/-- A proof field in valid_parts is a function of the values read and
their reading proofs. Conversely, an accepted guard proves the predicate
for every such value. Applying this again to the restricted reader gives
the next test the earlier proof, even when no bytes separate them. -/
theorem guard_iff (r : Rule A) (p : A → Prop) (test : A → Bool)
    (sound : ∀ x, test x = true ↔ p x) (bs : List AByte) :
    (r.guard p test sound).valid bs ↔
      r.valid bs ∧ ∀ x, r.read bs = some x → p x := by
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨(r.correct bs).mpr ⟨x, hx⟩, fun _ h => (r.reads_one hx h) ▸ hp⟩
  · exact fun h => valid_guard r p test sound bs h.1 h.2

/-- For a fixed-size type having both `IntoBytes` and `TryFromBytes`,
the two operations are inverse on readable inputs. In particular, a
reader alone, which can ignore padding, does not supply this evidence. -/
structure Codec (A : Type) (r : Rule A) (width : Nat) where
  bytes : A → List AByte
  bytes_len : ∀ x, (bytes x).length = width
  data : ∀ x, ∀ c ∈ bytes x, c.isData
  reads_bytes : ∀ x, r.read (bytes x) = some x
  bytes_read : ∀ b x, r.read b = some x → bytes x = b

variable {a : Rule A} {b : Rule B} {m n : Nat}

theorem Rule.reads_valid (r : Rule A) {bs : List AByte} {x : A}
    (h : r.read bs = some x) : r.valid bs := (r.correct bs).mpr ⟨x, h⟩

theorem there_and_back (left : Codec A a m) (right : Codec B b n) {x z : A} {y : B}
    (r : b.read (left.bytes x) = some y) (q : a.read (right.bytes y) = some z) : z = x := by
  rw [right.bytes_read _ _ r] at q
  exact a.reads_one q (left.reads_bytes x)

/-- Start with a machine type whose encoding contains only data. -/
def ofWriter {V : Values} {t : V.Ty} (d : Writer V t A) :
    Codec A (ofReader d.toReader) (V.size t) where
  bytes x := V.encode (d.repr x)
  bytes_len x := V.encode_len _ _ (d.typed x)
  data := d.data
  reads_bytes := d.inverse
  bytes_read := d.exact

def unitCodec : Codec Unit unit 0 where
  bytes _ := []
  bytes_len _ := rfl
  data := by simp
  reads_bytes _ := rfl
  bytes_read bs x h := by cases bs <;> simp [unit] at *

/-- A struct without padding, split just after the first field. This is
also the induction step for a list of contiguous fields of different
types. A zero width on either side still invokes that side's reader. -/
def contiguous (a : Rule A) (b : Rule B) (m n : Nat) : Rule (A × B) :=
  (pair (a.field 0 m) (b.field m n)).fits (· = m + n)

theorem read_contiguous (bs : List AByte) (x : A) (y : B) :
    (contiguous a b m n).read bs = some (x, y) ↔
      bs.length = m + n ∧ a.read (bs.take m) = some x ∧ b.read (bs.drop m) = some y := by
  by_cases size : bs.length = m + n
  · have rest : (bs.drop m).take n = bs.drop m := by
      apply List.take_of_length_le
      simp [size]
    cases ha : a.read (bs.take m) <;> cases hb : b.read (bs.drop m) <;>
      simp [contiguous, Rule.fits, pair, Rule.field, part, size, rest, ha, hb]
  · simp [contiguous, Rule.fits, size]

def Codec.fields (left : Codec A a m) (right : Codec B b n) :
    Codec (A × B) (contiguous a b m n) (m + n) where
  bytes p := left.bytes p.1 ++ right.bytes p.2
  bytes_len p := by simp [left.bytes_len, right.bytes_len]
  data p c h := (List.mem_append.mp h).elim (left.data p.1 c) (right.data p.2 c)
  reads_bytes := by
    rintro ⟨x, y⟩
    apply (read_contiguous ..).mpr
    refine ⟨by simp [left.bytes_len, right.bytes_len], ?_, ?_⟩
    · have take (xs ys : List AByte) (len : xs.length = m) : (xs ++ ys).take m = xs := by
        rw [← len, List.take_left]
      rw [take _ _ (left.bytes_len x), left.reads_bytes]
    · have drop (xs ys : List AByte) (len : xs.length = m) : (xs ++ ys).drop m = ys := by
        rw [← len, List.drop_left]
      rw [drop _ _ (left.bytes_len x), right.reads_bytes]
  bytes_read := by
    rintro bs ⟨x, y⟩ h
    obtain ⟨_, hx, hy⟩ := (read_contiguous ..).mp h
    change left.bytes x ++ right.bytes y = bs
    rw [left.bytes_read _ _ hx, right.bytes_read _ _ hy, List.take_append_drop]

/-- A proof adds no bytes. It restricts the values whose bytes are
readable, and the check must hold of the value returned by the reader. -/
def Codec.guarded (c : Codec A a m) (p : A → Prop) (test : A → Bool)
    (sound : ∀ x, test x = true ↔ p x) :
    Codec {x : A // p x} (a.guard p test sound) m where
  bytes x := c.bytes x.val
  bytes_len _ := c.bytes_len _
  data x := c.data x.val
  reads_bytes := by
    rintro ⟨x, h⟩
    simp [Rule.guard, c.reads_bytes, (sound x).mpr h]
  bytes_read := by
    rintro bs ⟨x, h⟩ read
    apply c.bytes_read
    cases ha : a.read bs with
    | none => simp [Rule.guard, ha] at read
    | some y =>
      by_cases t : test y = true
      · simp [Rule.guard, ha, t] at read
        exact congrArg some read
      · simp [Rule.guard, ha, t] at read

/-- For an enum with no payload the only bytes are its tag. The
tag decoder still has to reject values outside the declared set. -/
def Codec.nullary (tag : Codec A a m) :
    Codec (Sigma (fun _ : A => Unit)) (tagged a (fun _ => unit.field m 0)) m where
  bytes x := tag.bytes x.fst
  bytes_len x := tag.bytes_len x.fst
  data x := tag.data x.fst
  reads_bytes := by
    rintro ⟨x, ⟨⟩⟩
    simp [tagged, Rule.field, part, unit, tag.reads_bytes]
  bytes_read := by
    rintro bs ⟨x, ⟨⟩⟩ h
    apply tag.bytes_read
    cases ht : a.read bs <;> simp [tagged, ht, Rule.field, part, unit] at h ⊢
    exact h

/-- A field with `FromBytes` is valid at its offset in *any* sufficiently
long data, including nonzero padding before and after the field. -/
theorem field_any (r : Rule A) (width : Nat)
    (total : ∀ bs : List AByte, bs.length = width → (∀ c ∈ bs, c.isData) → r.valid bs)
    (offset : Nat) (bs : List AByte) (fits : offset + width ≤ bs.length)
    (data : ∀ c ∈ bs, c.isData) : (r.field offset width).valid bs := by
  apply total
  · simp [part, Nat.min_eq_left (show width ≤ bs.length - offset by omega)]
  · intro c h
    exact data c (List.mem_of_mem_drop (List.mem_of_mem_take h))

namespace Tests

/-- The count bound matters even for a reader that accepts every element. -/
example : ((unit.field 0 0).slice 1 1).read [.data 0, .data 0] = none := by rfl
example : ((unit.field 0 0).slice 1 1).read [.data 0] = some [()] := by rfl
example : (unit.slice 0 1).read [] = none := by rfl
example : (unit.slice 1 0).read [] = some [] := by rfl

def impossible := unit.guard (fun _ => False) (fun _ => false) (by simp)

/-- A field with an impossible proof takes zero bytes. Its caller still
checks it, at any offset in the outer record. -/
theorem guard_without_bytes (a : Rule A) (off : Nat) (bs : List AByte) :
    ¬(pair a (impossible.field off 0)).valid bs := by
  simp [pair, Rule.field, impossible, Rule.guard]

def payload : Bool → Type
  | false => Unit
  | true => {_x : Unit // False}

def variants : ∀ i, Rule (payload i)
  | false => unit.field 1 0
  | true => impossible.field 1 0

theorem guard_in_a_variant (tag : Rule Bool) (bs : List AByte)
    (h : tag.read bs = some true) :
    ¬(tagged tag variants).valid bs := by
  simp [tagged, h, variants, Rule.field, impossible, Rule.guard]

theorem other_variant (tag : Rule Bool) (bs : List AByte)
    (h : tag.read bs = some false) :
    (tagged tag variants).valid bs := by
  simp [tagged, h, variants, Rule.field, unit, part]

end Tests
end Proverb.Machine.ByteAggregates

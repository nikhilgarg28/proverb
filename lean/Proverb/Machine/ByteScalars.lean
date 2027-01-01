import Proverb.Machine.ByteAggregates

/-!
# Scalar snapshots and text in the byte reader (`bytes.value`)

At this boundary an integer or float is its native bit pattern. No
comparison of mathematical models, in particular of NaNs, occurs here.
The predicates below restrict those patterns before forming a snapshot.
A byte of pointer provenance or uninitialized storage is never data.
-/

namespace Proverb.Machine.ByteScalars

open ByteAggregates

private def data : AByte → Bool
  | .data _ => true
  | _ => false

private theorem data_iff (b : AByte) : data b ↔ b.isData := by
  cases b <;> simp [data, AByte.isData]

/-- The successful branch keeps the input, including all its bits. -/
def checked (p : List AByte → Bool) : Rule { b // p b } where
  valid b := p b
  read b := if h : p b then some ⟨b, h⟩ else none
  correct b := by
    by_cases h : p b = true
    · exact ⟨fun _ => ⟨⟨b, h⟩, dite_eq_left h⟩, fun _ => h⟩
    · simp [h]

theorem check_bytes (p : List AByte → Bool) (x : { b // p b }) :
    (checked p).read x.val = some x := dite_eq_left x.property

theorem bytes_check (p : List AByte → Bool) (bs : List AByte) (x : { b // p b })
    (h : (checked p).read bs = some x) : x.val = bs := by
  unfold checked at h
  dsimp at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

/-- A complete pattern. A guard is run only after checking the width
and provenance of the entire representation. -/
def bits (width : Nat) (test : List AByte → Bool) (bs : List AByte) : Bool :=
  bs.length == width && bs.all data && test bs

def codec (width : Nat) (test : List AByte → Bool) :
    Codec _ (checked (bits width test)) width where
  bytes x := x.val
  bytes_len x := by
    have h := x.property
    simp only [bits, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  data x b hb := by
    have h := x.property
    simp only [bits, Bool.and_eq_true, List.all_eq_true] at h
    exact (data_iff b).mp (h.1.2 b hb)
  reads_bytes := check_bytes _
  bytes_read := bytes_check _

/-- Integers and floats, of the width chosen by their layout. -/
def number (width : Nat) := checked (bits width fun _ => true)

theorem number_any (n : Nat) (bs : List AByte) (len : bs.length = n)
    (all : ∀ b ∈ bs, b.isData) : (number n).valid bs := by
  change bits n (fun _ => true) bs = true
  simp [bits, len, List.all_eq_true, data_iff]
  exact all

def boolean : Rule Bool where
  valid b := b = [.data 0] ∨ b = [.data 1]
  read b := if b = [.data 0] then some false else if b = [.data 1] then some true else none
  correct b := by
    by_cases h : b = [.data 0] <;> by_cases k : b = [.data 1] <;> simp [h, k]

def boolCodec : Codec Bool boolean 1 where
  bytes x := [.data (if x then 1 else 0)]
  bytes_len _ := rfl
  data _ b hb := by simp at hb; subst b; trivial
  reads_bytes x := by cases x <;> decide
  bytes_read b x h := by
    by_cases h0 : b = [.data 0] <;> by_cases h1 : b = [.data 1] <;>
      simp [boolean, h0, h1] at h <;> subst_vars <;> rfl

/-- Four bytes of a u32, restricted to the Unicode scalar values. -/
def scalar (bigEndian : Bool) (bs : List AByte) : Bool :=
  match (if bigEndian then bs.reverse else bs) with
  | [.data a, .data b, .data c, .data d] =>
    let n := a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))
    decide (n < 0xd800 ∨ 0xe000 ≤ n ∧ n ≤ 0x10ffff)
  | _ => false

/-- A runtime reader need not build an unchecked character to validate
it. Once the length is four, the three most significant bytes suffice.
The low byte is arbitrary even at both ends of the surrogate interval. -/
theorem scalar_digits (bigEndian : Bool) (a b c d : UInt8) :
    scalar bigEndian (if bigEndian then [.data d, .data c, .data b, .data a]
      else [.data a, .data b, .data c, .data d]) = true ↔
    d.toNat = 0 ∧ c.toNat ≤ 16 ∧
      (c.toNat = 0 → ¬(216 ≤ b.toNat ∧ b.toNat < 224)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  cases bigEndian <;> simp [scalar] <;> omega

def character (bigEndian : Bool) := checked (bits 4 (scalar bigEndian))

/-- Text is represented by the UTF-8 bytes themselves, with a target
limit on length. The recognizer does not replace malformed input. -/
def utf8 (limit : Nat) (bs : List AByte) : Bool :=
  if bs.length > limit then false else
  match bs.mapM (fun | .data b => some b | _ => none) with
  | some bytes => (String.fromUTF8? ⟨bytes.toArray⟩).isSome
  | none => false

def text (limit : Nat) := checked (utf8 limit)

theorem text_fits (limit : Nat) (x : { b // utf8 limit b }) : x.val.length ≤ limit := by
  apply Nat.le_of_not_gt
  intro h
  have bad := x.property
  simp [utf8, h] at bad

section Tests

#guard (boolean.read [.data 1]) == some true
#guard (boolean.read [.data 2]).isNone
#guard (boolean.read [.data 255]).isNone
#guard ((number 1).read [.uninit]).isNone
#guard ((character false).read [.data 255, .data 0xd7, .data 0, .data 0]).isSome
#guard ((character false).read [.data 0, .data 0xd8, .data 0, .data 0]).isNone
#guard ((character true).read [.data 0, .data 0, .data 0xdf, .data 255]).isNone
#guard ((character true).read [.data 0, .data 0, .data 0xe0, .data 0]).isSome
#guard ((character true).read [.data 0, .data 0x10, .data 255, .data 255]).isSome
#guard ((character true).read [.data 0, .data 0x11, .data 0, .data 0]).isNone
#guard ((text 2).read [.data 0xc2, .data 0x80]).isSome
#guard ((text 1).read [.data 0xc2, .data 0x80]).isNone
#guard ((text 2).read [.data 0xc0, .data 0x80]).isNone
#guard ((text 3).read [.data 0xed, .data 0xa0, .data 0x80]).isNone
#guard ((text 1).read [.data 0xc2]).isNone

end Tests
end Proverb.Machine.ByteScalars

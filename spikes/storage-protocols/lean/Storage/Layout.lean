/-
Transmute: what bytes mean at a type, and what can never be forged.

`encode`/`decode` are compiler-generated definitions (one per type, from
its layout). A transmute from bytes to `T` is valid exactly when `decode`
succeeds; std's checked `transmute` asks for that as a proof, and the
derive-checked marker traits (`FromBytes`, `IntoBytes`) prove it once per
type.

Proved here:
  * round trip: `decode (encode v) = some v` for every scalar;
  * no pointer forging: a pointer decodes only from the eight fragments of
    one pointer, in order; plain data bytes never decode as a pointer;
  * no provenance laundering: pointer fragments never decode as an integer
    (strict provenance; `addr`/`with_addr` are separate ops);
  * uninitialized bytes never decode as anything (reading padding fails);
  * validity: `bool` decodes only from 0 or 1;
  * `FromBytes` for integers: every sequence of data bytes decodes;
  * `IntoBytes` fails for a struct with padding: its padding is uninit.
Permission forging is ruled out by construction: `Value` has no
constructor for a Share (Phantom fields occupy zero bytes), so no decode
can produce one.
-/
import Storage.Machine

namespace Storage

inductive Scalar where
  | int (w : Nat)      -- an unsigned integer of `w` bytes
  | bool
  | ptr
  deriving DecidableEq

def Scalar.size : Scalar → Nat
  | .int w => w
  | .bool => 1
  | .ptr => 8

inductive Value where
  | int (v : Nat)
  | bool (b : Bool)
  | ptr (a : Addr)
  deriving DecidableEq

/-- Little-endian bytes of `v`, `w` of them. -/
def leBytes : Nat → Nat → List AByte
  | 0, _ => []
  | w + 1, v => .data (UInt8.ofNat (v % 256)) :: leBytes w (v / 256)

/-- Read `w` data bytes as a little-endian number; anything else fails. -/
def leRead : List AByte → Option Nat
  | [] => some 0
  | .data b :: rest => (leRead rest).map fun n => b.toNat + 256 * n
  | _ :: _ => none

def encode : Scalar → Value → List AByte
  | .int w, .int v => leBytes w v
  | .bool, .bool b => [.data (if b then 1 else 0)]
  | .ptr, .ptr a => ptrBytes a
  | s, _ => List.replicate s.size .uninit

def isPtrBytes (a : Addr) (bs : List AByte) : Bool := bs == ptrBytes a

def decode : Scalar → List AByte → Option Value
  | .int w, bs => if bs.length = w then (leRead bs).map .int else none
  | .bool, [.data 0] => some (.bool false)
  | .bool, [.data 1] => some (.bool true)
  | .bool, _ => none
  | .ptr, (.ptr a 0 :: rest) => if isPtrBytes a (.ptr a 0 :: rest) then some (.ptr a) else none
  | .ptr, _ => none

/-- A value fits a scalar type. -/
def fits : Scalar → Value → Prop
  | .int w, .int v => v < 256 ^ w
  | .bool, .bool _ => True
  | .ptr, .ptr _ => True
  | _, _ => False

theorem leBytes_length (w v : Nat) : (leBytes w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [leBytes, ih]

theorem leRead_leBytes (w v : Nat) (h : v < 256 ^ w) : leRead (leBytes w v) = some v := by
  induction w generalizing v with
  | zero => simp [leBytes, leRead]; simp at h; omega
  | succ w ih =>
    have h' : v / 256 < 256 ^ w := by
      rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    simp only [leBytes, leRead, ih _ h', Option.map_some]
    congr 1
    have : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp
    rw [this]; omega

/-- Round trip. -/
theorem decode_encode (s : Scalar) (v : Value) (h : fits s v) : decode s (encode s v) = some v := by
  cases s <;> cases v <;> simp [fits] at h
  · simp [encode, decode, leBytes_length, leRead_leBytes _ _ h]
  · rename_i b; cases b <;> rfl
  · rename_i a; simp [encode, decode, ptrBytes, isPtrBytes, List.range, List.range.loop]

/-- No pointer forging: a decoded pointer came from that pointer's bytes. -/
theorem decode_ptr {bs : List AByte} {a : Addr} (h : decode .ptr bs = some (.ptr a)) :
    bs = ptrBytes a := by
  match bs, h with
  | .ptr a' 0 :: rest, h =>
    simp only [decode] at h
    split at h
    · rename_i hb
      simp at h; subst h
      exact (beq_iff_eq.mp hb)
    · simp at h

/-- So data bytes (an integer's bytes, say) never decode as a pointer. -/
theorem no_ptr_from_data (bs : List AByte) (hd : ∀ x ∈ bs, ∃ b, x = .data b) :
    decode .ptr bs = none := by
  cases h : decode .ptr bs with
  | none => rfl
  | some v =>
    exfalso
    match bs, h with
    | .ptr _ 0 :: _, _ => obtain ⟨b, hb⟩ := hd _ (List.mem_cons_self ..); cases hb

theorem leRead_ptr (bs : List AByte) (a : Addr) (i : Nat) (hm : AByte.ptr a i ∈ bs) :
    leRead bs = none := by
  induction bs with
  | nil => simp at hm
  | cons x rest ih =>
    rcases List.mem_cons.mp hm with e | e
    · subst e; rfl
    · cases x with
      | data b => simp [leRead, ih e]
      | _ => rfl

/-- No provenance laundering: bytes holding any pointer fragment never
    decode as an integer. -/
theorem no_int_from_ptr (w : Nat) (bs : List AByte) (a : Addr) (i : Nat)
    (hm : AByte.ptr a i ∈ bs) : decode (.int w) bs = none := by
  simp only [decode]
  split
  · simp [leRead_ptr bs a i hm]
  · rfl

theorem leRead_uninit (bs : List AByte) (hm : AByte.uninit ∈ bs) : leRead bs = none := by
  induction bs with
  | nil => simp at hm
  | cons x rest ih =>
    rcases List.mem_cons.mp hm with e | e
    · subst e; rfl
    · cases x with
      | data b => simp [leRead, ih e]
      | _ => rfl

/-- Uninitialized bytes never decode, at any scalar type. -/
theorem no_decode_uninit (s : Scalar) (bs : List AByte) (hm : AByte.uninit ∈ bs) :
    decode s bs = none := by
  cases s with
  | int w => simp only [decode]; split <;> simp [leRead_uninit bs hm]
  | bool =>
    match bs, hm with
    | [.uninit], _ => rfl
    | [_], hm => simp at hm; subst hm; rfl
    | x :: y :: _, _ =>
      cases x <;> try rfl
      rename_i b
      unfold decode; split <;> simp_all
  | ptr =>
    cases h : decode .ptr bs with
    | none => rfl
    | some v =>
      exfalso
      match bs, h with
      | .ptr a 0 :: rest, h =>
        simp only [decode] at h
        split at h
        · rename_i hb
          have e := beq_iff_eq.mp hb
          rw [e] at hm
          simp [ptrBytes] at hm
        · simp at h

/-- Validity: 2 is not a bool. -/
example : decode .bool [.data 2] = none := rfl

/-- `FromBytes` for integers: any `w` data bytes decode. -/
theorem int_from_bytes (w : Nat) (bs : List UInt8) (h : bs.length = w) :
    ∃ v, decode (.int w) (bs.map .data) = some (.int v) := by
  subst h
  have : ∀ l : List UInt8, ∃ n, leRead (l.map .data) = some n := by
    intro l
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons b l ih => obtain ⟨n, hn⟩ := ih; exact ⟨b.toNat + 256 * n, by simp [leRead, hn]⟩
  obtain ⟨n, hn⟩ := this bs
  exact ⟨n, by simp [decode, hn]⟩

/-! ### Structs: fields at offsets, padding uninit -/

structure Field where
  off : Nat
  ty : Scalar

structure Layout where
  size : Nat
  fields : List Field

/-- Encoding a struct: start from all-uninit, write each field's bytes. -/
def writeAt (bs : List AByte) (off : Nat) (xs : List AByte) : List AByte :=
  (List.range bs.length).map fun i =>
    if off ≤ i ∧ i < off + xs.length then xs.getD (i - off) .uninit else bs.getD i .uninit

def encodeStruct (L : Layout) (vs : List Value) : List AByte :=
  (L.fields.zip vs).foldl (fun acc (f, v) => writeAt acc f.off (encode f.ty v))
    (List.replicate L.size .uninit)

/-- `#[repr(C)] struct S { a: u8, b: u32 }`: one byte, three of padding, four. -/
def S : Layout := ⟨8, [⟨0, .int 1⟩, ⟨4, .int 4⟩]⟩

/-- `IntoBytes` fails for `S`: viewing it as `[u8; 8]` would read padding. -/
theorem S_not_into_bytes (a b : Nat) :
    decode (.int 1) ((encodeStruct S [.int a, .int b]).extract 1 2) = none := by
  apply no_decode_uninit
  simp [encodeStruct, S, writeAt, encode, leBytes, List.range, List.range.loop]

end Storage

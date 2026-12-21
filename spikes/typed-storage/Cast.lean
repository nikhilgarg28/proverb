import Spike
open Proverb.Machine Proverb.Machine.Charter
namespace Spike.Cast
noncomputable section

-- One semantic carrier for raw storage. The view type is never stored.
-- A codec must round trip exactly, including pointer provenance. Padding
-- and uninitialized bytes need a separate validity treatment.
structure Codec (A : Type) where
  size : Nat
  align : Nat
  positive : 0 < align
  bytes : A → List AByte
  read : List AByte → Option A
  len : ∀ x, (bytes x).length = size
  rt : ∀ x, read (bytes x) = some x
  exactBytes : ∀ bs x, read bs = some x → bytes x = bs

variable {A B : Type}

def cast? (a : Codec A) (b : Codec B) (x : A) := b.read (a.bytes x)

theorem preserves (a : Codec A) (b : Codec B) (x : A) (y : B)
    (h : cast? a b x = some y) :
    b.bytes y = a.bytes x ∧ b.size = a.size ∧ cast? b a y = some x := by
  have e := b.exactBytes _ _ h
  exact ⟨e, by rw [← b.len y, e, a.len], by rw [cast?, e, a.rt]⟩

-- Both views use exactly the same machine rights. This is a change of
-- interpretation, not a second grant. Each byte occupies one model block.
def raw (b : AByte) : Value := (b,.mk Unit () [])
def rights (i : Nat) (bs : List AByte) : Rights :=
  big (bs.zipIdx i) fun (b,j) =>
    Holding.single 0 (cellS (Vs := vs) Unit (cellLoc j) PFrac.one (some (raw b)))

theorem view_cast (a : Codec A) (b : Codec B) (x : A) (y : B)
    (h : cast? a b x = some y) (i : Nat) (m : Mem vs) (o : Rights)
    (ok : Inv machine ⟨m,join (rights i (a.bytes x)) o⟩) :
    Inv machine ⟨m,join (rights i (b.bytes y)) o⟩ := by
  rw [(preserves a b x y h).1]; exact ok

-- A reference needs its target alignment. A permanent mutable view must
-- be able to write every target value back, or revalidate it at close.
def RefOK (a : Codec A) (b : Codec B) (addr : Nat) (x : A) :=
  b.align ∣ addr ∧ ∃ y, cast? a b x = some y
def WritesBack (a : Codec A) (b : Codec B) :=
  ∀ y, ∃ x, cast? b a y = some x

theorem restore (a : Codec A) (b : Codec B) (ok : WritesBack a b) (y : B) (i : Nat) :
    ∃ x, rights i (a.bytes x) = rights i (b.bytes y) := by
  obtain ⟨x,h⟩ := ok y
  exact ⟨x, by rw [(preserves b a y x h).1]⟩

def byte : Codec UInt8 where
  size := 1
  align := 1
  positive := by decide
  bytes b := [.data b]
  read | [.data b] => some b | _ => none
  len _ := rfl
  rt _ := rfl
  exactBytes bs x h := by split at h <;> simp_all

def bitRead : List AByte → Option Bool
  | [.data b] => if b = 0 then some false else if b = 1 then some true else none
  | _ => none
def bit : Codec Bool where
  size := 1
  align := 1
  positive := by decide
  bytes b := [.data (if b then 1 else 0)]
  read := bitRead
  len _ := rfl
  rt b := by cases b <;> decide
  exactBytes bs x h := by
    unfold bitRead at h
    split at h <;> try contradiction
    split at h
    · simp_all
    · split at h <;> simp_all

theorem true_as_byte : cast? bit byte true = some 1 := rfl
theorem invalid_bit : cast? byte bit 2 = none := rfl
theorem uninit_rejected : byte.read [.uninit] = none := rfl
theorem no_pointer_laundering (p : Addr) : byte.read [.ptr p 0] = none := rfl
theorem unsafe_mut : ¬ WritesBack bit byte := by
  intro h
  obtain ⟨x,hx⟩ := h 2
  rw [invalid_bit] at hx
  contradiction
theorem safe_mut : WritesBack byte bit := by
  intro y; cases y
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

-- A buffer-level reinterpretation may change element count. Every target
-- value must parse exactly. No division by element size (including zero).
def buffer (a : Codec A) (xs : List A) := xs.flatMap a.bytes
theorem regroup (a : Codec A) (b : Codec B) (xs : List A) (ys : List B)
    (e : buffer a xs = buffer b ys) (i : Nat) :
    rights i (buffer a xs) = rights i (buffer b ys) := congrArg _ e

-- Runtime bytes cannot invert erased fields.
theorem lost_bit (read : AByte → Bool) :
    ¬ ∀ x : Bool, read ((ghost Bool).byte x) = x := by
  intro h
  exact Bool.noConfusion ((h false).symm.trans (h true))
end
end Spike.Cast
#print axioms Spike.Cast.view_cast
#print axioms Spike.Cast.unsafe_mut
#print axioms Spike.Cast.restore

namespace Spike.Cast
noncomputable section

def carrier (b : AByte) : Desc Unit := ⟨fun _ => b, fun _ => []⟩

theorem raw_empty (b : AByte) : machine.gst (raw b).2 = empty :=
  params.gst_copy _ rfl

theorem raw_read (i : Nat) (b : AByte) (m : Mem vs) (o : Rights)
    (ok : Inv machine ⟨m,join (rights i [b]) o⟩) :
    observe m Unit (cellLoc i) = some (raw b) := by
  change Inv machine ⟨m,join (join (full (carrier b) i ()) empty) o⟩ at ok
  rw [unit] at ok
  exact exact_read (carrier b) () i m o ok

def pair : Codec (UInt8 × UInt8) where
  size := 2
  align := 2
  positive := by decide
  bytes p := [.data p.1,.data p.2]
  read | [.data a,.data b] => some (a,b) | _ => none
  len _ := rfl
  rt _ := rfl
  exactBytes bs x h := by split at h <;> simp_all <;> subst x <;> simp

theorem split_pair (a b : UInt8) (i : Nat) :
    rights i (buffer pair [(a,b)]) = rights i (buffer byte [a,b]) :=
  regroup pair byte [(a,b)] [a,b] rfl i

theorem bad_align (x : UInt8 × UInt8) : ¬ RefOK pair pair 1 x := by
  intro h
  exact (by decide : ¬ 2 ∣ 1) h.1

theorem wrong_width (x : UInt8) : cast? byte pair x = none := rfl
end
end Spike.Cast
#print axioms Spike.Cast.raw_read
#print axioms Spike.Cast.split_pair

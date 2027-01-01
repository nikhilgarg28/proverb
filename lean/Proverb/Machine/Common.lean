import Proverb.Machine.ByteSequences

/-! A shared read from a fixed-layout union (layout.repr.common).
The active variant is a logical fact. It is not an input to the read.
The layout check must cover the same range for *every* possible value.
A range can cross field boundaries. A pointer is one indivisible word. -/

namespace Proverb.Machine.Common

open ByteSequences

/-- Address observation on the target, in its native byte order.
    Null is already an all-zero word of data. -/
structure Target where
  width : Nat
  positive : 0 < width
  number : Addr → List UInt8
  size : ∀ p, (number p).length = width

def pointer (m : Target) (a : Addr) := (List.range m.width).map (AByte.ptr a)

/-- A projection from the stored bytes alone. For a pointer, check the
    provenance and position of *every* byte before taking its address.
    Other targets have no operation on pointer bytes. -/
def project (m : Target) (word : Bool) (bs : List AByte) : Option (List AByte) :=
  match bs with
  | .ptr p 0 :: _ =>
    if word && bs == pointer m p then some ((m.number p).map AByte.data) else none
  | _ => if bs.all (fun b => b matches .data _) then some bs else none

/-- The layout judgement on one possible variant. Padding and the
    non-tag part of a nested enum are outside the certified ranges. -/
inductive Covered (m : Target) (word : Bool) (n : Nat) : List AByte → Prop where
  | data (xs : List UInt8) (len : xs.length = n) : Covered m word n (xs.map AByte.data)
  | address (p : Addr) (u : word = true) (len : m.width = n) : Covered m word n (pointer m p)

theorem project_data (m : Target) (word : Bool) (xs : List UInt8) :
    project m word (xs.map AByte.data) = some (xs.map AByte.data) := by
  cases xs <;> simp [project]

theorem project_address (m : Target) (p : Addr) :
    project m true (pointer m p) = some ((m.number p).map AByte.data) ∧
    project m false (pointer m p) = none := by
  have first : ∃ tail, pointer m p = .ptr p 0 :: tail := by
    unfold pointer
    obtain ⟨w, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt m.positive)
    rw [e, List.range_succ_eq_map]
    exact ⟨_, rfl⟩
  obtain ⟨tail, h⟩ := first
  simp [h, project]

variable {m : Target} {word : Bool} {n : Nat} {bs : List AByte}

theorem covered_read (h : Covered m word n bs) :
    ∃ xs, project m word bs = some xs ∧ xs.length = n ∧ ∀ b ∈ xs, b.isData := by
  cases h with
  | data xs len =>
    refine ⟨_, project_data m word xs, by simp [len], ?_⟩
    simp [AByte.isData]
  | address p u len =>
    subst word
    refine ⟨_, (project_address m p).1, by simp [m.size, len], ?_⟩
    simp [AByte.isData]

variable {U : Type} (encode : U → List AByte) (o : Nat)

def commonAt (m : Target) (word : Bool) (n : Nat) :=
  ∀ u, Covered m word n (part (encode u) o n)

def commonBytes (m : Target) (word : Bool) (n : Nat) (u : U) :=
  (project m word (part (encode u) o n)).getD []

theorem common_len (h : commonAt encode o m word n) (u : U) :
    (commonBytes encode o m word n u).length = n := by
  obtain ⟨xs, e, size, _⟩ := covered_read (h u)
  simp [commonBytes, e, size]

/-- The logical representation of a variant. Padding can be filled with
    any byte. A pointer contributes its address in target byte order.
    This map is for proofs only. The machine must still use project. -/
def observed (m : Target) (pad : UInt8) : AByte → AByte
  | .data x => .data x
  | .ptr p i => .data ((m.number p)[i]?.getD pad)
  | .uninit => .data pad

theorem observe_pointer (m : Target) (p : Addr) (pad : UInt8) :
    (pointer m p).map (observed m pad) = (m.number p).map AByte.data := by
  apply List.ext_getElem
  · simp [pointer, m.size]
  · intro i h _
    have hi : i < (m.number p).length := by simpa [pointer, m.size] using h
    simp [pointer, observed, List.getElem?_eq_getElem hi]

theorem observed_projection (h : Covered m word n bs) (pad : UInt8) :
    project m word bs = some (bs.map (observed m pad)) := by
  cases h with
  | data xs _ => simp [project_data, List.map_map, Function.comp_def, observed]
  | address p u _ => rw [u, (project_address m p).1, observe_pointer]

/-- Opening a union selects the encoding of the active variant. Under
    common_at, taking a part of that representation agrees with reading
    the same range without a tag. In particular it is independent of the
    byte chosen for padding and out-of-bounds pointer positions. -/
theorem variant_bytes (h : commonAt encode o m word n) (u : U) (pad : UInt8) :
    commonBytes encode o m word n u = part ((encode u).map (observed m pad)) o n := by
  rw [commonBytes, observed_projection (h u) pad]
  simp [part]

/-- The total length used in the generic definition does not add
    or drop bytes at any offset permitted by the layout check. -/
theorem total_variant_bytes (h : commonAt encode o m word n) (u : U) (pad : UInt8) :
    part (part ((encode u).map (observed m pad)) o n ++ List.replicate n (.data 0)) 0 n =
      commonBytes encode o m word n u := by
  rw [← variant_bytes encode o h u pad]
  have len := common_len encode o h u
  simp only [part, List.drop_zero]
  exact List.take_left' len

/-- The unaligned copy and decode are defined and return the value
    described by the logical reader. No tag or variant test is needed. -/
theorem common {V : Values} {t : V.Ty} {A : Type} (dst : Reader V t A) (u : U)
    (h : commonAt encode o m word (V.size t))
    (valid : ∃ y, dst.read (commonBytes encode o m word (V.size t) u) = some y) :
    ∃ y, dst.read (commonBytes encode o m word (V.size t) u) = some y ∧
      (project m word (part (encode u) o (V.size t))).bind (fun xs => V.decode t xs dst.g)
        = some (dst.repr y) := by
  obtain ⟨xs, e, _, _⟩ := covered_read (h u)
  obtain ⟨y, read⟩ := valid
  refine ⟨y, read, ?_⟩
  simpa [commonBytes, e] using dst.decodes read

example (m : Target) (p : Addr) : project m true [.ptr p 1] = none := by simp [project]
example (m : Target) : project m false [.data 0, .uninit] = none := by simp [project]
example (m : Target) (p : Addr) :
    project m true [.data 0, .ptr p 0] = none := by simp [project]

end Proverb.Machine.Common

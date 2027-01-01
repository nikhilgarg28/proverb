import Proverb.Coerce
import Proverb.Machine.Mem

/-! The two interpretations of `same_parts` in the machine. A nominal
part keeps all its bytes (including pointer provenance) and all its
logical fields (including permissions). A transparent proof is a
condition on a value. It adds no entry to either sequence. -/

namespace Proverb.Machine
open Proverb.Coerce

/-- One encoding per base type. `pack` forms the machine's logical
record from the logical fields in order. The constructor laws in
`Proverb.Coerce` show that wrapping, joining or cutting arrays leaves
these sequences alone, even for a zero-length inner array. -/
structure PartEncoding (S : Basis) (V : Values) where
  bytes : (b : S.B) → S.Val b → List AByte
  logical : (b : S.B) → S.Val b → List V.G
  pack : List V.G → V.G

namespace PartEncoding
variable {S : Basis} {V : Values} (e : PartEncoding S V)

/-- Relate one type to the machine. These obligations concern only this
type. In particular its decoder is not assumed to accept any other
type's encoding. -/
structure Realizes (A : Shape S) (t : V.Ty) where
  repr : A.Val → V.V
  typed : ∀ a, V.hasTy (repr a) t
  encode : ∀ a, V.encode (repr a) = fields e.bytes A a
  ghost : ∀ a, V.ghost (repr a) = e.pack (fields e.logical A a)

variable {e} {A B : Shape S} {s t : V.Ty}
    (src : Realizes e A s) (dst : Realizes e B t) {a : A.Val} {b : B.Val}

theorem same_encoding (h : Same A B a b) :
    V.encode (src.repr a) = V.encode (dst.repr b) ∧
    V.ghost (src.repr a) = V.ghost (dst.repr b) := by
  rw [src.encode, dst.encode, src.ghost, dst.ghost, same_fields e.bytes h, same_fields e.logical h]
  exact ⟨rfl, rfl⟩

/-- Reading the original storage as the destination succeeds. This
uses the destination decoder's ordinary round trip, including its
logical argument. It does not require either type to be copyable. -/
theorem read_as (h : Same A B a b) :
    V.decode t (V.encode (src.repr a)) (V.ghost (src.repr a)) = some (dst.repr b) := by
  obtain ⟨bytes, logical⟩ := same_encoding src dst h
  rw [bytes, logical]
  exact V.roundtrip _ _ (dst.typed b)

/-- A first read and a later write can have different values. The
return condition supplies the original type's new value. -/
theorem write_back (ret : Returns A B) (y : B.Val) :
    ∃ x : A.Val, Same A B x y ∧
      V.decode s (V.encode (dst.repr y)) (V.ghost (dst.repr y)) = some (src.repr x) := by
  obtain ⟨x, h⟩ := ret y
  exact ⟨x, h, read_as dst src (parts_back h)⟩

end PartEncoding
end Proverb.Machine

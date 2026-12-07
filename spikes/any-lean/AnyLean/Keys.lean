/-
`gen.any.keys`: a trait value never depends on a `using` key its type does
not mention.

A runtime trait value is its static type `ty` and the hidden type `wit` it
was built from (both closed: no parameter, no destructured type left). The
invariant is that every key the hidden type mentions is mentioned by the
static type. When a `using` block ends, the checker looks only at static
types; the invariant is what makes that enough.
-/
import AnyLean.Gen

namespace AnyLean.Keys

open AnyLean.Gen GTy

structure TV where
  ty : GTy
  wit : GTy

def Inv (v : TV) : Prop := ∀ k, v.wit.HasK k → v.ty.HasK k

/-- Witness shapes allowed by `gen.any.prebuilt` inside a scope: exactly a
destructured type, or a type mentioning none. -/
def Shape (c : GTy) : Prop := (∃ i, c = .sk i) ∨ ∀ j, ¬ c.HasS j

/-- The hidden type a construction stores. `src i` is the trait value whose
destructure introduced `sk i`. -/
def realize (src : Nat → TV) : GTy → GTy
  | .sk i => (src i).wit
  | c => c

/-- `gen.any.keys` as proposed: the dependencies of an exact destructured
type are the keys of the trait value type it came from. -/
def KeysOK (src : Nat → TV) (a : GTy) : GTy → Prop
  | .sk i => ∀ k, (src i).ty.HasK k → a.HasK k
  | c => ∀ k, c.HasK k → a.HasK k

/-- Construction, including re-hiding a destructured type (and so
upcasting), preserves the invariant. -/
theorem construct_inv {src : Nat → TV} {a c : GTy}
    (hsrc : ∀ i, Inv (src i)) (hs : Shape c) (hk : KeysOK src a c) :
    Inv ⟨a, realize src c⟩ := by
  intro k hw
  rcases hs with ⟨i, rfl⟩ | _
  · exact hk k (hsrc i k hw)
  · cases c with
    | sk i => exact hk k (hsrc i k hw)
    | _ => exact hk k hw

/-- When the block of `using k` ends, a trait value whose type does not
mention `k` holds nothing that mentions `k`. -/
theorem block_end {v : TV} {k : Nat} (hv : Inv v) (hk : ¬ v.ty.HasK k) :
    ¬ v.wit.HasK k := fun h => hk (hv k h)

/-! ## The earlier rule

The first draft tracked keys on values and treated an exact destructured
type as having no dependencies of its own. Upcasting `AnyBoth<Needs =
Alive(k)>` to `AnyShow` is a re-hide of that kind. -/

def KeysOld (a : GTy) : GTy → Prop
  | .sk _ => True
  | c => ∀ k, c.HasK k → a.HasK k

theorem old_rule_loses_key :
    let src : Nat → TV := fun _ => ⟨.key 0, .key 0⟩
    (∀ i, Inv (src i)) ∧ KeysOld .base (.sk 0) ∧ ¬ Inv ⟨.base, realize src (.sk 0)⟩ := by
  refine ⟨fun _ k h => h, trivial, ?_⟩
  intro h
  exact absurd (h 0 (by simp [realize, HasK])) (by simp [HasK])

/-- The proposed rule rejects that upcast. -/
theorem upcast_dropping_key_rejected :
    let src : Nat → TV := fun _ => ⟨.key 0, .key 0⟩
    ¬ KeysOK src .base (.sk 0) := by
  intro src hk
  exact absurd (hk 0 (by simp [src, HasK])) (by simp [HasK])

end AnyLean.Keys

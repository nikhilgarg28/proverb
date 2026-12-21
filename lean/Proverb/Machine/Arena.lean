/- Arena receipt accounting for one backing block. This ledger is separate
   from memory. Returning a loan must also consume the matching empty
   interval permission before the caller may use the backing allocation. -/
import Proverb.Machine.Adoption

namespace Proverb.Machine.Adoption.Arena

inductive Issuer where
  | direct (origin : Nat)
  | arena (key : Nat)

structure Interval (r : Receipt) where
  off : Nat
  len : Nat
  positive : 0 < len
  fits : off + len ≤ r.size

variable {r : Receipt} {k : Nat}

def Covers (s : Interval r) (i : Nat) : Prop := s.off ≤ i ∧ i < s.off + s.len

theorem first (s : Interval r) : Covers s s.off :=
  ⟨Nat.le_refl _, Nat.lt_add_of_pos_right s.positive⟩

structure Ticket (r : Receipt) (k : Nat) where
  slice : Interval r
  serial : Nat

def issuer (_ : Ticket r k) := Issuer.arena k

theorem indirect (t : Ticket r k) (origin : Nat) : issuer t ≠ Issuer.direct origin :=
  fun h => by cases h

structure Book (r : Receipt) (k : Nat) where
  next : Nat
  loans : Nat → Option (Ticket r k)

def Free (b : Book r k) (s : Interval r) : Prop :=
  ∀ i, Covers s i → b.loans i = none

def Active (b : Book r k) (t : Ticket r k) : Prop :=
  ∀ i, Covers t.slice i → b.loans i = some t

def Clear (b : Book r k) : Prop := ∀ i, b.loans i = none

def mark (b : Book r k) (s : Interval r) (v : Option (Ticket r k)) (i : Nat) :=
  if s.off ≤ i ∧ i < s.off + s.len then v else b.loans i

def issue (b : Book r k) (s : Interval r) (_ : Free b s) : Book r k :=
  ⟨b.next + 1, mark b s (some ⟨s,b.next⟩)⟩

def giveBack (b : Book r k) (t : Ticket r k) (_ : Active b t) : Book r k :=
  ⟨b.next, mark b t.slice none⟩

theorem issued {b : Book r k} {s : Interval r} (h : Free b s) :
    Active (issue b s h) ⟨s,b.next⟩ := by
  intro i hi
  exact ite_eq_left hi

theorem agree {b : Book r k} {t u : Ticket r k} (ht : Active b t)
    (hu : Active b u) {i : Nat} (hi : Covers t.slice i) (hj : Covers u.slice i) :
    t = u := Option.some.inj ((ht i hi).symm.trans (hu i hj))

theorem no_overlap {b : Book r k} {t : Ticket r k} (ht : Active b t)
    {s : Interval r} (hs : Free b s) {i : Nat} (hi : Covers t.slice i) :
    ¬ Covers s i := by
  intro hj
  have e := hs i hj
  rw [ht i hi] at e
  cases e

theorem issue_preserves {b : Book r k} {s : Interval r} (hs : Free b s)
    {t : Ticket r k} (ht : Active b t) : Active (issue b s hs) t := by
  intro i hi
  exact (ite_eq_right (no_overlap ht hs hi)).trans (ht i hi)

theorem cannot_release {b : Book r k} {t : Ticket r k} (h : Active b t) : ¬ Clear b := by
  intro clear
  have e := h _ (first t.slice)
  rw [clear] at e
  cases e

theorem returned {b : Book r k} {t : Ticket r k} (h : Active b t) :
    Free (giveBack b t h) t.slice := fun _ hi => ite_eq_left hi

theorem preserves_other {b : Book r k} {t u : Ticket r k} (ht : Active b t)
    (hu : Active b u) (ne : u ≠ t) : Active (giveBack b t ht) u := by
  intro i hi
  have apart : ¬ Covers t.slice i := fun hj => ne (agree hu ht hi hj)
  exact (ite_eq_right apart).trans (hu i hi)

theorem roundtrip {b : Book r k} {s : Interval r} (h : Free b s) :
    giveBack (issue b s h) ⟨s,b.next⟩ (issued h) = { b with next := b.next + 1 } := by
  unfold giveBack
  congr 1
  funext i
  by_cases hi : Covers s i
  · exact (ite_eq_left hi).trans (h i hi).symm
  · exact (ite_eq_right hi).trans (ite_eq_right hi)

theorem stale {b : Book r k} {s : Interval r} (h : Free b s) :
    let b' := giveBack (issue b s h) ⟨s,b.next⟩ (issued h)
    ¬ Active (issue b' s (returned (issued h))) ⟨s,b.next⟩ := by
  intro b' old
  have same := agree old (issued (returned (issued h))) (first s) (first s)
  have e : b.next = b.next + 1 := congrArg Ticket.serial same
  omega

end Proverb.Machine.Adoption.Arena

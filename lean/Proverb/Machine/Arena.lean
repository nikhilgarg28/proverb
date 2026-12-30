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

/- A slice stays indexed by its backing receipt. Its offset is
    absolute within that allocation, even after repeated splits. -/
namespace Interval

def alignment (s : Interval r) := Nat.gcd r.align s.off

theorem aligned_iff (s : Interval r) (a : Nat) :
    a ∣ s.alignment ↔ a ∣ r.align ∧ a ∣ s.off :=
  ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left _ _),
    Nat.dvd_trans h (Nat.gcd_dvd_right _ _)⟩, fun h => Nat.dvd_gcd h.1 h.2⟩

private theorem power_divisor {a n : Nat} (h : a ∣ 2 ^ n) : ∃ m, a = 2 ^ m := by
  induction n generalizing a with
  | zero => exact ⟨0, Nat.dvd_one.mp h⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨m,rfl⟩ := ih hx
    have pos := Nat.pos_of_dvd_of_pos hy (by decide)
    have le := Nat.le_of_dvd (by decide) hy
    rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
    · exact ⟨m, Nat.mul_one _⟩
    · exact ⟨m+1, (Nat.pow_succ _ _).symm⟩

theorem power (s : Interval r) {n : Nat} (h : r.align = 2 ^ n) :
    ∃ m, s.alignment = 2 ^ m :=
  power_divisor (n := n) (by rw [← h]; exact Nat.gcd_dvd_left _ _)

def left (s : Interval r) (n : Nat) (pos : 0 < n) (lt : n < s.len) : Interval r :=
  ⟨s.off, n, pos, by have := s.fits; omega⟩

def right (s : Interval r) (n : Nat) (lt : n < s.len) : Interval r :=
  ⟨s.off + n, s.len - n, by omega, by have := s.fits; omega⟩

theorem right_alignment (s : Interval r) (n : Nat) (lt : n < s.len) (a : Nat) :
    a ∣ (s.right n lt).alignment ↔ a ∣ r.align ∧ a ∣ s.off + n :=
  aligned_iff _ _

theorem conservative_alignment (s : Interval r) (n : Nat) (lt : n < s.len) :
    Nat.gcd s.alignment n ∣ (s.right n lt).alignment := by
  have h := (aligned_iff s _).mp (Nat.gcd_dvd_left s.alignment n)
  exact (right_alignment s n lt _).mpr ⟨h.1, Nat.dvd_add h.2 (Nat.gcd_dvd_right _ _)⟩

def join (x y : Interval r) (adj : x.off + x.len = y.off) : Interval r :=
  ⟨x.off, x.len + y.len, by have := x.positive; omega, by have := y.fits; omega⟩

theorem rejoin (s : Interval r) (n : Nat) (pos : 0 < n) (lt : n < s.len) :
    join (s.left n pos lt) (s.right n lt) rfl = s := by
  cases s
  simp [left, right, join, Nat.add_sub_of_le (Nat.le_of_lt lt)]

theorem joined_alignment (x y : Interval r) (adj : x.off + x.len = y.off) :
    (join x y adj).alignment = x.alignment := rfl

theorem free_join {b : Book r k} (x y : Interval r) (adj : x.off + x.len = y.off) :
    Free b (join x y adj) ↔ Free b x ∧ Free b y := by
  simp only [Free, Covers, join]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩
  · rintro ⟨hx,hy⟩ i hi
    by_cases h : i < y.off
    · exact hx i (by omega)
    · exact hy i (by omega)

/-- Lending the left interval preserves the ability to lend the right.
    The ledger simultaneously blocks returning the backing allocation. -/
theorem lend_left {b : Book r k} (x y : Interval r) (adj : x.off + x.len = y.off)
    (h : Free b (join x y adj)) :
    let b' := issue b x ((free_join x y adj).mp h).1
    Free b' y ∧ ¬ Clear b' := by
  intro b'
  refine ⟨?_, cannot_release (issued ((free_join x y adj).mp h).1)⟩
  intro i hi
  have away : ¬ Covers x i := by unfold Covers at *; omega
  exact (ite_eq_right away).trans (((free_join x y adj).mp h).2 i hi)

/-- Two neighboring loans can be returned in creation order. The
    second one still prevents backing release after the first return. -/
theorem adjacent_loans {b : Book r k} (x y : Interval r) (adj : x.off + x.len = y.off)
    (h : Free b (join x y adj)) :
    let hx := ((free_join x y adj).mp h).1
    let hy := (lend_left x y adj h).1
    let both := issue (issue b x hx) y hy
    let leftTicket : Ticket r k := ⟨x,b.next⟩
    let rightTicket : Ticket r k := ⟨y,b.next + 1⟩
    ∃ l : Active both leftTicket,
      ¬ Clear (giveBack both leftTicket l) ∧
      ∃ u : Active (giveBack both leftTicket l) rightTicket,
        Free (giveBack _ rightTicket u) (join x y adj) := by
  intro hx hy both leftTicket rightTicket
  have l : Active both leftTicket := issue_preserves hy (issued hx)
  have u : Active both rightTicket := issued hy
  have ne : rightTicket ≠ leftTicket := by
    intro eq
    exact Nat.succ_ne_self b.next (congrArg Ticket.serial eq)
  have still := preserves_other l u ne
  refine ⟨l, cannot_release still, still, (free_join x y adj).mpr ⟨?_, returned still⟩⟩
  intro i hi
  have away : ¬ Covers y i := by unfold Covers at *; omega
  exact (ite_eq_right away).trans (returned l i hi)

/-- A nested split can recover stronger alignment. For a block aligned
    to eight, the suffix starting at byte two has alignment two, but
    six more bytes bring the next interval back to alignment eight. -/
example : Nat.gcd 8 (2 + 6) = 8 ∧ Nat.gcd (Nat.gcd 8 2) 6 = 2 := by decide

end Interval

/-- A book built from an empty arena can only contain complete loans with
    serial numbers below its next issue. This also rules out a stranded
    fragment of a ticket preventing release after the last return. -/
def Coherent (b : Book r k) : Prop :=
  ∀ i t, b.loans i = some t → Covers t.slice i ∧ Active b t ∧ t.serial < b.next

theorem coherent_empty {b : Book r k} (h : Clear b) : Coherent b := by
  intro i t e
  rw [h] at e
  cases e

theorem Coherent.lend {b : Book r k} (ok : Coherent b)
    {s : Interval r} (h : Free b s) : Coherent (issue b s h) := by
  intro i t e
  change mark b s (some ⟨s,b.next⟩) i = some t at e
  unfold mark at e
  split at e
  · cases e
    exact ⟨by assumption, issued h, Nat.lt_succ_self _⟩
  · obtain ⟨inside, live, lt⟩ := ok i t e
    exact ⟨inside, issue_preserves h live, Nat.lt_succ_of_lt lt⟩

theorem Coherent.retire {b : Book r k} (ok : Coherent b)
    {t : Ticket r k} (h : Active b t) : Coherent (giveBack b t h) := by
  intro i u e
  change mark b t.slice none i = some u at e
  unfold mark at e
  split at e
  · cases e
  · rename_i outside
    obtain ⟨inside, live, lt⟩ := ok i u e
    exact ⟨inside, preserves_other h live (by rintro rfl; exact outside inside), lt⟩

theorem Coherent.clear_iff {b : Book r k} (ok : Coherent b) :
    Clear b ↔ ∀ t, ¬ Active b t := by
  refine ⟨fun clear _ live => cannot_release live clear, ?_⟩
  intro noneLive i
  cases h : b.loans i with
  | none => rfl
  | some t => exact (noneLive t (ok i t h).2.1).elim

/-- All later books, including histories that repartition the old range. -/
inductive Later (start : Book r k) : Book r k → Prop where
  | now : Later start start
  | lend {b : Book r k} (steps : Later start b) (s : Interval r) (free : Free b s) :
      Later start (issue b s free)
  | retire {b : Book r k} (steps : Later start b) (t : Ticket r k) (live : Active b t) :
      Later start (giveBack b t live)

theorem Later.coherent {b b' : Book r k} (steps : Later b b') (ok : Coherent b) : Coherent b' := by
  induction steps with
  | now => exact ok
  | lend _ _ free ih => exact ih.lend free
  | retire _ _ live ih => exact ih.retire live

/-- Once a ticket is returned no future loan can reactivate it. It
    suffices to follow the first byte, even across arbitrary splits. -/
theorem never_reactivated {b b' : Book r k} (ok : Coherent b)
    {t : Ticket r k} (h : Active b t) (steps : Later (giveBack b t h) b') :
    ¬ Active b' t := by
  have inside := first t.slice
  have lt := (ok _ t (h _ inside)).2.2
  have keep : t.serial < b'.next ∧ b'.loans t.slice.off ≠ some t := by
    induction steps with
    | now =>
      exact ⟨lt, by rw [returned h _ inside]; simp⟩
    | @lend current _ s free ih =>
      refine ⟨Nat.lt_succ_of_lt ih.1, ?_⟩
      change mark current s (some ⟨s,current.next⟩) t.slice.off ≠ some t
      unfold mark
      split
      · intro eq
        exact Nat.ne_of_gt ih.1 (congrArg Ticket.serial (Option.some.inj eq))
      · exact ih.2
    | retire _ _ _ ih =>
      refine ⟨ih.1, ?_⟩
      simp only [giveBack, mark]
      split
      · simp
      · exact ih.2
  exact fun later => keep.2 (later _ inside)

/-- Closing returns the backing receipt. The empty loan book, whole
    backing stake and the Corp's record cleanup law are independent
    obligations. Only the backing receipt enters the direct ledger. -/
inductive Close (S : Setting) (b : Book r k) (c : Nat) (w : World S) (l : Ledger) :
    World S → Ledger → Prop where
  | finish (rest : Holding S.F) (clear : Clear b)
      (active : l r.base = some (r, .tagged c))
      (clean : Clean S r c) (whole : w.own = Charter.join rest (stake S r c)) :
      Close S b c w l (release w r rest) (Adoption.mark l r .fresh)

variable {S : Setting} {b : Book r k} {c : Nat} {w w' : World S} {l l' : Ledger}

theorem Close.safe (h : Close S b c w l w' l') (inv : Inv S w) :
    Transition S w l w' l' ∧ Inv S w' ∧ l' r.base = some (r, .fresh) ∧
    (∀ d, recTotal S w'.mem d = recTotal S w.mem d) ∧
    ∀ t, ¬ Active b t := by
  cases h with
  | finish rest clear tagged clean whole =>
    obtain ⟨after,_,unchanged⟩ := release_ok inv clean whole
    exact ⟨.giveBack r c rest tagged clean whole,after,by simp [Adoption.mark],
      unchanged,fun _ live => cannot_release live clear⟩

theorem blocked {t : Ticket r k} (active : Active b t) : ¬ Close S b c w l w' l' := by
  intro done
  cases done with
  | finish _ clear _ _ _ => exact cannot_release active clear

end Proverb.Machine.Adoption.Arena

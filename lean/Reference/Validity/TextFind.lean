import Reference.Validity.TextRune
import Reference.Validity.TextLead

/-! An independent first-occurrence contract. The implementation
compares bytes at each position. Alignment is a consequence of a
successful match, with no alignment assumption in the search. -/
namespace Reference.Validity.TextFind
open ViewDecode TextPoint TextRune

-- spec: text.search text.boundary text.decode text.slice
theorem positions {xs : List UInt8} {i : Nat} {c : Char} (v : Valid xs)
    (h : Occurs xs i c) : Boundary xs i ∧ Boundary xs (i + width c) := by
  obtain ⟨cs,rfl⟩ := v
  obtain ⟨ys,eq⟩ := (at_offset ..).mp h
  obtain ⟨b,bs,e,head,_⟩ := TextLead.bits c
  rw [e,List.cons_append] at eq
  have found := congrArg List.head? eq
  rw [List.head?_drop] at found
  have start := TextLead.origin cs i b found head
  exact ⟨start,next_point start h⟩

-- spec: text.search
theorem inside {xs : List UInt8} {i : Nat} {c : Char} (h : Occurs xs i c) :
    i < xs.length :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (TextLead.width c).1) h.1

-- spec: text.search
def hit (xs : List UInt8) (c : Char) (i : Nat) : Bool :=
  decide (i + width c ≤ xs.length ∧
    ViewRange.part xs ⟨i,i + width c⟩ = String.utf8EncodeChar c)

-- spec: text.search
theorem hit_iff (xs : List UInt8) (c : Char) (i : Nat) :
    hit xs c i = true ↔ Occurs xs i c := decide_eq_true_eq .. |>.to_iff

-- spec: text.search
def scan (xs : List UInt8) (c : Char) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if hit xs c i then some i else scan xs c (i+1) n

-- spec: text.search
def Within (xs : List UInt8) (c : Char) (i n : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → j < i+n → ¬ Occurs xs j c
  | some k => i ≤ k ∧ k < i+n ∧ Occurs xs k c ∧ ∀ j, i ≤ j → j < k → ¬ Occurs xs j c

-- spec: text.search
theorem scanned (xs : List UInt8) (c : Char) (i n : Nat) :
    Within xs c i n (scan xs c i n) := by
  induction n generalizing i with
  | zero => rw [scan,Within]; intro j le lt; omega
  | succ n ih =>
    rw [scan]
    split
    · next h =>
      exact ⟨Nat.le_refl _,by omega,(hit_iff ..).mp h,fun j le lt => by omega⟩
    · next miss =>
      have no : ¬ Occurs xs i c := fun a => miss ((hit_iff ..).mpr a)
      specialize ih (i+1)
      cases e : scan xs c (i+1) n with
      | none =>
        rw [e,Within] at ih
        intro j le lt
        rcases Nat.eq_or_lt_of_le le with rfl|p
        · exact no
        · exact ih j p (by omega)
      | some k =>
        rw [e,Within] at ih
        obtain ⟨low,high,oc,first⟩ := ih
        refine ⟨by omega,by omega,oc,?_⟩
        intro j le lt
        rcases Nat.eq_or_lt_of_le le with rfl|p
        · exact no
        · exact first j p lt

-- spec: text.search
def find (xs : List UInt8) (c : Char) := scan xs c 0 xs.length

-- spec: text.search
def First (xs : List UInt8) (c : Char) : Option Nat → Prop
  | none => ∀ j, ¬ Occurs xs j c
  | some i => Occurs xs i c ∧ ∀ j, j < i → ¬ Occurs xs j c

-- spec: text.search
theorem earliest (xs : List UInt8) (c : Char) : First xs c (find xs c) := by
  have h : Within xs c 0 xs.length (find xs c) := scanned ..
  cases a : find xs c with
  | none =>
    rw [a,Within,Nat.zero_add] at h
    exact fun j oc => h j (Nat.zero_le _) (inside oc) oc
  | some i =>
    rw [a,Within] at h
    exact ⟨h.2.2.1,fun j => h.2.2.2 j (Nat.zero_le _)⟩

-- spec: text.search
theorem unique {xs : List UInt8} {c : Char} {a b : Option Nat}
    (x : First xs c a) (y : First xs c b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact False.elim (x j y.1)
  | some i =>
    cases b with
    | none => exact False.elim (y i x.1)
    | some j =>
      exact congrArg some (Nat.le_antisymm
        (Nat.le_of_not_lt (fun h => x.2 _ h y.1))
        (Nat.le_of_not_lt (fun h => y.2 _ h x.1)))

-- spec: text.search
theorem contract (xs : List UInt8) (c : Char) (out : Option Nat) :
    find xs c = out ↔ First xs c out :=
  ⟨fun h => h ▸ earliest xs c,fun h => unique (earliest xs c) h⟩

-- spec: text.search
def stage (s : ViewText.Text w) : Stage Char (Option Nat) Unit :=
  Stage.ofDecision (E := Unit) (fun c => .ok (find (ViewText.model s) c))
    (First (ViewText.model s)) (fun c out => by rw [Except.ok.injEq]; exact contract ..)

-- spec: text.search text.boundary text.slice text.decode
theorem usable (s : ViewText.Text w) (c : Char) (i : Nat)
    (ok : find (ViewText.model s) c = some i) :
    i < 2^w ∧ TextInterval.Written (ViewText.model s) ⟨none,some i⟩ ∧
    TextInterval.Written (ViewText.model s) ⟨some (i + width c),none⟩ ∧
    TextRune.read (ViewText.model s) i = ⟨c,width c⟩ := by
  have h := ((contract ..).mp ok).1
  obtain ⟨a,b⟩ := positions (xs := ViewText.model s) s.valid h
  exact ⟨Nat.lt_trans (inside h) s.bytes.content.fits,
    by simp [TextInterval.Written,a],by simp [TextInterval.Written,b],
    by simp only [TextRune.read,forced h]⟩

end Reference.Validity.TextFind

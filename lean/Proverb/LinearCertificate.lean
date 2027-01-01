/-!
# Certificates of linear arithmetic (`logic.hole.linear.certificate`)

`Lin.Holds s` is a statement about natural numbers, written as the numeral
`s`: for all `x0 .. xk`, some comparisons imply another one, or `False`.
`Lin.ok s c` checks the steps `c` of a proof of it by adding up its
comparisons, and `Lin.holds` says that a statement whose steps check is true.

Both kernels have the three as primitives. Lean's computes them from the
definitions here; the compiler's computes `Lin.Holds` and `Lin.ok` of numerals
in Rust, and must find the same (`cargo xtask diff-proof`). The theorem is
proved here, so it is not trusted.
-/
namespace Lin

/-- A sum of natural numbers: `mul` and `mulr` have the factor on either side,
as the terms of a program have. -/
inductive Sum where
  | num (n : Nat)
  | atom (i : Nat)
  | succ (a : Sum)
  | add (a b : Sum)
  | mul (k : Nat) (a : Sum)
  | mulr (a : Sum) (k : Nat)

/-- For all `atoms` numbers, `facts` imply `goal`, or `False` if there is
none; a pair is the comparison `l <= r`. -/
structure Statement where
  atoms : Nat
  facts : List (Sum × Sum)
  goal : Option (Sum × Sum)

/-! ## Reading a numeral

The digits of a numeral are a list of words, each a list of numbers: a `9`
stands before each word and an `8` between two of its numbers, which are in
base 8. A numeral is stored in decimal, so the compiler reads the words
without any arithmetic. -/

/-- The words of `n`, the last digit first: `word` holds the numbers read
after `number`, whose next digit counts `unit`. -/
def read : (fuel n number unit : Nat) → (word : List Nat) → List (List Nat) → List (List Nat)
  | 0, _, _, _, _, out => out
  | fuel + 1, n, number, unit, word, out =>
    if n = 0 then out
    else if n % 10 = 9 then read fuel (n / 10) 0 1 [] ((number :: word) :: out)
    else if n % 10 = 8 then read fuel (n / 10) 0 1 (number :: word) out
    else read fuel (n / 10) (number + n % 10 * unit) (unit * 8) word out

def words (n : Nat) : List (List Nat) := read n n 0 1 [] []

/-- A statement in postfix form, `sums` holding the sums not yet used. The two
that are left at the end are the goal. -/
def statement (atoms : Nat) : List (List Nat) → (sums : List Sum) → List (Sum × Sum) → Option Statement
  | [0, n] :: w, st, fs => statement atoms w (.num n :: st) fs
  | [1, i] :: w, st, fs => if i < atoms then statement atoms w (.atom i :: st) fs else none
  | [2] :: w, a :: st, fs => statement atoms w (.succ a :: st) fs
  | [3] :: w, b :: a :: st, fs => statement atoms w (.add a b :: st) fs
  | [4, k] :: w, a :: st, fs => statement atoms w (.mul k a :: st) fs
  | [5, k] :: w, a :: st, fs => statement atoms w (.mulr a k :: st) fs
  | [6] :: w, [r, l], fs => statement atoms w [] ((l, r) :: fs)
  | [], [r, l], fs => some ⟨atoms, fs.reverse, some (l, r)⟩
  | [], [], fs => some ⟨atoms, fs.reverse, none⟩
  | _, _, _ => none

/-- The statement `s` writes. One has no more atoms than words. -/
def Statement.read (s : Nat) : Option Statement :=
  match words s with
  | [atoms] :: w => if atoms ≤ w.length then statement atoms w [] [] else none
  | _ => none

/-! ## What a statement says

Lean's kernel unfolds an `abbrev` before the other side of a comparison. That
side is a term of the program, such as `2 ^ 128`, which it may not get to the
end of. -/

abbrev nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

abbrev Sum.value (xs : List Nat) : Sum → Nat
  | num n => n
  | atom i => nth xs i
  | succ a => Nat.succ (a.value xs)
  | add a b => Nat.add (a.value xs) (b.value xs)
  | mul k a => Nat.mul k (a.value xs)
  | mulr a k => Nat.mul (a.value xs) k

abbrev implied (xs : List Nat) (goal : Option (Sum × Sum)) : List (Sum × Sum) → Prop
  | [] => match goal with
    | some (l, r) => Nat.le (l.value xs) (r.value xs)
    | none => False
  | (l, r) :: fs => Nat.le (l.value xs) (r.value xs) → implied xs goal fs

/-- `P` of any `k` numbers. -/
abbrev all : Nat → (List Nat → Prop) → Prop
  | 0, P => P []
  | k + 1, P => ∀ x : Nat, all k fun xs => P (x :: xs)

abbrev Statement.Holds (s : Statement) : Prop := all s.atoms fun xs => implied xs s.goal s.facts

/-- What the statement `s` says. A numeral that writes none says nothing. -/
abbrev Holds (s : Nat) : Prop :=
  match Statement.read s with
  | some s => s.Holds
  | none => True

/-! ## Checking its proof

A row `c :: ks` says `c + k0 * x0 + k1 * x1 + .. <= 0`. -/

/-- `k * u + v`. -/
def plus (k : Int) : List Int → List Int → List Int
  | [], v => v
  | u :: us, [] => k * u :: plus k us []
  | u :: us, v :: vs => (k * u + v) :: plus k us vs

/-- The row of the atom `i`, `x <= 0`. -/
def unit : Nat → List Int
  | 0 => [1]
  | i + 1 => 0 :: unit i

def Sum.form : Sum → List Int
  | num n => [n]
  | atom i => 0 :: unit i
  | succ a => plus 1 a.form [1]
  | add a b => plus 1 a.form b.form
  | mul k a => plus k a.form []
  | mulr a k => plus k a.form []

/-- `l <= r` as a row. -/
def less (f : Sum × Sum) : List Int := plus (-1) f.2.form f.1.form

/-- `!(l <= r)` as a row, `r + 1 <= l`. -/
def denied (f : Sum × Sum) : List Int := plus 1 (plus (-1) f.1.form f.2.form) [1]

def Statement.rows (s : Statement) : List (List Int) :=
  let facts := s.facts.reverse.map less
  match s.goal with
  | some g => denied g :: facts
  | none => facts

/-- Each of `ks` divided by `g`, if `g` divides them all. -/
def exact (g : Int) : List Int → Option (List Int)
  | [] => some []
  | k :: ks => if k % g = 0 then (exact g ks).map (k / g :: ·) else none

/-- The row divided by `g`, its constant rounded up, if `g` divides the rest. -/
def divide (g : Nat) : List Int → Option (List Int)
  | [] => if g = 0 then none else some []
  | c :: ks => if g = 0 then none else (exact g ks).map (-(-c / g) :: ·)

/-- Whether the row `sum` is false for all numbers: `c + .. <= 0` with `c`
positive and nothing negative after it. -/
def impossible : List Int → Bool
  | [] => false
  | c :: ks => decide (0 < c) && ks.all fun k => decide (0 ≤ k)

/-- Runs the steps of a proof over `rows`, the statement's at first, and `sum`,
the row being made of them:

* `[0, i, k]` adds `k` times the row `i`, the newest one being row 0;
* `[1, i, k]` adds `k` times `0 <= x` for the atom `i`;
* `[2, g]` divides by `g`, which divides every coefficient, and rounds;
* `[3]` makes the sum a row, and begins a new one. -/
def run (atoms : Nat) : List (List Nat) → (rows : List (List Int)) → (sum : List Int) → Bool
  | [], _, sum => impossible sum
  | [0, i, k] :: p, rows, sum =>
    match rows[i]? with
    | some row => run atoms p rows (plus k row sum)
    | none => false
  | [1, i, k] :: p, rows, sum =>
    if i < atoms then run atoms p rows (plus (-k) (0 :: unit i) sum) else false
  | [2, g] :: p, rows, sum =>
    match divide g sum with
    | some sum => run atoms p rows sum
    | none => false
  | [3] :: p, rows, sum => run atoms p (sum :: rows) []
  | _ :: _, _, _ => false

/-- Whether the steps `c` prove the statement `s`. -/
def ok (s c : Nat) : Bool :=
  match Statement.read s with
  | some s => run s.atoms (words c) s.rows []
  | none => false

/-! ## The theorem -/

/-- What the row `ks` adds up to at `xs`. -/
def dot : List Nat → List Int → Int
  | _, [] => 0
  | [], _ :: _ => 0
  | x :: xs, k :: ks => x * k + dot xs ks

theorem dot_nil (xs : List Nat) : dot xs [] = 0 := by cases xs <;> rfl

theorem dot_plus (k : Int) (xs : List Nat) (u v : List Int) :
    dot xs (plus k u v) = k * dot xs u + dot xs v := by
  induction xs generalizing u v with
  | nil => cases u <;> cases v <;> simp [plus, dot]
  | cons x xs ih =>
    cases u with
    | nil => simp [plus, dot]
    | cons a u =>
      cases v with
      | nil => simp only [plus, dot, ih, dot_nil, Int.mul_add]; grind
      | cons b v => simp only [plus, dot, ih, Int.mul_add]; grind

theorem dot_unit (xs : List Nat) (i : Nat) : dot xs (unit i) = nth xs i := by
  induction xs generalizing i with
  | nil => cases i <;> simp [unit, dot, nth]
  | cons x xs ih => cases i <;> simp [unit, dot, nth, dot_nil, ih]

theorem value_form (xs : List Nat) (a : Sum) : dot (1 :: xs) a.form = (a.value xs : Int) := by
  induction a with
  | num n => simp [Sum.form, Sum.value, dot, dot_nil]
  | atom i => simp [Sum.form, Sum.value, dot, dot_unit]
  | succ a ih => simp [Sum.form, Sum.value, dot_plus, ih, dot, dot_nil]
  | add a b iha ihb => simp [Sum.form, Sum.value, dot_plus, iha, ihb]
  | mul k a ih => simp [Sum.form, Sum.value, dot_plus, ih, dot]
  | mulr a k ih => simp [Sum.form, Sum.value, dot_plus, ih, dot, Int.mul_comm]

theorem dot_less (xs : List Nat) (f : Sum × Sum) (h : Nat.le (f.1.value xs) (f.2.value xs)) :
    dot (1 :: xs) (less f) ≤ 0 := by
  have h : f.1.value xs ≤ f.2.value xs := h
  simp only [less, dot_plus, value_form]
  omega

theorem dot_denied (xs : List Nat) (f : Sum × Sum) (h : ¬ Nat.le (f.1.value xs) (f.2.value xs)) :
    dot (1 :: xs) (denied f) ≤ 0 := by
  have h : ¬ f.1.value xs ≤ f.2.value xs := h
  simp only [denied, dot_plus, value_form, dot, dot_nil]
  omega

theorem dot_exact (g : Int) (xs : List Nat) (ks qs : List Int) (h : exact g ks = some qs) :
    dot xs ks = g * dot xs qs := by
  induction ks generalizing xs qs with
  | nil => simp [exact] at h; subst h; simp [dot]
  | cons k ks ih =>
    simp only [exact] at h
    split at h
    · rename_i d
      cases e : exact g ks with
      | none => simp [e] at h
      | some ps =>
        simp [e] at h
        subst h
        cases xs with
        | nil => simp [dot]
        | cons x xs =>
          have hk : g * (k / g) = k := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero d)
          simp only [dot, ih xs ps e, Int.mul_add]
          rw [← Int.mul_assoc, Int.mul_comm g x, Int.mul_assoc, hk]
    · simp at h

theorem dot_divide (g : Nat) (xs : List Nat) (r q : List Int) (e : divide g r = some q)
    (h : dot (1 :: xs) r ≤ 0) : dot (1 :: xs) q ≤ 0 := by
  cases r with
  | nil =>
    simp only [divide] at e
    split at e <;> simp at e
    subst e
    exact h
  | cons c ks =>
    simp only [divide] at e
    split at e
    · simp at e
    · rename_i hg
      cases d : exact g ks with
      | none => simp [d] at e
      | some qs =>
        simp only [d, Option.map_some, Option.some.injEq] at e
        subst e
        simp only [dot] at h ⊢
        rw [dot_exact g xs ks qs d] at h
        have pos : (0 : Int) < g := by omega
        have : dot xs qs ≤ -c / g := by
          apply (Int.le_ediv_iff_mul_le pos).mpr
          rw [Int.mul_comm]
          omega
        omega

theorem dot_nonneg (xs : List Nat) (ks : List Int) (h : (ks.all fun k => decide (0 ≤ k)) = true) :
    0 ≤ dot xs ks := by
  induction ks generalizing xs with
  | nil => simp [dot_nil]
  | cons k ks ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases xs with
    | nil => simp [dot]
    | cons x xs =>
      have := ih xs h.2
      have := Int.mul_nonneg (Int.natCast_nonneg x) h.1
      simp only [dot]
      omega

theorem impossible_pos (xs : List Nat) (r : List Int) (h : impossible r = true) : 0 < dot (1 :: xs) r := by
  cases r with
  | nil => simp [impossible] at h
  | cons c ks =>
    simp only [impossible, Bool.and_eq_true, decide_eq_true_eq] at h
    have low := dot_nonneg xs ks h.2
    simp only [dot]
    omega

/-- Rows that hold, and a sum that holds, have no refutation. -/
theorem run_false (atoms : Nat) (xs : List Nat) (p : List (List Nat)) (rows : List (List Int)) (sum : List Int)
    (hr : ∀ r ∈ rows, dot (1 :: xs) r ≤ 0) (hs : dot (1 :: xs) sum ≤ 0) : run atoms p rows sum = false := by
  fun_induction run atoms p rows sum with
  | case1 _ sum =>
    cases h : impossible sum with
    | false => rfl
    | true => have := impossible_pos xs sum h; omega
  | case2 i k p rows sum row e ih =>
    apply ih hr
    have := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ -dot (1 :: xs) row by
      have := hr row (List.mem_of_getElem? e); omega)
    rw [Int.mul_neg] at this
    rw [dot_plus]
    omega
  | case4 i k p rows sum _ ih =>
    apply ih hr
    have := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ dot (1 :: xs) (0 :: unit i) by
      simp only [dot, dot_unit]; omega)
    rw [dot_plus, Int.neg_mul]
    omega
  | case6 g p rows sum q e ih => exact ih hr (dot_divide g xs sum q e hs)
  | case8 p rows sum ih =>
    refine ih (fun r m => ?_) (by simp [dot])
    cases m with
    | head => exact hs
    | tail _ m => exact hr r m
  | _ => rfl

theorem implied_of (xs : List Nat) (goal : Option (Sum × Sum)) (fs : List (Sum × Sum))
    (h : (∀ f ∈ fs, Nat.le (f.1.value xs) (f.2.value xs)) → implied xs goal []) : implied xs goal fs := by
  induction fs with
  | nil => exact h (by simp)
  | cons f fs ih =>
    intro hf
    apply ih
    intro all
    apply h
    intro g m
    cases m with
    | head => exact hf
    | tail _ m => exact all g m

theorem all_of (k : Nat) (P : List Nat → Prop) (h : ∀ xs, P xs) : all k P := by
  induction k generalizing P with
  | zero => exact h []
  | succ k ih => exact fun x => ih _ fun xs => h (x :: xs)

/-- A statement whose steps check is true. -/
theorem holds (s c : Nat) (h : ok s c = true) : Holds s := by
  unfold ok at h
  unfold Holds
  split at h
  · rename_i s _
    apply all_of
    intro xs
    apply implied_of
    intro facts
    have refuted (hr : ∀ r ∈ s.rows, dot (1 :: xs) r ≤ 0) : False := by
      rw [run_false s.atoms xs (words c) s.rows [] hr (by simp [dot])] at h
      cases h
    have less : ∀ r ∈ s.facts.reverse.map less, dot (1 :: xs) r ≤ 0 := by
      intro r m
      simp only [List.map_reverse, List.mem_reverse, List.mem_map] at m
      obtain ⟨f, m, e⟩ := m
      exact e ▸ dot_less xs f (facts f m)
    unfold implied
    simp only [Statement.rows] at refuted
    split
    · rename_i l r e
      rw [e] at refuted
      apply Classical.byContradiction
      intro no
      apply refuted
      intro r m
      cases m with
      | head => exact dot_denied xs _ no
      | tail _ m => exact less r m
    · rename_i e
      rw [e] at refuted
      exact refuted less
  · cases h

end Lin

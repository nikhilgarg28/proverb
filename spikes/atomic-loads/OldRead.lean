/-! What may the proof of an atomic load assume about the deposit of an older write?

A reviewer's case: W1 publishes `A` with deposit `d1`, a read-modify-write takes the part of `d1` that
can't be copied and publishes `B`, W3 publishes `A` with `d3`. A load sees W1. What justifies joining
the copyable part of `d1` with the reader's stake? -/

/-- The books of one Corp: stakes that can be joined, and which joins are valid. -/
class Books (R : Type) where
  one : R
  mul : R → R → R
  valid : R → Prop
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  part : ∀ a b, valid (mul a b) → valid a

namespace OldRead
open Books
variable {R : Type} [Books R]
local infixl:70 " ⋅ " => Books.mul

theorem mul_one' (a : R) : a ⋅ one = a := by rw [comm, one_mul]
theorem swap (a b c : R) : a ⋅ b ⋅ c = a ⋅ c ⋅ b := by rw [assoc, comm b c, ← assoc]

/-- An exchange that the Corp allows: `a` for `b`, whatever else is in the books. -/
def Exch (a b : R) : Prop := ∀ f, valid (a ⋅ f) → valid (b ⋅ f)

/-- A stake that can be copied. -/
def Copy (c : R) : Prop := c ⋅ c = c

/-- One step of anybody: some part of the books is exchanged. A take, a send, a birth, a retire, and a
`store` that leaves the covered deposit where it is are all of this form. -/
inductive Step : R → R → Prop
  | mk {a b : R} (f : R) (h : Exch a b) : Step (a ⋅ f) (b ⋅ f)

inductive Run : R → R → Prop
  | nil (g : R) : Run g g
  | cons {g h k : R} : Run g h → Step h k → Run g k

theorem run_valid {g h : R} (r : Run g h) : valid g → valid h := by
  induction r with
  | nil => exact id
  | cons _ s ih => intro v; cases s with | mk f e => exact e f (ih v)

/-- A copyable part of the books can be written down once more. -/
theorem copy_add {g c r : R} (hc : Copy c) (hg : g = c ⋅ r) : g ⋅ c = g := by
  subst hg; rw [swap, hc]

/-- **Copies stay.** Whatever was copyable in the books at one time is valid beside the books at every
later time, although nobody kept it and what held it has been taken apart since. -/
theorem copies_stay {g h c r : R} (hr : Run g h) (v : valid g) (hc : Copy c) (hg : g = c ⋅ r) :
    valid (h ⋅ c) := by
  induction hr with
  | nil => rw [copy_add hc hg]; exact v
  | cons _ s ih =>
    cases s with
    | mk f e => have := ih; rw [assoc] at this ⊢; exact e _ this

/-- **A load of an old write.** `d` was in the books when it was written. Later the reader has `x`. Then `x`
and the copyable part `c` of `d` are valid together, also after `d` was taken, covered, or written again. -/
theorem old_read {g h d c n x rest rest' : R} (hr : Run g h) (v : valid g)
    (hg : g = d ⋅ rest) (hd : d = c ⋅ n) (hc : Copy c) (hh : h = x ⋅ rest') : valid (x ⋅ c) := by
  have h1 := copies_stay hr v hc (r := n ⋅ rest) (by rw [hg, hd, assoc])
  rw [hh, swap] at h1; exact part _ _ h1

/-- Giving out the copy is itself an exchange of what is in the books, so it creates nothing: the books with the
copy are again books that a run can reach, and `x` gains only `c`. -/
theorem copy_creates_nothing {g h c r : R} (hr : Run g h) (v : valid g) (hc : Copy c) (hg : g = c ⋅ r)
    {k : R} (hk : Run (h ⋅ c) k) : valid k := run_valid hk (copies_stay hr v hc hg)

/-- A `store` covers a deposit `d` that nobody has. The block can still be retired: the retire is an exchange, so
it goes through beside `d`. -/
theorem retire_beside {full after d rest : R} (h : Exch full after) (v : valid (full ⋅ (d ⋅ rest))) :
    valid (after ⋅ (d ⋅ rest)) := h _ v

/-! ### Why only the copyable part

Three tokens at most. W1 leaves one token at `l`, somebody takes it, and the reader gets it another way. The reader has
three, and each of its steps was allowed. If the load of the old write could assume that all of the old deposit is valid
beside the reader's stake, it would have a proof of `4 ≤ 3`. -/

structure Tok where n : Nat

instance : Books Tok where
  one := ⟨0⟩
  mul a b := ⟨a.n + b.n⟩
  valid a := a.n ≤ 3
  assoc a b c := by simp [Nat.add_assoc]
  comm a b := by simp [Nat.add_comm]
  one_mul a := by simp
  part a b h := by simp only at h ⊢; omega

/-- W1's deposit, the reader's own two, and the run that brings the third one to the reader. -/
example : ∃ (d x x' : Tok), valid (d ⋅ x) ∧ Run (d ⋅ x) (x' : Tok) ∧ ¬ valid (d ⋅ x') :=
  ⟨⟨1⟩, ⟨2⟩, ⟨3⟩, by show 1 + 2 ≤ 3; omega, .nil _, by show ¬ (1 + 3 ≤ 3); omega⟩

/-- The copyable part of a token is nothing, so the rule now gives the reader nothing here. -/
example (c : Tok) (h : Copy c) : c = one := by
  have : c.n + c.n = c.n := congrArg Tok.n h
  cases c; simp only at this; show Tok.mk _ = Tok.mk 0; congr; omega

/-! ### The history from the review

`d1` = "node `a` is frozen" (copyable) and "the head is mine" (not). A taker gets the second and publishes `B`. A third write
publishes `A` again with `d3`. The reader sees the first write. -/

section history
variable (fro : R) (own own2 d3 dB x y rest : R)

/-- W1 is in the books, a read-modify-write takes `own` and leaves `dB`, a later one writes `A` with `d3`. A reader with `x` that sees W1 gets
`fro` and stays valid. -/
theorem history (hf : Copy fro) (v : valid (fro ⋅ own ⋅ (x ⋅ rest)))
    (take : Exch (fro ⋅ own) (own2 ⋅ dB)) (again : Exch (own2 ⋅ dB) (y ⋅ d3)) : valid (x ⋅ fro) :=
  old_read (g := fro ⋅ own ⋅ (x ⋅ rest)) (h := y ⋅ d3 ⋅ (x ⋅ rest)) (d := fro ⋅ own) (n := own)
    (rest' := y ⋅ d3 ⋅ rest)
    (.cons (.cons (.nil _) (.mk _ take)) (.mk _ again)) v rfl rfl hf
    (by rw [← assoc, comm (y ⋅ d3) x, assoc])
end history

#print axioms old_read
#print axioms history
end OldRead

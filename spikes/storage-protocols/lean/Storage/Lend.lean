/-
Lending: Stakes made of keyed pieces.

A node's Stake is a *pool*: a count for every key `(w, r)` plus an agreed
record (the node's `next`).  Valid pools hold each key at most once and
never disagree on the record.  The whole node is the pool holding every
key `(w, r)` with `r < N`; a hazard-protected reader holds one key.

Two facts make the hazard-pointer proof go through:

* `two_full_conflict`: row `N` is never lent, so two pools that both hold
  every key with `r < N` can't coexist.  Hence an address has one owner,
  whatever generation it is in.
* `conserve`: if every event's exchange keeps a key's count unchanged
  (what it consumes = what it produces), then that count over any closed
  cut equals the initial count.  A collector uses it to show that the
  pieces in its hand are every piece there is.
-/
import Storage.Graph

namespace Storage.Lend
open Charter Classical

/-! ### Counts: a key held at most once -/

abbrev Cnt := Nat

instance : Charter Cnt where
  join a b := (a : Nat) + (b : Nat)
  valid a := (a : Nat) ≤ 1
  empty := (0 : Nat)
  comm a b := Nat.add_comm (a : Nat) b
  assoc a b c := Nat.add_assoc (a : Nat) b c
  unit a := Nat.add_zero (a : Nat)
  valid_part a b h := Nat.le_trans (Nat.le_add_right (a : Nat) b) h
  valid_empty := Nat.zero_le 1

/-! ### Agreement: a record every holder sees the same -/

inductive Ag where
  | none
  | some (n : Nat)
  | top
  deriving DecidableEq

namespace Ag

def join : Ag → Ag → Ag
  | none, x => x
  | some a, none => some a
  | some a, some b => if a = b then some a else top
  | _, _ => top

@[simp] theorem join_none (x : Ag) : join x none = x := by cases x <;> rfl
@[simp] theorem none_join (x : Ag) : join none x = x := rfl
@[simp] theorem top_join (x : Ag) : join top x = top := by cases x <;> rfl
@[simp] theorem join_top (x : Ag) : join x top = top := by cases x <;> rfl
@[simp] theorem some_join_some (a b : Nat) :
    join (some a) (some b) = if a = b then some a else top := rfl

theorem comm' (a b : Ag) : join a b = join b a := by
  cases a <;> cases b <;> simp
  rename_i a b
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem assoc' (a b c : Ag) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp
  all_goals (repeat' split) <;> simp_all

instance : Charter Ag where
  join := join
  valid x := x ≠ top
  empty := none
  comm := comm'
  assoc := assoc'
  unit a := join_none a
  valid_part a b h := by intro ha; subst ha; exact h (top_join b)
  valid_empty := by simp

theorem agree {a b : Nat} (h : Charter.valid (Charter.join (some a) (some b) : Ag)) : a = b := by
  refine Classical.byContradiction fun hne => h ?_
  show join (some a) (some b) = top; simp [hne]

/-- A valid join with a recorded value keeps that value. -/
theorem join_some_valid {a : Nat} {x : Ag} (h : Charter.valid (Charter.join (some a) x : Ag)) :
    Charter.join (some a) x = (some a : Ag) := by
  cases x with
  | none => rfl
  | some b =>
    have := agree h; subst this
    show join (some a) (some a) = some a; simp
  | top => exact absurd (join_top _) h

end Ag

/-! ### Pools -/

/-- A pool: a count for every key `(w, r)`, and the agreed record. -/
abbrev Pool := (Nat → Nat → Cnt) × Ag

def keys (p : Pool) (w r : Nat) : Nat := p.1 w r

@[simp] theorem keys_join (p q : Pool) (w r : Nat) :
    keys (Charter.join p q) w r = keys p w r + keys q w r := rfl
@[simp] theorem keys_empty (w r : Nat) : keys (Charter.empty : Pool) w r = 0 := rfl

theorem valid_keys {p : Pool} (h : Charter.valid p) (w r : Nat) : keys p w r ≤ 1 := h.1 w r

/-- The whole node: every key `(w, r)` with `r < N`, recording `x`. -/
def full (N : Nat) (x : Ag) : Pool := (fun _ r => (if r < N then 1 else 0 : Nat), x)

/-- One key, no record. -/
def piece (w r : Nat) : Pool := (fun w' r' => (if w' = w ∧ r' = r then 1 else 0 : Nat), Ag.none)

/-- A pool holds the node when it holds every key with `r < N`. -/
def Whole (N : Nat) (p : Pool) : Prop := ∀ w r, r < N → keys p w r = 1

theorem whole_full (N : Nat) (x : Ag) : Whole N (full N x) := by
  intro w r hr; simp [keys, full, hr]

/-- Two holders of the whole node can't coexist: they'd both hold key `(N, 0)`. -/
theorem two_full_conflict {N : Nat} (hN : 0 < N) {p q : Pool} (hp : Whole N p) (hq : Whole N q)
    (h : Charter.valid (Charter.join p q)) : False := by
  have := valid_keys h N 0
  rw [keys_join, hp N 0 hN, hq N 0 hN] at this
  omega

/-- A holder of the whole node excludes any holder of a key below `N`. -/
theorem whole_excludes {N : Nat} {p q : Pool} (hp : Whole N p) {w r : Nat} (hr : r < N)
    (hq : 0 < keys q w r) (h : Charter.valid (Charter.join p q)) : False := by
  have := valid_keys h w r
  rw [keys_join, hp w r hr] at this
  omega

/-- Two holders that both record a value agree on it. -/
theorem record_agree {p q : Pool} {a b : Nat} (hp : p.2 = Ag.some a) (hq : q.2 = Ag.some b)
    (h : Charter.valid (Charter.join p q)) : a = b := by
  have h2 : Charter.valid (Charter.join p.2 q.2 : Ag) := h.2
  rw [hp, hq] at h2
  exact Ag.agree h2

/-! ### Joins of pools, key by key -/

theorem keys_big {α : Type} (l : List α) (g : α → Pool) (w r : Nat) :
    keys (big l g) w r = (l.map (fun a => keys (g a) w r)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [big_cons, ih]

/-! ### Conservation of a count over closed cuts -/

section Conserve
open Graph
variable {R : Type} [Charter R] {X : Exec} {Φ : Flow R} (hX : X.ok) (hΦ : Φ.wf X)
include hX hΦ

/-- If a count adds up over joins, and every event's exchange keeps it
    (what it consumes counts the same as what it produces), then over any
    closed cut it equals the initial count. -/
theorem conserve (κ : R → Nat) (hj : ∀ a b, κ (join a b) = κ a + κ b) :
    (∀ e, e < X.N →
      κ (join (join (Φ.pre X e) (big (Φ.wd e) Φ.dep)) (big (Φ.cp e) (fun w => Φ.pers (Φ.dep w))))
        = κ (join (Φ.post e) (Φ.out e))) →
    ∀ n c, csize X c = n → Closed X c → κ (total X Φ c) = κ (big (List.range X.nt) Φ.init) := by
  intro hev n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn hc
  by_cases hz : n = 0
  · subst hz; rw [total_empty hX hΦ c hc hn]
  · obtain ⟨e, c', G, eIn, _, hc', hlt, _, h', h⟩ := cut_step hX hΦ c hc (by omega)
    have IH := ih _ (by omega) c' rfl hc'
    rw [h', hj, hev e eIn.1, ← hj] at IH
    rw [h]; exact IH

end Conserve

end Storage.Lend

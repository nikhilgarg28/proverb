/-
A lock, the counts of `Arc` and a queue in a ring, proved with the rule for
atomic steps (RFC 0134 `mach.atomic.step`, with the clause of RFC 0160). For
each step that needs an order there is also a proof that the rule refuses it
with a weaker one.

A protocol is given by its stakes and by what lies with each value (`brings`).
Here a stake is out with others when their join is valid; each protocol's
books are its values and deposits.
-/
import Proverb.Machine.Race
import Proverb.Machine.ByteHeap

namespace Proverb.Machine.Protocols
open Charter Race

structure Order where
  acq : Bool
  rel : Bool

def relaxed : Order := ⟨false, false⟩
def acquire : Order := ⟨true, false⟩
def release : Order := ⟨false, true⟩

section
variable {R : Type _} [Charter R] {V : Type _}

/-- What may be exchanged for what, whatever else is out. -/
def Exch (a b : R) : Prop := ∀ f, valid (join a f) → valid (join b f)

/-- What is taken needs no acquire: it could be had whatever deposit lies there. -/
def Free (brings : V → R → Prop) (stores : Prop) (kept sent taken : R) : Prop :=
  ∀ v d, brings v d → valid (join (join kept sent) d) →
    ∃ v' d', brings v' d' ∧ (stores → d' = d) ∧ Exch (join (join kept sent) d) (join (join kept taken) d')

/-- A step that sees a value with `d`, writes `w`, and turns the claim `x` into `y`. `late` is what may be used only
after an acquire fence. -/
def Rmw (brings : V → R → Prop) (stores : Prop) (o : Order) (x : R) (w : V) (d y late : R) : Prop :=
  ∃ kept sent taken d2, Exch x (join kept sent) ∧ y = join kept taken ∧
    Exch (join sent d) (join (join taken late) d2) ∧ brings w d2 ∧
    (sent ≠ empty → o.rel = true) ∧ (o.acq = false → Free brings stores kept sent taken)

def Store (brings : V → R → Prop) (o : Order) (x : R) (w : V) (y : R) : Prop :=
  ∃ sent d2, Exch x (join y sent) ∧ Exch sent d2 ∧ brings w d2 ∧ (sent ≠ empty → o.rel = true)

/-- A load that sees `d` and takes the copy `c` of a part of it. -/
def Load (brings : V → R → Prop) (stores : Prop) (o : Order) (x d c : R) : Prop :=
  join d c = d ∧ (o.acq = false → Free brings stores x empty c)

theorem Exch.refl (a : R) : Exch a a := fun _ h => h

/-- A load may see an old write whose deposit `d` was taken since, in the exchange of `a` and `d` for `b`. What it
copied is still valid then, beside all there is. -/
theorem copy_stays {a b c d f : R} (part : join d c = d) (taken : Exch (join a d) b)
    (h : valid (join (join a d) f)) : valid (join (join b c) f) := by
  rw [assoc]
  refine taken _ ?_
  rwa [← assoc, assoc a d c, part]

/-- A `store` writes over a deposit `d` that nobody took. It stays in the books, beside the new one. -/
theorem Store.over {brings : V → R → Prop} {o : Order} {x y d f : R} {w : V} (s : Store brings o x w y)
    (h : valid (join (join x d) f)) : ∃ d2, brings w d2 ∧ valid (join (join (join y d2) d) f) := by
  obtain ⟨sent, d2, h1, h2, h3, _⟩ := s
  refine ⟨d2, h3, ?_⟩
  have a := h1 (join d f) (by rwa [← assoc])
  have b := h2 (join y (join d f)) (by rwa [← assoc, comm sent y])
  rwa [← assoc, comm d2 y, ← assoc] at b
end

/-! ### A lock -/

namespace Lock
open ByteHeap (Own)

/-- The right to what the lock guards. -/
abbrev R := Own Unit
def key : R := .held ()

/-- The key lies in the open lock. -/
def brings (locked : Bool) (d : R) : Prop := d = if locked then .none else key

theorem key_once : ¬ valid (join key key) := fun h => h rfl

theorem lock : Rmw brings True acquire (.none : R) true key key .none :=
  ⟨.none, .none, key, .none, fun _ h => h, rfl, fun _ h => h, rfl, fun h => absurd rfl h, fun h => by cases h⟩

/-- Who has the key knows that the lock is locked, so nothing of value lies there. -/
theorem holder_knows {v : Bool} {d : R} (h : brings v d) (ok : valid (join key d)) : v = true ∧ d = empty := by
  cases v
  · cases h; exact absurd ok key_once
  · exact ⟨rfl, h⟩

theorem unlock : Store brings release key false (.none : R) :=
  ⟨key, key, fun _ h => h, fun _ h => h, rfl, fun _ => rfl⟩

theorem lock_relaxed : ¬ Rmw brings True relaxed (.none : R) true key key .none := by
  rintro ⟨kept, sent, taken, d2, h, hy, _, _, _, free⟩
  have := h key (by simp [valid, join, Own.combine, key])
  have none : kept = .none ∧ sent = .none := by
    clear h free hy
    cases kept <;> cases sent <;> simp_all [valid, join, Own.combine, key]
  obtain ⟨rfl, rfl⟩ := none
  cases (hy : key = taken)
  obtain ⟨_, _, _, _, e⟩ := free rfl true .none rfl (by simp [valid, join, Own.combine])
  have := e key (by simp [valid, join, Own.combine, key])
  exact key_once (valid_part _ _ (by rwa [assoc, assoc, comm _ key, ← assoc, ← assoc] at this))

theorem unlock_relaxed : ¬ Store brings relaxed key false (.none : R) := by
  rintro ⟨sent, d2, _, h2, h3, h4⟩
  have : sent = .none := Classical.byContradiction fun c => by cases h4 c
  subst this; cases h3
  exact key_once (h2 key (by simp [valid, join, Own.combine, key]))
end Lock

/-! ### The counts of `Arc` -/

namespace Counts
open ByteHeap (Own)

/-- `handles` is how many handles one has. The count lies at its place while there are handles. `last` is the right
to free the value, for who took the count from one to zero, and `dead` says that this has happened. -/
inductive One where
  | count (n : Nat)
  | last

@[ext] structure R where
  handles : Nat
  one : Own One
  dead : Prop

def R.ok (x : R) : Prop := x.one ≠ .bad ∧ (∀ n, x.one = .held (.count n) → x.handles ≤ n ∧ ¬ x.dead) ∧
  (x.one = .held .last → x.handles = 0) ∧ (x.dead → x.handles = 0)

instance : Charter R where
  join x y := ⟨x.handles + y.handles, join x.one y.one, x.dead ∨ y.dead⟩
  valid := R.ok
  empty := ⟨0, .none, False⟩
  comm x y := R.ext (Nat.add_comm _ _) (comm _ _) (propext or_comm)
  assoc x y z := R.ext (Nat.add_assoc _ _ _) (assoc _ _ _) (propext or_assoc)
  unit x := R.ext rfl (unit _) (propext ⟨fun h => h.elim id False.elim, .inl⟩)
  valid_part x y h := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨valid_part (R := Own One) _ _ h1, fun n e => ?_, fun e => ?_, fun d => ?_⟩
    · obtain ⟨a, b⟩ := h2 n (Own.keep h1 e)
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) a, fun d => b (.inl d)⟩
    · have := h3 (Own.keep h1 e); simp only at this; omega
    · have := h4 (.inl d); simp only at this; omega
  valid_empty := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

def handle : R := ⟨1, .none, False⟩
def count (n : Nat) : R := ⟨0, .held (.count n), False⟩
def last : R := ⟨0, .held .last, False⟩
def dead : R := ⟨0, .none, True⟩

def brings (n : Nat) (d : R) : Prop := d = if n = 0 then dead else count n

/-- A handle lets one read the value, the right to free it lets one write. They are never out together. -/
theorem apart : ¬ valid (join handle last) := fun h => by
  have := h.2.2.1 rfl; simp [handle, last, join] at this

/-- Who has a handle finds a count. -/
theorem holder_knows {n : Nat} {d f : R} (h : brings n d) (ok : valid (join (join handle d) f)) :
    ∃ m, n = m + 1 ∧ d = count (m + 1) := by
  cases n with
  | zero => cases h; have := (valid_part _ _ ok).2.2.2 (.inr trivial); simp [handle, dead, join] at this
  | succ m => exact ⟨m, rfl, by simpa [brings] using h⟩

theorem count_frame {n k : Nat} {f : R} : valid (join ⟨k, .held (.count n), False⟩ f) ↔
    f.one = .none ∧ k + f.handles ≤ n ∧ ¬ f.dead := by
  obtain ⟨a, o, d⟩ := f
  constructor
  · rintro ⟨h1, h2, _, _⟩
    have e : o = .none := by cases o <;> simp_all [join, Own.combine]
    subst e
    have := h2 n rfl
    exact ⟨rfl, this.1, fun c => this.2 (.inr c)⟩
  · rintro ⟨rfl, h2, h3⟩
    refine ⟨by simp [join, Own.combine], fun m e => ?_, fun e => ?_, fun c => ?_⟩
    · cases e; exact ⟨h2, by simpa [join] using h3⟩
    · cases e
    · exact absurd c (by simpa [join] using h3)

/-- `Arc::clone` is lent one handle and makes another one. `Relaxed` is enough: one more handle could be made
whatever the count is. -/
theorem clone (n : Nat) : Rmw brings False relaxed handle (n + 2) (count (n + 1)) (join handle handle) empty := by
  have more : ∀ n, Exch (join (join handle empty) (count (n + 1))) (join (join handle handle) (count (n + 2))) := by
    intro n f h
    have := count_frame.mp (show valid (join ⟨1, .held (.count (n + 1)), False⟩ f) by
      simpa [handle, count, join, Own.combine, Charter.empty] using h)
    have := count_frame (n := n + 2) (k := 2).mpr ⟨this.1, by omega, this.2.2⟩
    simpa [handle, count, join, Own.combine] using this
  refine ⟨handle, empty, handle, count (n + 2), fun _ h => by rwa [unit], rfl, fun f h => ?_, by simp [brings],
    fun h => absurd rfl h, fun _ v d hd ok => ?_⟩
  · have := count_frame.mp (show valid (join ⟨0, .held (.count (n + 1)), False⟩ f) by
      simpa [count, join, Own.combine, Charter.empty] using h)
    have := count_frame (n := n + 2) (k := 1).mpr ⟨this.1, by omega, this.2.2⟩
    simpa [handle, count, join, Own.combine, Charter.empty] using this
  · rw [unit] at ok
    obtain ⟨m, rfl, rfl⟩ := holder_knows (f := empty) hd (by rwa [unit])
    exact ⟨m + 2, _, by simp [brings], fun h => h.elim, more m⟩

/-- `Arc::drop` where others stay: it gives up its handle, and gets nothing. -/
theorem drop_other (n : Nat) : Rmw brings False release handle (n + 1) (count (n + 2)) empty empty := by
  refine ⟨empty, handle, empty, count (n + 1), fun _ h => by rwa [unit_left], (unit _).symm, fun f h => ?_,
    by simp [brings], fun _ => rfl, fun _ v d hd ok => ⟨v, d, hd, fun _ => rfl, fun f h => ?_⟩⟩
  · have := count_frame.mp (show valid (join ⟨1, .held (.count (n + 2)), False⟩ f) by
      simpa [handle, count, join, Own.combine] using h)
    have := count_frame (n := n + 1) (k := 0).mpr ⟨this.1, by omega, this.2.2⟩
    simpa [count, join, Own.combine, Charter.empty] using this
  · rw [unit_left] at h ⊢
    refine valid_part (join (join empty d) f) handle ?_
    rw [unit_left]
    have e : join (join d f) handle = join (join handle d) f := by ac_rfl
    rwa [e]

/-- `Arc::drop` of the last handle, with an acquire fence before the value is freed. -/
theorem drop_last : Rmw brings False release handle 0 (count 1) empty last := by
  refine ⟨empty, handle, empty, dead, fun _ h => by rwa [unit_left], (unit _).symm, fun f h => ?_, by simp [brings],
    fun _ => rfl, fun _ v d hd ok => ⟨v, d, hd, fun _ => rfl, fun f h => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := count_frame.mp (show valid (join ⟨1, .held (.count 1), False⟩ f) by
      simpa [handle, count, join, Own.combine] using h)
    have h0 : f.handles = 0 := by omega
    refine ⟨?_, fun n e => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      simp_all [last, dead, join, Own.combine, Charter.empty]
  · rw [unit_left] at h ⊢
    refine valid_part (join (join empty d) f) handle ?_
    rw [unit_left]
    have e : join (join d f) handle = join (join handle d) f := by ac_rfl
    rwa [e]

/-- Without a release, `drop` would have to keep its handle. -/
theorem drop_relaxed (n : Nat) (late : R) : ¬ Rmw brings False relaxed handle (n + 1) (count (n + 2)) empty late := by
  rintro ⟨kept, sent, taken, d2, _, _, h, hd, rel, _⟩
  have : sent = empty := Classical.byContradiction fun c => by cases rel c
  subst this
  cases (show d2 = count (n + 1) by simpa [brings] using hd)
  have := h ⟨n + 2, .none, False⟩ (by
    rw [unit_left]; exact count_frame.mpr ⟨rfl, by simp, fun c => c⟩)
  have := valid_part (join (count (n + 1)) ⟨n + 2, .none, False⟩) (join taken late) (by
    have e : join (join (count (n + 1)) ⟨n + 2, .none, False⟩) (join taken late) =
      join (join (join taken late) (count (n + 1))) ⟨n + 2, .none, False⟩ := by ac_rfl
    rwa [e])
  have := (count_frame.mp this).2.1
  simp only at this; omega

/-- Without an acquire, the last one may not free the value: with another count there would be handles left. -/
theorem free_without_acquire : ¬ Rmw brings False release handle 0 (count 1) last empty := by
  rintro ⟨kept, sent, taken, d2, h, hy, _, _, _, free⟩
  have hv : valid (join handle (⟨1, .held (.count 2), False⟩ : R)) := by
    rw [comm]; exact count_frame.mpr ⟨rfl, by simp [handle], fun c => c⟩
  have ok2 := h _ hv
  obtain ⟨v, d', hd, _, e⟩ := free rfl 2 (count 2) (by simp [brings]) (by
    refine valid_part _ (⟨1, .none, False⟩ : R) ?_
    rw [assoc]
    simpa [count, join, Own.combine] using ok2)
  have := e ⟨1, .none, False⟩ (by rw [assoc]; simpa [count, join, Own.combine] using ok2)
  rw [← hy] at this
  have := (valid_part (join last ⟨1, .none, False⟩) d' (by
    have e : join (join last ⟨1, .none, False⟩) d' = join (join last d') ⟨1, .none, False⟩ := by ac_rfl
    rwa [e])).2.2.1 rfl
  simp [last, join] at this
end Counts

/-! ### A queue in a ring

One thread puts in and one takes out. Each only loads and stores: a load gets
a copy of what the other one left, and what follows from it is the right to
more slots. -/

namespace Ring
open ByteHeap (Own)

/-- `put = (t, h)`: `t` were put in, and at least `h` are known to be taken out. `get = (h, t)`: `h` were taken
out, and at least `t` are known to be put in. `tail` and `head`: at least so many were put in and taken out. -/
@[ext] structure R (size : Nat) where
  put : Own (Nat × Nat)
  get : Own (Nat × Nat)
  tail : Nat
  head : Nat

variable {size : Nat}

structure R.ok (x : R size) : Prop where
  put : x.put ≠ .bad
  get : x.get ≠ .bad
  tail : ∀ t h, x.put = .held (t, h) → x.tail ≤ t ∧ t ≤ h + size
  head : ∀ h t, x.get = .held (h, t) → x.head ≤ h
  both : ∀ t h h' t', x.put = .held (t, h) → x.get = .held (h', t') → h ≤ h' ∧ t' ≤ t

instance : Charter (R size) where
  join x y := ⟨join x.put y.put, join x.get y.get, max x.tail y.tail, max x.head y.head⟩
  valid := R.ok
  empty := ⟨.none, .none, 0, 0⟩
  comm x y := R.ext (comm _ _) (comm _ _) (Nat.max_comm _ _) (Nat.max_comm _ _)
  assoc x y z := R.ext (assoc _ _ _) (assoc _ _ _) (Nat.max_assoc _ _ _) (Nat.max_assoc _ _ _)
  unit x := R.ext (unit _) (unit _) (Nat.max_zero _) (Nat.max_zero _)
  valid_part x y h := by
    refine ⟨valid_part (R := Own _) _ _ h.put, valid_part (R := Own _) _ _ h.get, fun t k e => ?_, fun k t e => ?_,
      fun t k k' t' e e' => h.both _ _ _ _ (Own.keep h.put e) (Own.keep h.get e')⟩
    · have := h.tail _ _ (Own.keep h.put e); simp only at this; omega
    · have := h.head _ _ (Own.keep h.get e); simp only at this; omega
  valid_empty := by constructor <;> simp

def putter (t h : Nat) : R size := ⟨.held (t, h), .none, 0, 0⟩
def getter (h t : Nat) : R size := ⟨.none, .held (h, t), 0, 0⟩
def tailIs (n : Nat) : R size := ⟨.none, .none, n, 0⟩
def headIs (n : Nat) : R size := ⟨.none, .none, 0, n⟩

/-- The slots that a stake may read and write: item `i` is in slot `i % size`. -/
def Has (x : R size) (slot : Nat) : Prop :=
  (∃ t h i, x.put = .held (t, h) ∧ t ≤ i ∧ i < h + size ∧ slot = i % size) ∨
  ∃ h t i, x.get = .held (h, t) ∧ h ≤ i ∧ i < t ∧ slot = i % size

/-- The two threads never have the same slot. -/
theorem apart {t h h' t' slot : Nat} (ok : valid (join (putter t h) (getter h' t') : R size))
    (a : Has (putter t h : R size) slot) (b : Has (getter h' t' : R size) slot) : False := by
  have both := ok.both t h h' t' rfl rfl
  rcases a with ⟨_, _, i, e, h1, h2, h3⟩ | ⟨_, _, _, e, _⟩
  · rcases b with ⟨_, _, _, e', _⟩ | ⟨_, _, j, e', h4, h5, h6⟩
    · cases e'
    · cases e; cases e'
      have d : (i - j) % size = 0 := Nat.sub_mod_eq_zero_of_mod_eq (h3.symm.trans h6)
      rw [Nat.mod_eq_of_lt (by omega)] at d
      omega
  · cases e

theorem putter_frame {t h : Nat} {f : R size} (n : Nat) : valid (join ⟨.held (t, h), .none, n, 0⟩ f) ↔
    f.put = .none ∧ f.get ≠ .bad ∧ n ≤ t ∧ f.tail ≤ t ∧ t ≤ h + size ∧
      ∀ h' t', f.get = .held (h', t') → f.head ≤ h' ∧ h ≤ h' ∧ t' ≤ t := by
  obtain ⟨p, g, tl, hd⟩ := f
  constructor
  · intro k
    have e : p = .none := by have := k.put; cases p <;> simp_all [join, Own.combine]
    subst e
    have eg : join Own.none g = g := unit_left _
    have := k.tail t h rfl
    refine ⟨rfl, by have := k.get; rwa [show (join _ _ : R size).get = join Own.none g from rfl, eg] at this,
      by simp only [join] at this; omega, by simp only [join] at this; simp only; omega, this.2, fun h' t' e => ?_⟩
    have e' : (join ⟨.held (t, h), .none, n, 0⟩ ⟨.none, g, tl, hd⟩ : R size).get = .held (h', t') := eg.trans e
    have a := k.head _ _ e'
    have b := k.both _ _ _ _ rfl e'
    simp only [join] at a
    exact ⟨by simp only; omega, b⟩
  · rintro ⟨rfl, h2, h3, h4, h5, h6⟩
    have eg : join Own.none g = g := unit_left _
    refine ⟨by simp [join, Own.combine], by show join Own.none g ≠ _; rwa [eg], fun a b e => ?_, fun a b e => ?_,
      fun a b c d e e' => ?_⟩
    · cases e; exact ⟨by simp only [join] at *; omega, h5⟩
    · have := h6 a b (eg.symm.trans e); simp only [join] at *; omega
    · cases e; exact (h6 c d (eg.symm.trans e')).2

theorem getter_frame {t h : Nat} {f : R size} (n : Nat) : valid (join ⟨.none, .held (h, t), 0, n⟩ f) ↔
    f.get = .none ∧ f.put ≠ .bad ∧ n ≤ h ∧ f.head ≤ h ∧
      ∀ t' h', f.put = .held (t', h') → f.tail ≤ t' ∧ t' ≤ h' + size ∧ h' ≤ h ∧ t ≤ t' := by
  obtain ⟨p, g, tl, hd⟩ := f
  constructor
  · intro k
    have e : g = .none := by have := k.get; cases g <;> simp_all [join, Own.combine]
    subst e
    have ep : join Own.none p = p := unit_left _
    have := k.head h t rfl
    refine ⟨rfl, by have := k.put; rwa [show (join _ _ : R size).put = join Own.none p from rfl, ep] at this,
      by simp only [join] at this; omega, by simp only [join] at this; simp only; omega, fun t' h' e => ?_⟩
    have e' : (join ⟨.none, .held (h, t), 0, n⟩ ⟨p, .none, tl, hd⟩ : R size).put = .held (t', h') := ep.trans e
    have a := k.tail _ _ e'
    have b := k.both _ _ _ _ e' rfl
    simp only [join] at a
    exact ⟨by simp only; omega, a.2, b⟩
  · rintro ⟨rfl, h2, h3, h4, h5⟩
    have ep : join Own.none p = p := unit_left _
    refine ⟨by show join Own.none p ≠ _; rwa [ep], by simp [join, Own.combine], fun a b e => ?_, fun a b e => ?_,
      fun a b c d e e' => ?_⟩
    · have := h5 a b (ep.symm.trans e); exact ⟨by simp only [join] at *; omega, this.2.1⟩
    · cases e; simp only [join] at *; omega
    · cases e'; exact (h5 a b (ep.symm.trans e)).2.2

def bringsTail (n : Nat) (d : R size) : Prop := d = tailIs n
def bringsHead (n : Nat) (d : R size) : Prop := d = headIs n

/-- `push`: having filled slot `t`, it gives the slot up and says that one more was put in. -/
theorem push {t h : Nat} (room : t < h + size) :
    Store bringsTail release (putter t h : R size) (t + 1) (putter (t + 1) h) := by
  refine ⟨tailIs (t + 1), _, fun f k => ?_, Exch.refl _, rfl, fun _ => rfl⟩
  obtain ⟨a, b, c, d, e, g⟩ := (putter_frame 0).mp k
  have := (putter_frame (size := size) (f := f) (t := t + 1) (h := h) (t + 1)).mpr
    ⟨a, b, Nat.le_refl _, by omega, by omega, fun h' t' e => ⟨(g h' t' e).1, (g h' t' e).2.1, by have := g h' t' e; omega⟩⟩
  simpa [putter, tailIs, join, Own.combine] using this

/-- `pop`: having emptied slot `h`, it gives the slot up and says that one more was taken out. -/
theorem pop {h t : Nat} : Store bringsHead release (getter h t : R size) (h + 1) (getter (h + 1) t) := by
  refine ⟨headIs (h + 1), _, fun f k => ?_, Exch.refl _, rfl, fun _ => rfl⟩
  obtain ⟨a, b, c, d, g⟩ := (getter_frame 0).mp k
  have := (getter_frame (size := size) (f := f) (t := t) (h := h + 1) (h + 1)).mpr
    ⟨a, b, Nat.le_refl _, by omega, fun t' h' e => by have := g t' h' e; omega⟩
  simpa [getter, headIs, join, Own.combine] using this

/-- Each side sees how far the other one is. -/
theorem see_tail (x : R size) (n : Nat) : Load bringsTail True acquire x (tailIs n) (tailIs n) :=
  ⟨by simp [tailIs, join, Own.combine], fun h => by cases h⟩

theorem see_head (x : R size) (n : Nat) : Load bringsHead True acquire x (headIs n) (headIs n) :=
  ⟨by simp [headIs, join, Own.combine], fun h => by cases h⟩

/-- What it saw gives it the slots up to there. -/
theorem more_items {h t n : Nat} : Exch (join (getter h t) (tailIs n) : R size) (getter h n) := by
  intro f k
  have := (getter_frame (size := size) (f := join (tailIs n) f) (t := t) (h := h) 0).mp (by
    rw [← assoc]; exact k)
  obtain ⟨a, b, _, d, g⟩ := this
  have ep : (join (tailIs n) f).put = f.put := unit_left _
  have eg : (join (tailIs n) f).get = f.get := unit_left _
  rw [ep] at b g; rw [eg] at a
  refine (getter_frame 0).mpr ⟨a, b, Nat.zero_le _, by simp only [tailIs, join] at d; omega, fun t' h' e => ?_⟩
  have := g t' h' e
  simp only [tailIs, join] at this; omega

theorem more_room {h t n : Nat} (up : h ≤ n) : Exch (join (putter t h) (headIs n) : R size) (putter t n) := by
  intro f k
  have := (putter_frame (size := size) (f := join (headIs n) f) (t := t) (h := h) 0).mp (by
    rw [← assoc]; exact k)
  obtain ⟨a, b, _, d, r, g⟩ := this
  have ep : (join (headIs n) f).put = f.put := unit_left _
  have eg : (join (headIs n) f).get = f.get := unit_left _
  rw [ep] at a; rw [eg] at b g
  refine (putter_frame 0).mpr ⟨a, b, Nat.zero_le _, by simp only [headIs, join] at d; omega, by omega, fun h' t' e => ?_⟩
  have := g h' t' e
  simp only [headIs, join] at this; omega

/-- With `Relaxed`, `push` cannot say that an item is there. -/
theorem push_relaxed {t h : Nat} : ¬ Store bringsTail relaxed (putter t h : R size) (t + 1) (putter (t + 1) h) := by
  rintro ⟨sent, d2, _, h2, rfl, rel⟩
  have : sent = empty := Classical.byContradiction fun c => by cases rel c
  subst this
  have := h2 (putter 0 0) (by
    rw [unit_left]; exact (putter_frame (size := size) (f := empty) (t := 0) (h := 0) 0).mpr (by simp [Charter.empty]))
  have := this.tail 0 0 (unit_left _)
  simp [tailIs, putter, join] at this

/-- With `Relaxed`, the other side learns nothing that it may use. -/
theorem see_tail_relaxed {h t n : Nat} (more : t < n) (fits : t ≤ h + size) :
    ¬ Load bringsTail True relaxed (getter h t : R size) (tailIs n) (tailIs n) := by
  rintro ⟨_, free⟩
  have k : valid (join (getter h t) (putter t h) : R size) := (getter_frame 0).mpr
    ⟨rfl, by simp [putter], Nat.zero_le _, Nat.zero_le _, fun t' h' e => by cases e; simp [putter, fits]⟩
  have e0 : (tailIs 0 : R size) = empty := rfl
  obtain ⟨v, d', _, _, e⟩ := free rfl 0 (tailIs 0) rfl (by rw [e0, unit, unit]; exact valid_part _ _ k)
  have := e (putter t h) (by rw [e0, unit, unit]; exact k)
  have := valid_part (join (tailIs n) (putter t h)) (join (getter h t) d') (by
    have e : join (join (tailIs n) (putter t h)) (join (getter h t) d') =
      join (join (join (getter h t) (tailIs n)) d') (putter t h : R size) := by ac_rfl
    rwa [e])
  have := (this.tail t h (unit_left _)).1
  simp only [tailIs, putter, join] at this; omega
end Ring

end Proverb.Machine.Protocols

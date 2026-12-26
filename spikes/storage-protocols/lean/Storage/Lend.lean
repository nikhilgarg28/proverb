/-
Lending: Stakes made of keyed units.

A node's Stake is a *pool* of units, one per key `(w, r)`. Each unit
carries the node's recorded `next` (or `none` before the first write), and
a valid pool never holds a key twice and never disagrees on the record.
Holding every key is exclusive ownership of the node (`Whole`); holding
one key lets you read `next` (a hazard-protected reader holds one).

Why units carry the record: a plain write changes the record, and that
must be frame-preserving. A writer holding every key leaves no unit to
any frame, so no frame can hold a stale record.

Two facts make the hazard-pointer proof go through:

* `two_owners`: key `(N, 0)` is never lent (no event `N`), so two holders
  of it can't coexist. An address has one owner, whatever generation.
* `conserve`: if every event keeps the number of units of a key (what it
  consumes = what it produces), that number over any closed cut equals
  the initial one. A collector uses it to show that the units in its hand
  are every unit there is.
-/
import Storage.Value

namespace Storage.Lend
open Charter Classical

/-! ### Units -/

inductive U where
  | none
  | one (v : Option Nat)
  | bot
  deriving DecidableEq

namespace U

def join : U → U → U
  | none, x => x
  | x, none => x
  | _, _ => bot

@[simp] theorem none_join (x : U) : join none x = x := by cases x <;> rfl
@[simp] theorem join_none (x : U) : join x none = x := by cases x <;> rfl
@[simp] theorem one_join_one (a b : Option Nat) : join (one a) (one b) = bot := rfl
@[simp] theorem one_join_bot (a : Option Nat) : join (one a) bot = bot := rfl

theorem comm' (a b : U) : join a b = join b a := by cases a <;> cases b <;> rfl
theorem assoc' (a b c : U) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- How many units a slot holds (`bot` = two or more). -/
def cnt : U → Nat
  | none => 0
  | one _ => 1
  | bot => 2

theorem cnt_join {a b : U} (h : join a b ≠ bot) : cnt (join a b) = cnt a + cnt b := by
  cases a <;> cases b <;> simp_all [join, cnt]

end U

/-! ### Pools and Stakes -/

/-- A pool: one slot per key `(w, r)`. -/
abbrev Pool := Nat → Nat → U

/-- A valid pool: no key twice, and every unit records the same value. -/
def PoolOk (p : Pool) : Prop :=
  (∀ w r, p w r ≠ U.bot) ∧
  ∀ w r w' r' v v', p w r = U.one v → p w' r' = U.one v' → v = v'

/-- A Stake: a pool for every address. -/
abbrev St := Nat → Pool

def sjoin (x y : St) : St := fun a w r => U.join (x a w r) (y a w r)

theorem join_one_of {u u' : U} {v : Option Nat} (hu : u = U.one v) (h : U.join u u' ≠ U.bot) :
    U.join u u' = U.one v := by
  subst hu; cases u' <;> simp_all [U.join]

instance : Charter St where
  join := sjoin
  valid x := ∀ a, PoolOk (x a)
  empty := fun _ _ _ => U.none
  comm x y := funext fun a => funext fun w => funext fun r => U.comm' _ _
  assoc x y z := funext fun a => funext fun w => funext fun r => U.assoc' _ _ _
  unit x := funext fun a => funext fun w => funext fun r => U.join_none _
  valid_part x y h a := by
    refine ⟨fun w r hb => (h a).1 w r (by
        show U.join (x a w r) (y a w r) = U.bot; rw [hb]
        cases y a w r <;> rfl), ?_⟩
    intro w r w' r' v v' h1 h2
    exact (h a).2 w r w' r' v v' (join_one_of h1 ((h a).1 w r)) (join_one_of h2 ((h a).1 w' r'))
  valid_empty a := ⟨fun _ _ h => U.noConfusion h, fun _ _ _ _ _ _ h => U.noConfusion h⟩

@[simp] theorem join_apply (x y : St) (a w r : Nat) :
    (Charter.join x y) a w r = U.join (x a w r) (y a w r) := rfl
@[simp] theorem empty_apply (a w r : Nat) : (Charter.empty : St) a w r = U.none := rfl

theorem valid_slot {x : St} (h : Charter.valid x) (a w r : Nat) : x a w r ≠ U.bot := (h a).1 w r

theorem valid_agree {x : St} (h : Charter.valid x) {a w r w' r' : Nat} {v v' : Option Nat}
    (h1 : x a w r = U.one v) (h2 : x a w' r' = U.one v') : v = v' := (h a).2 w r w' r' v v' h1 h2

/-- In a valid join, a unit of one part is a unit of the whole. -/
theorem join_one_left {x y : St} (h : Charter.valid (Charter.join x y)) {a w r : Nat} {v : Option Nat}
    (hx : x a w r = U.one v) : (Charter.join x y) a w r = U.one v :=
  join_one_of hx (valid_slot h a w r)

theorem join_one_right {x y : St} (h : Charter.valid (Charter.join x y)) {a w r : Nat} {v : Option Nat}
    (hy : y a w r = U.one v) : (Charter.join x y) a w r = U.one v := by
  rw [Charter.comm] at h ⊢; exact join_one_left h hy

/-- Two parts of a valid join never hold the same key. -/
theorem disjoint {x y : St} (h : Charter.valid (Charter.join x y)) {a w r : Nat}
    (hx : x a w r ≠ U.none) (hy : y a w r ≠ U.none) : False := by
  have := valid_slot h a w r
  simp only [join_apply] at this
  cases h1 : x a w r <;> cases h2 : y a w r <;> simp_all [U.join]

/-- Key `(N, 0)` is never lent: two holders of it can't coexist. -/
theorem two_owners {x y : St} (h : Charter.valid (Charter.join x y)) {a N : Nat}
    (hx : x a N 0 ≠ U.none) (hy : y a N 0 ≠ U.none) : False := disjoint h hx hy

/-! ### Restriction: splitting a Stake by a set of slots -/

noncomputable def restrict (x : St) (S : Nat → Nat → Nat → Prop) : St :=
  fun a w r => if S a w r then x a w r else U.none

@[simp] theorem restrict_apply (x : St) (S : Nat → Nat → Nat → Prop) (a w r : Nat) :
    restrict x S a w r = if S a w r then x a w r else U.none := rfl

theorem restrict_split (x : St) (S : Nat → Nat → Nat → Prop) :
    Charter.join (restrict x S) (restrict x (fun a w r => ¬ S a w r)) = x := by
  funext a w r
  show U.join _ _ = _
  simp only [restrict]
  by_cases h : S a w r <;> simp [h]

/-- A plain write: every unit of address `a` now records `v`. -/
noncomputable def setval (x : St) (a : Nat) (v : Option Nat) : St :=
  fun b w r => if b = a then (match x b w r with | U.one _ => U.one v | u => u) else x b w r

/-- `x` holds every key of `a`. -/
def Whole (x : St) (a : Nat) : Prop := ∀ w r, x a w r ≠ U.none

/-- A holder of every key of `a` excludes any other holder of a key of `a`. -/
theorem whole_excl {x y : St} (h : Charter.valid (Charter.join x y)) {a : Nat} (hx : Whole x a)
    {w r : Nat} (hy : y a w r ≠ U.none) : False := disjoint h (hx w r) hy

/-- Writing a node held whole is frame-preserving. -/
theorem setval_valid {x f : St} {a : Nat} (hw : Whole x a) (v : Option Nat)
    (h : Charter.valid (Charter.join x f)) : Charter.valid (Charter.join (setval x a v) f) := by
  have fa : ∀ w r, f a w r = U.none := fun w r =>
    Classical.byContradiction fun hne => whole_excl h hw hne
  have hx : ∀ w r, ∃ u, x a w r = U.one u := fun w r => by
    have h1 := hw w r; have h2 := valid_slot h a w r
    simp only [join_apply, fa, U.join_none] at h2
    cases hxx : x a w r with
    | none => exact absurd hxx h1
    | one u => exact ⟨u, rfl⟩
    | bot => exact absurd hxx h2
  intro b
  by_cases hb : b = a
  · subst hb
    refine ⟨fun w r => ?_, fun w r w' r' u u' h1 h2 => ?_⟩
    · obtain ⟨u, hu⟩ := hx w r
      simp [setval, hu, fa]
    · obtain ⟨u1, hu1⟩ := hx w r
      obtain ⟨u2, hu2⟩ := hx w' r'
      simp only [join_apply, setval, ite_true, hu1, hu2, fa, U.join_none] at h1 h2
      cases h1; cases h2; rfl
  · have e : ∀ w r, (Charter.join (setval x a v) f) b w r = (Charter.join x f) b w r := by
      intro w r; simp [setval, hb]
    refine ⟨fun w r => by rw [e]; exact valid_slot h b w r, fun w r w' r' u u' h1 h2 => ?_⟩
    rw [e] at h1 h2
    exact valid_agree h h1 h2

/-! ### Records -/

/-- The value a pool records, if any unit records one. -/
noncomputable def recv (p : Pool) : Option Nat :=
  if h : ∃ v w r, p w r = U.one (some v) then some h.choose else none

theorem recv_of {p : Pool} (hp : PoolOk p) {w r v : Nat} (h : p w r = U.one (some v)) :
    recv p = some v := by
  have ex : ∃ v w r, p w r = U.one (some v) := ⟨v, w, r, h⟩
  simp only [recv, ex, dite_true]
  obtain ⟨w', r', h'⟩ := ex.choose_spec
  have := hp.2 _ _ _ _ _ _ h' h
  cases this; rfl

theorem recv_some {p : Pool} {v : Nat} (h : recv p = some v) : ∃ w r, p w r = U.one (some v) := by
  unfold recv at h
  split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h

/-- What a Stake records about cell `(b, off)`: node `b`'s `next`. -/
noncomputable def rec (x : St) (k : Nat × Nat) : Option Nat :=
  if k.2 = 0 then recv (x k.1) else none

theorem rec_agree (x y : St) (k : Nat × Nat) (u : Nat) (h : Charter.valid (Charter.join x y))
    (hx : rec x k = some u) : rec (Charter.join x y) k = some u := by
  unfold rec at hx ⊢
  split at hx
  · rename_i h0
    simp only [h0, ite_true]
    obtain ⟨w, r, hw⟩ := recv_some hx
    exact recv_of (h k.1) (join_one_left h hw)
  · cases hx

/-! ### Conservation of a count over closed cuts -/

section Conserve
open Graph
variable {R : Type} [Charter R] {X : Exec} {Φ : Flow R} (hX : X.ok) (hΦ : Φ.wf X)
include hX hΦ

/-- If a count adds up over valid joins, and every event of a cut keeps it
    (what it consumes counts the same as what it produces), then over the
    cut it equals the initial count. -/
theorem conserve (κ : R → Nat) (hj : ∀ a b, valid (join a b) → κ (join a b) = κ a + κ b) :
    ∀ n c, csize X c = n → Closed X c → (∀ e, inCut X c e → Φ.exchAt X e) →
      (∀ e, inCut X c e → valid (Flow.inS X Φ e) → κ (Flow.inS X Φ e) = κ (Flow.outS Φ e)) →
      κ (total X Φ c) = κ (big (List.range X.nt) Φ.init) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn hc hex hev
  by_cases hz : n = 0
  · subst hz; rw [total_empty hX hΦ c hc hn]
  · obtain ⟨e, c', G, eIn, inC', hc', hlt, _, h', h⟩ := cut_step hX hΦ c hc (by omega)
    have sub : ∀ x, inCut X c' x → inCut X c x := fun x hx => ((inC' x).mp hx).1
    have IH := ih _ (by omega) c' rfl hc' (fun x hx => hex x (sub x hx))
      (fun x hx => hev x (sub x hx))
    have V' := cut_valid hX hΦ _ c' rfl hc' (fun x hx => hex x (sub x hx))
    have V := cut_valid hX hΦ _ c rfl hc hex
    rw [h'] at V' IH; rw [h] at V ⊢
    rw [hj _ _ V'] at IH; rw [hj _ _ V]
    have vin : valid (Flow.inS X Φ e) := valid_part _ _ V'
    have := hev e eIn vin
    unfold Flow.inS at this; unfold Flow.outS at this
    rw [← this]; exact IH

end Conserve

end Storage.Lend

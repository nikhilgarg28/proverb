/-
A Treiber stack, checked against EVERY execution graph.

Any number of threads each run any sequence of pushes and pops (a script
fixed in advance). A push takes a fresh node, acquire-loads the head `h`,
writes `node.next := h` with a plain store, and CASes the head from `h` to
the node (release); on failure it starts over, so `next` may be rewritten
many times before the node is published. A pop acquire-loads the head `h`,
reads `h.next` with a PLAIN load, and CASes the head from `h` to the value
it read (release). Nodes are never reclaimed (no hazard pointers, no
epochs), so a popped node stays readable forever and there is no ABA.

The pop's proof uses the value its plain read returns: the CAS must
publish a head whose closure is frozen, which holds only because the read
returns the `next` recorded in the frozen node. That is `Prog.vread`,
justified for every execution by `vread_ok` (Value.lean): race freedom for
what came before, coherence, and no load buffering.

Stakes: per node, its `next` field is nothing, exclusive (with the value
it holds once written), or frozen at a value (read-only, duplicable). A
message for head value `h ≠ 0` carries a frozen set closed under `next`
that contains `h`.
-/
import Storage.Protocol

namespace Storage.Graph
open Charter

/-- One node's `next` field. -/
inductive TN where
  | none
  | own (r : Option Nat)
  | frozen (n : Nat)
  | bot
  deriving DecidableEq

namespace TN

def join : TN → TN → TN
  | none, x => x
  | own r, none => own r
  | frozen a, none => frozen a
  | frozen a, frozen b => if a = b then frozen a else bot
  | _, _ => bot

@[simp] theorem join_none (x : TN) : join x none = x := by cases x <;> rfl
@[simp] theorem none_join (x : TN) : join none x = x := rfl
@[simp] theorem bot_join (x : TN) : join bot x = bot := by cases x <;> rfl
@[simp] theorem join_bot (x : TN) : join x bot = bot := by cases x <;> rfl
@[simp] theorem own_join_own (r s : Option Nat) : join (own r) (own s) = bot := rfl
@[simp] theorem own_join_frozen (r : Option Nat) (n : Nat) : join (own r) (frozen n) = bot := rfl
@[simp] theorem frozen_join_own (r : Option Nat) (n : Nat) : join (frozen n) (own r) = bot := rfl
@[simp] theorem frozen_join_frozen (a b : Nat) :
    join (frozen a) (frozen b) = if a = b then frozen a else bot := rfl

theorem comm' (a b : TN) : join a b = join b a := by
  cases a <;> cases b <;> simp
  rename_i a b
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem assoc' (a b c : TN) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp
  all_goals (repeat' split) <;> simp_all

instance : Charter TN where
  join := join
  valid x := x ≠ bot
  empty := none
  comm := comm'
  assoc := assoc'
  unit a := join_none a
  valid_part a b h := by intro ha; subst ha; exact h (bot_join b)
  valid_empty := by simp

/-- What survives being copied. -/
def pers : TN → TN
  | own _ => none
  | x => x

theorem pers_idem (a : TN) : Charter.join (pers a) (pers a) = pers a := by
  cases a <;> simp [pers, Charter.join]

theorem pers_core (a : TN) : Charter.join (pers a) a = a := by
  cases a <;> simp [pers, Charter.join]

@[simp] theorem join_pers (a : TN) : join a (pers a) = a := by cases a <;> simp [pers]

/-- The value a node's Stake records for its `next` field. -/
def recN : TN → Option Nat
  | own (some u) => some u
  | frozen n => some n
  | _ => Option.none

theorem recN_agree (a b : TN) (h : join a b ≠ bot) (u : Nat) (hr : recN a = some u) :
    recN (join a b) = some u := by
  cases a <;> cases b <;> simp_all [recN]

end TN

abbrev TMem := Nat → TN

@[simp] theorem tj (a b : TN) : Charter.join a b = TN.join a b := rfl
@[simp] theorem tm_join (x y : TMem) (k : Nat) : (Charter.join x y) k = TN.join (x k) (y k) := rfl
@[simp] theorem tm_empty (k : Nat) : (empty : TMem) k = TN.none := rfl
theorem tm_valid (x : TMem) : Charter.valid x ↔ ∀ k, x k ≠ TN.bot := Iff.rfl
@[simp] theorem tn_valid (a : TN) : Charter.valid a ↔ a ≠ TN.bot := Iff.rfl

/-- What a holding records about a cell: node `b`'s `next` is cell `(b, 0)`. -/
def tRec (x : TMem) : Nat × Nat → Option Nat
  | (b, 0) => TN.recN (x b)
  | _ => none

theorem tRec_agree (x y : TMem) (k : Nat × Nat) (u : Nat) (hv : valid (join x y))
    (h : tRec x k = some u) : tRec (join x y) k = some u := by
  obtain ⟨b, o⟩ := k
  cases o with
  | zero => exact TN.recN_agree _ _ (hv b) u h
  | succ o => simp [tRec] at h

/-- Block 0 is the head (atomic, one range). Block `k ≥ 1` is node `k`'s
    `next` (plain, one range): writing needs it exclusive; reading needs it
    exclusive or frozen. -/
def tPerm : Perm TMem where
  perm x a := (a.blk = 0 → a.atomic = true ∧ a.off = 0 ∧ a.size = 1) ∧
    (a.blk ≠ 0 → a.atomic = false ∧ a.off = 0 ∧ a.size = 1 ∧
      (a.write = true → ∃ r, x a.blk = .own r) ∧
      ((∃ r, x a.blk = .own r) ∨ ∃ n, x a.blk = .frozen n))
  separate x y a b v pa pb := by
    rintro ⟨⟨hblk, _⟩, hw, hnot⟩
    by_cases h0 : a.blk = 0
    · obtain ⟨aa, ao, as⟩ := pa.1 h0
      obtain ⟨ba, bo, bs⟩ := pb.1 (hblk ▸ h0)
      exact hnot ⟨aa, ba, hblk, ao.trans bo.symm, as.trans bs.symm⟩
    · obtain ⟨_, _, _, aw, ar⟩ := pa.2 h0
      obtain ⟨_, _, _, bw, br⟩ := pb.2 (hblk ▸ h0)
      have vk : TN.join (x a.blk) (y a.blk) ≠ TN.bot := v a.blk
      rw [← hblk] at bw br
      rcases hw with w | w
      · obtain ⟨r, hr⟩ := aw w
        rw [hr] at vk
        rcases br with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs] at vk <;> exact vk rfl
      · obtain ⟨r, hr⟩ := bw w
        rw [hr] at vk
        rcases ar with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs] at vk <;> simp at vk

/-! ### The program -/

/-- Control states. `t` thread, `i` operation index, `m` nodes pushed so far. -/
inductive TS where
  | init
  | push0 (t i m : Nat)
  | push1 (t i m h : Nat)
  | push2 (t i m h : Nat)
  | pop0 (t i m : Nat)
  | pop1 (t i m h : Nat)
  | pop2 (t i m h n : Nat)

section Prog
variable (T : Nat) (script : Nat → Nat → Bool)

/-- Thread `t`'s `m`-th fresh node (threads `t < T` push). -/
def node (t m : Nat) : Nat := t + 1 + T * m

/-- Start operation `i`: a push if the script says so (pushing threads only). -/
def begin (t i m : Nat) : TS :=
  if script t i && decide (t < T) then .push0 t i m else .pop0 t i m

def loadHead : Op := ⟨some ⟨0, 0, 1, false, true⟩, 0, true, fun _ => false, fun _ => 0, false, true, false⟩
def storeHead0 : Op := ⟨some ⟨0, 0, 1, true, true⟩, 0, false, fun _ => true, fun _ => 0, false, false, true⟩
def casHead (h n : Nat) : Op :=
  ⟨some ⟨0, 0, 1, true, true⟩, 0, true, fun v => v == h, fun _ => n, true, false, true⟩
def writeNext (k : Nat) : Op := ⟨some ⟨k, 0, 1, true, false⟩, 0, false, fun _ => false, fun _ => 0, false, false, false⟩
def readNext (k : Nat) : Op := ⟨some ⟨k, 0, 1, false, false⟩, 0, false, fun _ => false, fun _ => 0, false, false, false⟩

def tOp : TS → Op
  | .init => storeHead0
  | .push0 .. => loadHead
  | .push1 t _ m _ => writeNext (node T t m)
  | .push2 t _ m h => casHead h (node T t m)
  | .pop0 .. => loadHead
  | .pop1 _ _ _ h => readNext h
  | .pop2 _ _ _ h n => casHead h n

/-- Thread `t` starts owning its nodes. -/
def ownT (t k : Nat) : TN := if t < T ∧ 1 ≤ k ∧ (k - 1) % T = t then .own Option.none else .none

def tSetAt (x : TMem) (j : Nat) (s : TN) : TMem := fun k => if k = j then s else x k

def treiber : Prog TS TMem where
  start t := (if t = 0 then .init else begin T script t 0 0, fun k => ownT T t k)
  op := tOp T
  next s v := match s with
    | .init => begin T script 0 0 0
    | .push0 t i m => .push1 t i m v
    | .push1 t i m h => .push2 t i m h
    | .push2 t i m h => if v = h then begin T script t (i + 1) (m + 1) else .push0 t i m
    | .pop0 t i m => if v = 0 then begin T script t (i + 1) m else .pop1 t i m v
    | .pop1 t i m h => .pop2 t i m h v
    | .pop2 t i m h _ => if v = h then begin T script t (i + 1) m else .pop0 t i m
  withdraws _ _ := false
  copies s v := match s with
    | .push0 .. => v != 0
    | .pop0 .. => v != 0
    | _ => false
  pers x k := TN.pers (x k)
  post s v x i := match s with
    | .push0 .. => join x i
    | .pop0 .. => join x i
    | .push1 t _ m h => tSetAt x (node T t m) (.own (some h))
    | .push2 t _ m h => if v = h then tSetAt x (node T t m) .none else x
    | _ => x
  dep s v x _ := match s with
    | .push2 t _ m h => if v = h then fun k => if k = node T t m then .frozen h else TN.pers (x k)
        else empty
    | .pop2 _ _ _ h _ => if v = h then fun k => TN.pers (x k) else empty
    | _ => empty
  pw s := match s with
    | .push1 _ _ _ h => h
    | _ => 0
  record := tRec

/-- A frozen set closed under `next`. -/
def closed (x : TMem) : Prop := ∀ k j, x k = .frozen j → j = 0 ∨ ∃ r, x j = .frozen r

/-- What every thread holds: nothing at the head; exactly its unpushed
    nodes exclusive; a closed frozen set. -/
structure Good (t m : Nat) (x : TMem) : Prop where
  head : x 0 = .none
  own : ∀ k, (∃ r, x k = .own r) ↔ (t < T ∧ ∃ m', m ≤ m' ∧ k = node T t m')
  nbot : ∀ k, x k ≠ .bot
  closed : closed x

def tInv : TS → TMem → Prop
  | .init, x => Good T 0 0 x
  | .push0 t _ m, x => Good T t m x ∧ t < T
  | .push1 t _ m h, x => Good T t m x ∧ t < T ∧ (h = 0 ∨ ∃ r, x h = .frozen r)
  | .push2 t _ m h, x => Good T t m x ∧ t < T ∧ (h = 0 ∨ ∃ r, x h = .frozen r) ∧
      x (node T t m) = .own (some h)
  | .pop0 t _ m, x => Good T t m x
  | .pop1 t _ m h, x => Good T t m x ∧ h ≠ 0 ∧ ∃ r, x h = .frozen r
  | .pop2 t _ m h n, x => Good T t m x ∧ h ≠ 0 ∧ x h = .frozen n

/-- A head value `v ≠ 0` comes with a closed frozen set containing `v`. -/
def tMsg (_loc v : Nat) (d : TMem) : Prop :=
  v = 0 ∨ (d 0 = .none ∧ (∀ k, d k = .none ∨ ∃ r, d k = .frozen r) ∧ (∃ r, d v = .frozen r) ∧ closed d)

end Prog

/-! ### Facts about holdings -/

section Facts
variable {T : Nat}

theorem node_pos (t m : Nat) : node T t m ≠ 0 := by simp [node]

theorem node_inj {t m m' : Nat} (hT : t < T) (h : node T t m = node T t m') : m = m' := by
  simp only [node] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)

theorem join_frozen_iff {a b : TN} (hv : TN.join a b ≠ .bot) (hb : b = .none ∨ ∃ r, b = .frozen r)
    (j : Nat) : TN.join a b = .frozen j ↔ (a = .frozen j ∨ b = .frozen j) := by
  rcases hb with rfl | ⟨r, rfl⟩
  · simp
  · cases a <;> simp_all

theorem join_own_iff {a b : TN} (hv : TN.join a b ≠ .bot) (hb : b = .none ∨ ∃ r, b = .frozen r) :
    (∃ r, TN.join a b = .own r) ↔ (∃ r, a = .own r) := by
  rcases hb with rfl | ⟨r, rfl⟩
  · simp
  · cases a <;> simp_all

/-- No frozen node points to an exclusive one. -/
theorem no_frozen_to_own {t m : Nat} {x : TMem} (g : Good T t m x) {n : Nat} {r : Option Nat}
    (ho : x n = .own r) (k : Nat) : x k ≠ .frozen n := by
  intro hk
  rcases g.closed k n hk with h | ⟨_, h⟩
  · subst h; rw [g.head] at ho; cases ho
  · rw [ho] at h; cases h

theorem own_node {t m : Nat} {x : TMem} (g : Good T t m x) (hT : t < T) :
    ∃ r, x (node T t m) = .own r := (g.own _).mpr ⟨hT, m, Nat.le_refl _, rfl⟩

/-- Joining a closed frozen set keeps a holding good. -/
theorem good_join {t m : Nat} {x d : TMem} (g : Good T t m x)
    (hd : ∀ k, d k = .none ∨ ∃ r, d k = .frozen r) (hd0 : d 0 = .none) (hdc : closed d)
    (hv : valid (join x d)) : Good T t m (join x d) := by
  have hvk : ∀ k, TN.join (x k) (d k) ≠ .bot := hv
  refine ⟨?_, fun k => ?_, hv, fun k j hk => ?_⟩
  · simp [g.head, hd0]
  · simp only [tm_join]; rw [join_own_iff (hvk k) (hd k)]; exact g.own k
  · simp only [tm_join] at hk ⊢
    have back : ∀ j r, (x j = .frozen r ∨ d j = .frozen r) → ∃ r, TN.join (x j) (d j) = .frozen r :=
      fun j r h => ⟨r, (join_frozen_iff (hvk j) (hd j) r).mpr h⟩
    rcases (join_frozen_iff (hvk k) (hd k) j).mp hk with h | h
    · rcases g.closed k j h with h0 | ⟨r, hr⟩
      · exact Or.inl h0
      · exact Or.inr (back j r (Or.inl hr))
    · rcases hdc k j h with h0 | ⟨r, hr⟩
      · exact Or.inl h0
      · exact Or.inr (back j r (Or.inr hr))

theorem pers_shape {d : TMem} (hd : ∀ k, d k = .none ∨ ∃ r, d k = .frozen r) :
    (fun k => TN.pers (d k)) = d := by
  funext k; rcases hd k with h | ⟨r, h⟩ <;> rw [h] <;> rfl

theorem good_set {t m h : Nat} {x : TMem} (g : Good T t m x) (hT : t < T) :
    Good T t m (tSetAt x (node T t m) (.own (some h))) := by
  obtain ⟨r0, hr0⟩ := own_node g hT
  refine ⟨?_, fun k => ?_, fun k => ?_, fun k j hk => ?_⟩
  · simp [tSetAt, Ne.symm (node_pos (T := T) t m), g.head]
  · by_cases hk : k = node T t m
    · simp only [tSetAt, hk, ite_true]
      exact ⟨fun _ => ⟨hT, m, Nat.le_refl _, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    · simp only [tSetAt, hk, ite_false]; exact g.own k
  · simp only [tSetAt]; split
    · simp
    · exact g.nbot k
  · simp only [tSetAt] at hk ⊢
    by_cases hkn : k = node T t m
    · simp [hkn] at hk
    · simp only [hkn, ite_false] at hk
      have hjn : j ≠ node T t m := fun e => no_frozen_to_own g hr0 k (e ▸ hk)
      simp only [hjn, ite_false]
      exact g.closed k j hk

theorem good_push {t m : Nat} {x : TMem} (g : Good T t m x) (hT : t < T) :
    Good T t (m + 1) (tSetAt x (node T t m) .none) := by
  obtain ⟨r0, hr0⟩ := own_node g hT
  refine ⟨?_, fun k => ?_, fun k => ?_, fun k j hk => ?_⟩
  · simp [tSetAt, Ne.symm (node_pos (T := T) t m), g.head]
  · by_cases hk : k = node T t m
    · simp only [tSetAt, hk, ite_true]
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, m', hm', he⟩
        have := node_inj hT he; omega
    · simp only [tSetAt, hk, ite_false]
      rw [g.own k]
      constructor
      · rintro ⟨hT, m', hm', he⟩
        refine ⟨hT, m', ?_, he⟩
        by_cases e : m' = m
        · subst e; exact absurd he hk
        · omega
      · rintro ⟨hT, m', hm', he⟩; exact ⟨hT, m', by omega, he⟩
  · simp only [tSetAt]; split
    · simp
    · exact g.nbot k
  · simp only [tSetAt] at hk ⊢
    by_cases hkn : k = node T t m
    · simp [hkn] at hk
    · simp only [hkn, ite_false] at hk
      have hjn : j ≠ node T t m := fun e => no_frozen_to_own g hr0 k (e ▸ hk)
      simp only [hjn, ite_false]
      exact g.closed k j hk

/-- A frozen node is not this thread's unpushed node. -/
theorem frozen_ne_node {t m : Nat} {x : TMem} (g : Good T t m x) (hT : t < T) {h r : Nat}
    (hf : x h = .frozen r) : h ≠ node T t m := by
  intro e; obtain ⟨r0, hr0⟩ := own_node g hT; rw [← e, hf] at hr0; cases hr0

theorem good_ownT (t : Nat) : Good T t 0 (fun k => ownT T t k) := by
  refine ⟨by simp [ownT], fun k => ?_, fun k => ?_, fun k j hk => ?_⟩
  · simp only [ownT]
    constructor
    · rintro ⟨r, hr⟩
      split at hr
      · rename_i h
        obtain ⟨hT, hk, hm⟩ := h
        refine ⟨hT, (k - 1) / T, Nat.zero_le _, ?_⟩
        have := Nat.div_add_mod (k - 1) T
        simp only [node]; omega
      · cases hr
    · rintro ⟨hT, m', _, rfl⟩
      have hm : (node T t m' - 1) % T = t := by
        have : node T t m' - 1 = t + T * m' := by simp only [node]; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hT]
      exact ⟨Option.none, if_pos ⟨hT, by simp only [node]; omega, hm⟩⟩
  · simp only [ownT]; split <;> simp
  · simp only [ownT] at hk; split at hk <;> cases hk

/-- What the empty frozen set and a published node give a message. -/
theorem msg_pers {x : TMem} {t m : Nat} (g : Good T t m x) :
    (∀ k, TN.pers (x k) = .none ∨ ∃ r, TN.pers (x k) = .frozen r) ∧ TN.pers (x 0) = .none ∧
    closed (fun k => TN.pers (x k)) := by
  refine ⟨fun k => ?_, by rw [g.head]; rfl, fun k j hk => ?_⟩
  · have := g.nbot k
    cases h : x k <;> simp_all [TN.pers]
  · have hx : x k = .frozen j := by
      cases h : x k <;> simp_all [TN.pers]
    rcases g.closed k j hx with h0 | ⟨r, hr⟩
    · exact Or.inl h0
    · exact Or.inr ⟨r, by show TN.pers (x j) = _; rw [hr]; rfl⟩

end Facts

theorem big_apply {α K R : Type} [Charter R] (l : List α) (g : α → K → R) (k : K) :
    (big l g) k = big l (fun a => g a k) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [big_cons]; show Charter.join _ _ = _; rw [ih]

theorem inv_begin {T : Nat} (script : Nat → Nat → Bool) {t i m : Nat} {x : TMem} (g : Good T t m x) :
    tInv T (begin T script t i m) x := by
  simp only [begin]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨g, h.2⟩
  · exact g

/-! ### The proof obligations -/

theorem treiber_ok (T : Nat) (script : Nat → Nat → Bool) :
    (treiber T script).ok tPerm (tInv T) tMsg (treiber T script).vread where
  start t := by
    simp only [treiber]
    split
    · rename_i h; subst h; exact good_ownT 0
    · exact inv_begin script (good_ownT t)
  step s v x i hc hinv hvr hval hw hnw := by
    have hi : i = empty := hnw rfl
    subst hi
    cases s with
    | init =>
      have g : Good T 0 0 x := hinv
      dsimp only [treiber, tOp, storeHead0]
      exact ⟨inv_begin script g, fun f hf => hf, fun _ => Or.inl rfl⟩
    | push0 t i m =>
      have hv0 : v = 0 := by simpa [treiber] using hc
      subst hv0
      obtain ⟨g, hT⟩ := hinv
      dsimp only [treiber, tOp, loadHead, tInv]
      refine ⟨⟨by rw [Charter.unit]; exact g, hT, Or.inl rfl⟩, fun f hf => ?_, fun h => by cases h⟩
      simp only [Charter.unit] at hf ⊢; exact hf
    | push1 t i m h =>
      obtain ⟨g, hT, hh⟩ := hinv
      obtain ⟨r0, hr0⟩ := own_node g hT
      dsimp only [treiber, tOp, writeNext, tInv]
      refine ⟨⟨good_set g hT, hT, ?_, by simp [tSetAt]⟩, fun f hf k => ?_, fun h => by cases h⟩
      · rcases hh with h0 | ⟨r, hr⟩
        · exact Or.inl h0
        · exact Or.inr ⟨r, by simp [tSetAt, frozen_ne_node g hT hr, hr]⟩
      · have hk : TN.join (x k) (f k) ≠ .bot := by simpa using hf k
        show TN.join (TN.join (tSetAt x (node T t m) (.own (some h)) k) .none) (f k) ≠ .bot
        simp only [tSetAt, TN.join_none]
        split
        · rename_i e; subst e; rw [hr0] at hk
          cases hfk : f (node T t m) <;> simp_all
        · exact hk
    | push2 t i m h =>
      obtain ⟨g, hT, hh, hn⟩ := hinv
      by_cases hvh : v = h
      · subst hvh
        dsimp only [treiber, tOp, casHead]
        simp only [ite_true, beq_self_eq_true]
        refine ⟨inv_begin script (good_push g hT), fun f hf k => ?_, fun _ => ?_⟩
        · have hk : TN.join (x k) (f k) ≠ .bot := by simpa using hf k
          show TN.join (TN.join (tSetAt x (node T t m) .none k)
            (if k = node T t m then .frozen v else TN.pers (x k))) (f k) ≠ .bot
          simp only [tSetAt]
          split
          · rename_i e; subst e; rw [hn] at hk
            cases hfk : f (node T t m) <;> simp_all
          · simpa using hk
        · obtain ⟨ps, p0, pc⟩ := msg_pers g
          right
          refine ⟨?_, fun k => ?_, ⟨v, by simp⟩, fun k j hk => ?_⟩
          · show (if 0 = node T t m then _ else _) = _
            rw [if_neg (Ne.symm (node_pos t m))]; exact p0
          · show (if k = node T t m then _ else _) = _ ∨ ∃ r, (if k = node T t m then _ else _) = _
            split
            · exact Or.inr ⟨v, rfl⟩
            · exact ps k
          · change (if k = node T t m then TN.frozen v else TN.pers (x k)) = .frozen j at hk
            show j = 0 ∨ ∃ r, (if j = node T t m then TN.frozen v else TN.pers (x j)) = .frozen r
            split at hk
            · cases hk
              rcases hh with h0 | ⟨r, hr⟩
              · exact Or.inl h0
              · refine Or.inr ⟨r, ?_⟩
                rw [if_neg (frozen_ne_node g hT hr), hr]; rfl
            · rcases pc k j hk with h0 | ⟨r, hr⟩
              · exact Or.inl h0
              · refine Or.inr ⟨r, ?_⟩
                have hxj : x j = .frozen r := by
                  have hr' : TN.pers (x j) = .frozen r := hr
                  cases h' : x j <;> simp_all [TN.pers]
                rw [if_neg (frozen_ne_node g hT hxj)]; exact hr
      · dsimp only [treiber, tOp, casHead]
        simp only [hvh, ite_false]
        refine ⟨⟨g, hT⟩, fun f hf => hf, fun hw' => ?_⟩
        simp [hvh] at hw'
    | pop0 t i m =>
      have hv0 : v = 0 := by simpa [treiber] using hc
      subst hv0
      dsimp only [treiber, tOp, loadHead]
      simp only [ite_true]
      refine ⟨by rw [Charter.unit]; exact inv_begin script hinv, fun f hf => ?_, fun h => by cases h⟩
      simp only [Charter.unit] at hf ⊢; exact hf
    | pop1 t i m h =>
      obtain ⟨g, h0, r, hr⟩ := hinv
      have hvr' := hvr ⟨h, 0, 1, false, false⟩ rfl rfl rfl rfl r
        (by show tRec x (h, 0) = some r; simp [tRec, TN.recN, hr])
      subst hvr'
      dsimp only [treiber, tOp, readNext, tInv]
      exact ⟨⟨g, h0, hr⟩, fun f hf => hf, fun h => by cases h⟩
    | pop2 t i m h n =>
      obtain ⟨g, h0, hn⟩ := hinv
      by_cases hvh : v = h
      · subst hvh
        dsimp only [treiber, tOp, casHead]
        simp only [ite_true, beq_self_eq_true]
        refine ⟨inv_begin script g, fun f hf k => ?_, fun _ => ?_⟩
        · have hk : TN.join (x k) (f k) ≠ .bot := by simpa using hf k
          show TN.join (TN.join (x k) (TN.pers (x k))) (f k) ≠ .bot
          simpa using hk
        · obtain ⟨ps, p0, pc⟩ := msg_pers g
          rcases g.closed v n hn with hn0 | ⟨r, hr⟩
          · exact Or.inl hn0
          · exact Or.inr ⟨p0, ps, ⟨r, by show TN.pers (x n) = _; rw [hr]; rfl⟩, pc⟩
      · dsimp only [treiber, tOp, casHead]
        simp only [hvh, ite_false]
        refine ⟨g, fun f hf => hf, fun hw' => ?_⟩
        simp [hvh] at hw'
  copy_step s v x d hc hinv hvr hval hm := by
    cases s with
    | push0 t i m =>
      have hv : v ≠ 0 := by simpa [treiber] using hc
      rcases hm with h0 | ⟨d0, ds, ⟨r, hr⟩, dc⟩
      · exact absurd h0 hv
      have hp : (treiber T script).pers d = d := pers_shape ds
      rw [hp] at hval ⊢
      dsimp only [treiber, tOp, loadHead, tInv]
      refine ⟨?_, fun f hf => ?_, fun h => by cases h⟩
      · refine ⟨good_join hinv.1 ds d0 dc hval, hinv.2, Or.inr ⟨r, ?_⟩⟩
        show TN.join (x v) (d v) = _
        exact (join_frozen_iff (hval v) (ds v) r).mpr (Or.inr hr)
      · rw [Charter.unit]; exact hf
    | pop0 t i m =>
      have hv : v ≠ 0 := by simpa [treiber] using hc
      rcases hm with h0 | ⟨d0, ds, ⟨r, hr⟩, dc⟩
      · exact absurd h0 hv
      have hp : (treiber T script).pers d = d := pers_shape ds
      rw [hp] at hval ⊢
      dsimp only [treiber, tOp, loadHead]
      simp only [hv, ite_false]
      refine ⟨?_, fun f hf => ?_, fun h => by cases h⟩
      · refine ⟨good_join hinv ds d0 dc hval, hv, r, ?_⟩
        show TN.join (x v) (d v) = _
        exact (join_frozen_iff (hval v) (ds v) r).mpr (Or.inr hr)
      · rw [Charter.unit]; exact hf
    | _ => simp [treiber] at hc
  rec_step s v x i hc hinv hvr hval hw hnw := by
    have hi : i = empty := hnw rfl
    subst hi
    cases s with
    | init => exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2) rfl
    | push0 t i m =>
      have hv0 : v = 0 := by simpa [treiber] using hc
      subst hv0
      exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
        (by show join (join x empty) empty = join x empty; rw [Charter.unit])
    | pop0 t i m =>
      have hv0 : v = 0 := by simpa [treiber] using hc
      subst hv0
      exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
        (by show join (join x empty) empty = join x empty; rw [Charter.unit])
    | pop1 t i m h => exact Prog.recOK_same (fun a ha h1 _ => by cases ha; cases h1) rfl
    | push1 t i m h =>
      obtain ⟨g, hT, _⟩ := hinv
      obtain ⟨r0, hr0⟩ := own_node g hT
      refine ⟨fun a ha _ _ f u hv hr => ?_, fun k hk f u hv hr => ?_⟩
      · cases ha
        show u = h
        have hn := hv (node T t m)
        change TN.recN (TN.join (TN.join (tSetAt x (node T t m) (.own (some h)) (node T t m)) .none)
          (f (node T t m))) = some u at hr
        change TN.join (TN.join (tSetAt x (node T t m) (.own (some h)) (node T t m)) .none)
          (f (node T t m)) ≠ .bot at hn
        simp only [tSetAt, ite_true, TN.join_none] at hr hn
        cases hfk : f (node T t m) <;> simp_all [TN.recN]
      · obtain ⟨b, o⟩ := k
        cases o with
        | succ o => cases hr
        | zero =>
          have hb : b ≠ node T t m := fun e => hk ⟨_, rfl, rfl, rfl, by rw [e]; rfl⟩
          change TN.recN (TN.join (TN.join (tSetAt x (node T t m) (.own (some h)) b) .none) (f b)) = some u at hr
          show TN.recN (TN.join (TN.join (x b) .none) (f b)) = some u
          simpa [tSetAt, hb] using hr
    | push2 t i m h =>
      obtain ⟨g, hT, _, hn⟩ := hinv
      by_cases hvh : v = h
      · subst hvh
        refine ⟨fun a ha _ h2 => (by cases ha; cases h2), fun k _ f u hv hr => ?_⟩
        obtain ⟨b, o⟩ := k
        cases o with
        | succ o => cases hr
        | zero =>
          have hb := hv b
          dsimp only [treiber] at hr
          simp only [ite_true] at hr
          change TN.recN (TN.join (TN.join (tSetAt x (node T t m) .none b)
            (if b = node T t m then .frozen v else TN.pers (x b))) (f b)) = some u at hr
          change TN.join (TN.join (x b) .none) (f b) ≠ .bot at hb
          show TN.recN (TN.join (TN.join (x b) .none) (f b)) = some u
          by_cases e : b = node T t m
          · subst e
            simp only [tSetAt, ite_true, TN.join_none] at hr hb ⊢
            rw [hn] at hb ⊢
            cases hfk : f (node T t m) <;> simp_all [TN.recN]
          · simpa [tSetAt, e] using hr
      · exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
          (by show join (if v = h then _ else x) (if v = h then _ else empty) = join x empty
              simp only [hvh, ite_false])
    | pop2 t i m h n =>
      by_cases hvh : v = h
      · exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
          (by show join x (if v = h then (fun k => TN.pers (x k)) else empty) = join x empty
              simp only [hvh, ite_true]
              funext k; simp)
      · exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
          (by show join x (if v = h then (fun k => TN.pers (x k)) else empty) = join x empty
              simp only [hvh, ite_false])
  rec_copy s v x d hc hinv hvr hval hm := by
    cases s with
    | push0 t i m =>
      exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
        (by show join (join x _) empty = join x _; rw [Charter.unit])
    | pop0 t i m =>
      exact Prog.recOK_same (fun a ha _ h2 => by cases ha; cases h2)
        (by show join (join x _) empty = join x _; rw [Charter.unit])
    | _ => simp [treiber] at hc
  copy_op s v hc := by
    cases s <;> simp [treiber] at hc ⊢ <;> simp [tOp, loadHead]
  copy_rel s v hc s' v' hw hl hval := by
    cases s' <;> simp [treiber, tOp, storeHead0, casHead, loadHead, writeNext, readNext] at hw ⊢
  pers_idem a := funext fun k => TN.pers_idem (a k)
  pers_core a := funext fun k => TN.pers_core (a k)
  permits s x hinv a ha := by
    cases s with
    | push1 t i m h =>
      obtain ⟨g, hT, _⟩ := hinv
      simp [treiber, tOp, writeNext] at ha; subst ha
      obtain ⟨r0, hr0⟩ := own_node g hT
      exact ⟨fun h => absurd h (node_pos t m), fun _ => ⟨rfl, rfl, rfl, fun _ => ⟨r0, hr0⟩, Or.inl ⟨r0, hr0⟩⟩⟩
    | pop1 t i m h =>
      obtain ⟨_, h0, r, hr⟩ := hinv
      simp [treiber, tOp, readNext] at ha; subst ha
      exact ⟨fun h => absurd h h0, fun _ => ⟨rfl, rfl, rfl, fun h => (by cases h), Or.inr ⟨r, hr⟩⟩⟩
    | _ =>
      simp only [treiber, tOp, storeHead0, loadHead, casHead, Option.some.injEq] at ha
      subst ha
      exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  wd_op _ _ h := by simp [treiber] at h
  wd_rel _ _ h := by simp [treiber] at h


/-! ### Start, and the theorems -/

/-- At each node, the threads' starting holdings combine to nothing or to
    one thread's exclusive Stake. -/
theorem start_at (T : Nat) (script : Nat → Nat → Bool) (n k : Nat) :
    big (List.range n) (fun t => ((treiber T script).start t).2 k) = .none ∨
    big (List.range n) (fun t => ((treiber T script).start t).2 k) = .own Option.none := by
  let a := (k - 1) % T
  have hfun : (fun t => ((treiber T script).start t).2 k) =
      (fun t => if t = a then ownT T a k else empty) := by
    funext t
    show ownT T t k = _
    by_cases ht : t = a
    · subst ht; simp
    · simp only [ht, ite_false, ownT]
      rw [if_neg (fun h => ht h.2.2.symm)]; rfl
  rw [hfun]
  have hv : ownT T a k = .none ∨ ownT T a k = .own Option.none := by
    simp only [ownT]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  by_cases ha : a ∈ List.range n
  · rw [big_single _ a _ ha List.nodup_range]; exact hv
  · left
    rw [big_congr _ _ (fun _ => (empty : TN)) (fun t ht => by
      have : t ≠ a := fun e => ha (e ▸ ht)
      simp [this]), big_empty]; rfl

theorem treiber_init (T : Nat) (script : Nat → Nat → Bool) (n : Nat) :
    valid (big (List.range n) (fun t => ((treiber T script).start t).2)) := by
  intro k
  show big (List.range n) (fun t => ((treiber T script).start t).2) k ≠ .bot
  rw [big_apply]
  rcases start_at T script n k with h | h <;> rw [h] <;> simp

theorem treiber_init_rec (T : Nat) (script : Nat → Nat → Bool) (n : Nat) (k : Nat × Nat) :
    tRec (big (List.range n) (fun t => ((treiber T script).start t).2)) k = none := by
  obtain ⟨b, o⟩ := k
  cases o with
  | succ o => rfl
  | zero =>
    show TN.recN (big (List.range n) (fun t => ((treiber T script).start t).2) b) = none
    rw [big_apply]
    rcases start_at T script n b with h | h <;> rw [h] <;> rfl

theorem treiber_pos (T : Nat) (s : TS) (a : Access) (h : (tOp T s).acc = some a) : 0 < a.size := by
  cases s <;> simp [tOp, storeHead0, loadHead, casHead, writeNext, readNext] at h <;> subst h <;> exact Nat.one_pos

section
variable (T : Nat) (script : Nat → Nat → Bool) (X : Exec) (val src : Nat → Nat)
  (mo : Nat → Nat → Prop)
  (G : GraphOk (treiber T script) X val src mo) (PG : PlainGraph (treiber T script) X val src)
include G PG

theorem treiber_vread : ∀ e, e < X.N →
    (∀ x, x < X.N → X.rank x < X.rank e →
      (flow (treiber T script) X val src).good X tPerm (treiber T script).record
        (fun e => pwAt (treiber T script) X val e) x) →
    tInv T (ctl (treiber T script) X val (X.th e) (X.ix e)) (Flow.pre X (flow (treiber T script) X val src) e) →
    (treiber T script).vread (ctl (treiber T script) X val (X.th e) (X.ix e)) (val e)
      (Flow.pre X (flow (treiber T script) X val src) e) :=
  vread_ok G PG (treiber_pos T) tRec_agree (treiber_init_rec T script X.nt) (treiber_ok T script)
    (treiber_init T script X.nt)

/-- The Treiber stack is race-free in every execution graph. -/
theorem treiber_drf (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 :=
  protocol_drf G (treiber_ok T script) (treiber_vread T script X val src mo G PG)
    (treiber_init T script X.nt) e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc

/-- Every plain read of a node's `next` returns the value its Stake records:
    for a pop, the value frozen into the node when it was pushed. -/
theorem treiber_reads (e : Nat) (he : e < X.N) :
    (treiber T script).vread (ctl (treiber T script) X val (X.th e) (X.ix e)) (val e)
      (Flow.pre X (flow (treiber T script) X val src) e) :=
  (inv_all G (treiber_ok T script) (treiber_init T script X.nt)
    (treiber_vread T script X val src mo G PG) _ e rfl he).2.1

/-- Every write of the head publishes a closed frozen list: the head always
    points to a node whose whole `next` chain is published and read-only. -/
theorem treiber_head (e : Nat) (he : e < X.N)
    (hw : (opAt (treiber T script) X val e).writes (val e) = true) :
    tMsg (opAt (treiber T script) X val e).loc ((opAt (treiber T script) X val e).wval (val e))
      (st (treiber T script) X val src e).2 :=
  (inv_all G (treiber_ok T script) (treiber_init T script X.nt)
    (treiber_vread T script X val src mo G PG) _ e rfl he).2.2.1 hw

end

/-! ### The assumptions are satisfiable

Thread 0 initializes the head and pushes node 1 (load 0, write
`next := 0`, CAS 0 → 1). Thread 1 pops (acquire-load 1, plain-read node 1's
`next`, written by thread 0, CAS 1 → 0). -/

def tScript (t _ : Nat) : Bool := t == 0

def tX : Exec where
  nt := 2
  len t := if t = 0 then 4 else 3
  N := 7
  th e := if e < 4 then 0 else 1
  ix e := if e < 4 then e else e - 4
  id t j := if t = 0 then j else j + 4
  acc e := [some ⟨0, 0, 1, true, true⟩, some ⟨0, 0, 1, false, true⟩, some ⟨1, 0, 1, true, false⟩,
    some ⟨0, 0, 1, true, true⟩, some ⟨0, 0, 1, false, true⟩, some ⟨1, 0, 1, false, false⟩,
    some ⟨0, 0, 1, true, true⟩].getD e none
  sw e e' := (e = 0 ∧ e' = 1) ∨ (e = 3 ∧ e' = 4)
  rank e := e

def tVal (e : Nat) : Nat := [0, 0, 0, 0, 1, 0, 1].getD e 0
def tSrc (e : Nat) : Nat := [0, 0, 0, 0, 3, 2, 3].getD e 0
def tMo (a b : Nat) : Prop := (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 6) ∨ (a = 0 ∧ b = 6)

theorem seven {e : Nat} (h : e < 7) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by
  omega

theorem tX_ok : tX.ok where
  th_lt e h := by simp only [tX] at *; split <;> omega
  ix_lt e h := by simp only [tX] at *; by_cases h0 : e < 4 <;> simp [h0] <;> omega
  id_lt t j ht hj := by simp only [tX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [tX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  ix_id t j ht hj := by
    simp only [tX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  id_th e h := by simp only [tX] at *; by_cases h0 : e < 4 <;> simp [h0] <;> omega
  rank_po e e' h h' hp := by
    simp only [tX, Exec.po] at *
    by_cases h0 : e < 4 <;> by_cases h1 : e' < 4 <;> simp [h0, h1] at hp ⊢ <;> omega
  rank_sw e e' h := by simp only [tX] at *; omega

theorem tX_ctl {e : Nat} (he : e < 7) : ctl (treiber 1 tScript) tX tVal (tX.th e) (tX.ix e) =
    [TS.init, .push0 0 0 0, .push1 0 0 0 0, .push2 0 0 0 0, .pop0 1 0 0, .pop1 1 0 0 1,
      .pop2 1 0 0 1 0].getD e .init := by
  rcases seven he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tX_graph : GraphOk (treiber 1 tScript) tX tVal tSrc tMo where
  hX := tX_ok
  acc e he := by
    have he' : e < 7 := he
    simp only [opAt]; rw [tX_ctl he']
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  src_lt e he hr := by
    have he' : e < 7 := he
    show tSrc e < 7
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  src_w e he hr := by
    have he' : e < 7 := he
    simp only [opAt] at hr ⊢; rw [tX_ctl he'] at hr ⊢
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [treiber, tOp, storeHead0, loadHead, casHead, writeNext, readNext] at hr <;>
      (rw [tX_ctl (by decide)]; decide)
  sw e he hr ha hrel := by
    have he' : e < 7 := he
    simp only [opAt] at hr ha; rw [tX_ctl he'] at hr ha
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [treiber, tOp, storeHead0, loadHead, casHead, writeNext, readNext] at hr ha
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  mo_total e e' he he' m1 w1 m2 w2 _ ne := by
    have h1 : e < 7 := he
    have h2 : e' < 7 := he'
    simp only [opAt] at m1 m2 w1 w2; rw [tX_ctl h1] at m1 w1; rw [tX_ctl h2] at m2 w2
    rcases seven h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases seven h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [treiber, tOp, storeHead0, loadHead, casHead, writeNext, readNext, tVal] at m1 m2 w1 w2 ne <;>
      simp [tMo]
  atomic e he hr m w := by
    have he' : e < 7 := he
    simp only [opAt] at m w; rw [tX_ctl he'] at m w
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [treiber, tOp, storeHead0, loadHead, casHead, writeNext, readNext, tVal] at m w
    · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨w, h1, h2⟩; simp [tMo, tSrc] at h1 h2; omega
    · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨w, h1, h2⟩; simp [tMo, tSrc] at h1 h2; omega

theorem tX_plain : PlainGraph (treiber 1 tScript) tX tVal tSrc where
  plain_src e a he ha hw hpl hrd := by
    have he' : e < 7 := he
    rcases seven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [tX] at ha <;> subst ha <;> simp at hw hpl
    -- the only plain read: thread 1 reads node 1's `next`, written by thread 0
    refine ⟨by decide, ⟨⟨1, 0, 1, true, false⟩, rfl, rfl, rfl, rfl⟩, rfl, by decide, ?_⟩
    rintro w ⟨a, hwa, hw1, hp1, hc1⟩ ⟨h1, _⟩
    have hw7 : w < 7 := (hb_dom tX_ok h1).2
    have : w = 2 := by
      rcases seven hw7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [tX] at hwa <;> subst hwa <;> simp_all [cellOf]
    subst this
    exact hb_irrefl tX_ok _ h1

/-- So `treiber_drf`, `treiber_reads` and `treiber_head` apply to a real
    two-thread execution in which a pop reads another thread's plain write. -/
example : (∀ e1 e2, e1 < tX.N → e2 < tX.N → tX.th e1 ≠ tX.th e2 → ∀ a1 a2,
    tX.acc e1 = some a1 → tX.acc e2 = some a2 → conflict a1 a2 → tX.hb e1 e2 ∨ tX.hb e2 e1) :=
  fun e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc =>
    treiber_drf 1 tScript tX tVal tSrc tMo tX_graph tX_plain e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc

end Storage.Graph

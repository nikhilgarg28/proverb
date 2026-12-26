/-
Publication with persistent Stakes, checked against EVERY execution graph.

A writer publishes successive versions of a node: it writes node `j`,
then release-stores `j` into a shared pointer, which freezes the node.
Any number of readers acquire-load the pointer and read whichever node
they see, old or new. A reader that sees `j` copies the persistent part of
the message (node `j` frozen); many readers copy the same message, which a
once-only withdrawal could not express. A frozen node can be read by
anyone and written by no one, forever; nothing is reclaimed.

This is the pattern behind OnceCell / lazy initialization (one version),
RCU-style publication (many versions, readers may see stale ones), and
message passing through plain acquire loads. The node a reader touches
depends on the value its load returns, so the proof is about "which write
the read sees", handled by indexing the message invariant by that value.
-/
import Storage.Protocol

namespace Storage.Graph
open Charter

/-- One node's Stake: nothing, exclusive, frozen (read-only, duplicable). -/
inductive NS where
  | none | own | frozen | bot
  deriving DecidableEq

namespace NS

def join : NS → NS → NS
  | none, x => x
  | x, none => x
  | frozen, frozen => frozen
  | _, _ => bot

instance : Charter NS where
  join := join
  valid x := x ≠ bot
  empty := none
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b h := by cases a <;> cases b <;> simp_all [join]
  valid_empty := by simp

/-- The persistent part: what survives being copied. -/
def pers : NS → NS
  | own => none
  | x => x

theorem pers_idem (a : NS) : Charter.join (pers a) (pers a) = pers a := by cases a <;> rfl
theorem pers_core (a : NS) : Charter.join (pers a) a = a := by cases a <;> rfl

@[simp] theorem join_none (x : NS) : Charter.join x none = x := by cases x <;> rfl
@[simp] theorem none_join (x : NS) : Charter.join none x = x := rfl
@[simp] theorem valid_iff (x : NS) : Charter.valid x ↔ x ≠ bot := Iff.rfl

end NS

abbrev Mem := Nat → NS

/-- Block 0 is the pointer (atomic, one range). Block `k ≥ 1` is node `k`:
    writing needs it exclusive; reading needs it exclusive or frozen. -/
def pubPerm : Perm Mem where
  perm x a := (a.blk = 0 → a.atomic = true ∧ a.off = 0 ∧ a.size = 1) ∧
    (a.blk ≠ 0 → a.atomic = false ∧ (a.write = true → x a.blk = .own) ∧
      (x a.blk = .own ∨ x a.blk = .frozen))
  separate x y a b v pa pb := by
    rintro ⟨⟨hblk, _⟩, hw, hnot⟩
    by_cases h0 : a.blk = 0
    · obtain ⟨aa, ao, as⟩ := pa.1 h0
      obtain ⟨ba, bo, bs⟩ := pb.1 (hblk ▸ h0)
      exact hnot ⟨aa, ba, hblk, ao.trans bo.symm, as.trans bs.symm⟩
    · obtain ⟨_, aw, ar⟩ := pa.2 h0
      obtain ⟨_, bw, br⟩ := pb.2 (hblk ▸ h0)
      have vk : Charter.valid (Charter.join (x a.blk) (y a.blk)) := v a.blk
      rw [← hblk] at bw br
      rcases hw with w | w
      · rw [aw w] at vk; rcases br with h | h <;> rw [h] at vk <;> exact vk rfl
      · rw [bw w] at vk; rcases ar with h | h <;> rw [h] at vk <;> exact vk rfl

/-- States: `(0, j)` write node `j`; `(1, j)` release-store `j`;
    `(5, _)` the writer's initial store of 0; `(2, _)` a reader's acquire
    load; `(3, v)` a reader reading node `v`. -/
def pubOp : Nat × Nat → Op
  | (0, j) => ⟨some ⟨j, 0, 1, true, false⟩, 0, false, fun _ => false, fun _ => 0, false, false, false⟩
  | (1, j) => ⟨some ⟨0, 0, 1, true, true⟩, 0, false, fun _ => true, fun _ => j, false, false, true⟩
  | (5, _) => ⟨some ⟨0, 0, 1, true, true⟩, 0, false, fun _ => true, fun _ => 0, false, false, true⟩
  | (2, _) => ⟨some ⟨0, 0, 1, false, true⟩, 0, true, fun _ => false, fun _ => 0, false, true, false⟩
  | (3, v) => ⟨some ⟨v, 0, 1, false, false⟩, 0, false, fun _ => false, fun _ => 0, false, false, false⟩
  | _ => ⟨none, 0, false, fun _ => false, fun _ => 0, false, false, false⟩

/-- Freeze node `j` in a holding. -/
def setAt (x : Mem) (j : Nat) (s : NS) : Mem := fun k => if k = j then s else x k
def only (j : Nat) (s : NS) : Mem := fun k => if k = j then s else .none

def pubProg : Prog (Nat × Nat) Mem where
  start t := if t = 0 then ((5, 0), fun k => if k = 0 then .none else .own) else ((2, 0), fun _ => .none)
  op := pubOp
  next s v := match s with
    | (5, _) => (0, 1)
    | (0, j) => (1, j)
    | (1, j) => (0, j + 1)
    | (2, _) => if v = 0 then (2, 0) else (3, v)
    | (3, _) => (2, 0)
    | s => s
  withdraws _ _ := false
  copies s v := s.1 == 2 && v != 0
  pers x k := NS.pers (x k)
  post s _ x i := match s with
    | (1, j) => setAt x j .none
    | (2, _) => Charter.join x i
    | _ => x
  dep s _ x _ := match s with
    | (1, j) => only j .frozen
    | _ => fun _ => .none

/-- Writer: owns every node from `j` on. Reader: owns nothing, holds frozen
    nodes only; when about to read `v`, holds `v` frozen. -/
def pubInv : Nat × Nat → Mem → Prop
  | (5, _), x => ∀ k, 1 ≤ k → x k = .own
  | (0, j), x => 1 ≤ j ∧ ∀ k, j ≤ k → x k = .own
  | (1, j), x => 1 ≤ j ∧ ∀ k, j ≤ k → x k = .own
  | (2, _), x => ∀ k, x k = .none ∨ x k = .frozen
  | (3, v), x => (∀ k, x k = .none ∨ x k = .frozen) ∧ v ≠ 0 ∧ x v = .frozen
  | _, _ => True

/-- A store of `v ≠ 0` carries node `v` frozen. -/
def pubMsg (_loc v : Nat) (d : Mem) : Prop := v = 0 ∨ d = only v .frozen

@[simp] theorem fun_join (x y : Mem) (k : Nat) : (Charter.join x y) k = Charter.join (x k) (y k) := rfl
@[simp] theorem fun_empty (k : Nat) : (empty : Mem) k = NS.none := rfl
theorem fun_valid (x : Mem) : Charter.valid x ↔ ∀ k, Charter.valid (x k) := Iff.rfl

theorem pub_ok : pubProg.ok pubPerm pubInv pubMsg (fun _ _ _ => True) where
  start t := by
    simp only [pubProg]; split
    · intro k hk; simp; omega
    · intro k; simp
  step s v x i hc hinv _ _ hm he := by
    have i0 : i = empty := he rfl
    subst i0
    obtain ⟨a, j⟩ := s
    refine ⟨?_, ?_, ?_⟩
    · -- the invariant
      match a, hinv with
      | 5, hinv => simp only [pubProg]; exact ⟨Nat.le_refl _, fun k hk => hinv k (by omega)⟩
      | 0, hinv => exact hinv
      | 1, ⟨h1, hinv⟩ =>
        refine ⟨by omega, fun k hk => ?_⟩
        simp only [pubProg, setAt]; rw [if_neg (by omega)]; exact hinv k (by omega)
      | 2, hinv =>
        simp only [pubProg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, true_and,
          Bool.not_eq_true'] at hc
        have hv : v = 0 := by simpa using hc
        simp only [pubProg, hv, ite_true]
        intro k; rw [fun_join]; simpa using hinv k
      | 3, hinv => simp only [pubProg]; exact hinv.1
      | a + 6, _ => simp [pubProg, pubInv]
      | 4, _ => simp [pubProg, pubInv]
    · -- the exchange
      intro f hv k
      have hk := hv k
      simp only [fun_join] at hk ⊢
      match a with
      | 1 =>
        simp only [pubProg, setAt, only] at hk ⊢
        by_cases e : k = j
        · subst e; simp at hk ⊢
          have := hinv.2 k (Nat.le_refl _)
          rw [this] at hk
          cases hf : f k <;> simp_all [Charter.join, NS.join]
        · simp [e] at hk ⊢; exact hk
      | 2 => simp only [pubProg]; simpa using hk
      | 0 => simp only [pubProg]; simpa using hk
      | 3 => simp only [pubProg]; simpa using hk
      | 5 => simp only [pubProg]; simpa using hk
      | 4 => simp only [pubProg]; simpa using hk
      | a + 6 => simp only [pubProg]; simpa using hk
    · -- what a store deposits
      intro hw
      match a with
      | 1 => right; rfl
      | 5 => left; simp [pubProg, pubOp]
      | 0 => simp [pubProg, pubOp] at hw
      | 2 => simp [pubProg, pubOp] at hw
      | 3 => simp [pubProg, pubOp] at hw
      | 4 => simp [pubProg, pubOp] at hw
      | a + 6 => simp [pubProg, pubOp] at hw
  copy_step s v x d hc hinv _ _ hm := by
    obtain ⟨a, j⟩ := s
    simp only [pubProg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨rfl, hv⟩ := hc
    simp only [pubOp, pubMsg, hv, false_or] at hm
    refine ⟨?_, ?_, ?_⟩
    · simp only [pubProg, hv, ite_false, pubInv]
      refine ⟨fun k => ?_, hv, ?_⟩
      · rw [fun_join, hm]; simp only [only]
        rcases hinv k with h | h <;> rw [h] <;> split <;> simp [NS.pers, Charter.join, NS.join]
      · rw [fun_join, hm]; simp only [only, ite_true]
        rcases hinv v with h | h <;> rw [h] <;> rfl
    · intro f hv'
      show valid (join (join (join x (pubProg.pers d)) empty) f)
      rw [Charter.unit]; exact hv'
    · intro hw; simp [pubProg, pubOp] at hw
  rec_step _ _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  rec_copy _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  copy_op s v hc := by
    obtain ⟨a, j⟩ := s
    simp only [pubProg, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, _⟩ := hc
    simp [pubProg, pubOp]
  copy_rel s v hc s' v' hw hl hval := by
    obtain ⟨a, j⟩ := s
    simp only [pubProg, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨rfl, hv⟩ := hc
    obtain ⟨a', j'⟩ := s'
    simp only [pubProg] at hw hval ⊢
    match a' with
    | 1 => rfl
    | 5 => simp [pubOp] at hval; omega
    | 0 => simp [pubOp] at hw
    | 2 => simp [pubOp] at hw
    | 3 => simp [pubOp] at hw
    | 4 => simp [pubOp] at hw
    | a + 6 => simp [pubOp] at hw
  pers_idem a := funext fun k => NS.pers_idem (a k)
  pers_core a := funext fun k => NS.pers_core (a k)
  permits s x hinv acc ha := by
    obtain ⟨a, j⟩ := s
    match a, hinv with
    | 0, ⟨h1, hinv⟩ =>
      simp [pubProg, pubOp] at ha; subst ha
      refine ⟨fun h => absurd (show j = 0 from h) (by omega), fun _ => ⟨rfl, fun _ => hinv j (Nat.le_refl _), Or.inl (hinv j (Nat.le_refl _))⟩⟩
    | 1, _ => simp [pubProg, pubOp] at ha; subst ha; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    | 5, _ => simp [pubProg, pubOp] at ha; subst ha; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    | 2, _ => simp [pubProg, pubOp] at ha; subst ha; exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    | 3, ⟨_, hv, hf⟩ =>
      simp [pubProg, pubOp] at ha; subst ha
      exact ⟨fun h => absurd h hv, fun _ => ⟨rfl, fun h => by simp at h, Or.inr hf⟩⟩
    | 4, _ => simp [pubProg, pubOp] at ha
    | a + 6, _ => simp [pubProg, pubOp] at ha
  wd_op _ _ h := by simp [pubProg] at h
  wd_rel _ _ h := by simp [pubProg] at h

theorem pub_init (n : Nat) : valid (big (List.range n) (fun t => (pubProg.start t).2)) := by
  intro k
  have hk : ∀ l : List Nat, (big l (fun t => (pubProg.start t).2)) k =
      big l (fun t => (pubProg.start t).2 k) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [big_cons]; rw [fun_join, ih]
  rw [hk]
  have : (fun t => (pubProg.start t).2 k) =
      (fun t => if t = 0 then (if k = 0 then NS.none else NS.own) else (empty : NS)) := by
    funext t; simp only [pubProg]; split <;> rfl
  rw [this]
  by_cases hn : 0 < n
  · rw [big_single _ 0 _ (List.mem_range.mpr hn) List.nodup_range]; split <;> simp
  · have : n = 0 := by omega
    subst this; simp

/-- Publication is race-free in every execution graph: writers never touch
    a published node, readers only read nodes they have seen published. -/
theorem pub_drf (X : Exec) (val src : Nat → Nat) (mo : Nat → Nat → Prop)
    (G : GraphOk pubProg X val src mo)
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 :=
  protocol_drf G pub_ok vr_true (pub_init _) e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc

end Storage.Graph

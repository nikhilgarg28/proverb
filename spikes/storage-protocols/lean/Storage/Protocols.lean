/-
Two protocols checked against EVERY execution graph (`protocol_drf`):

  * a spin lock: any number of threads, each looping forever through
    CAS-acquire, write data, read data, release-store; the lock starts
    unlocked by an initializing thread's release store;
  * Arc: N threads each hold one share and read the data, then
    fetch_sub (acq_rel); the one that reads 1 holds all N shares and frees
    (writes) the data.

Both proofs hold for every value a load can return: a CAS that reads 7, or
a fetch_sub that reads 0, are covered (they get nothing they can use).
-/
import Storage.Protocol

namespace Storage.Graph
open Charter

/-- `N` shares of one object, counted. -/
structure Cnt (N : Nat) where
  n : Nat

namespace Cnt
variable {N : Nat}

instance : Charter (Cnt N) where
  join a b := ⟨a.n + b.n⟩
  valid x := x.n ≤ N
  empty := ⟨0⟩
  comm a b := by show (⟨a.n + b.n⟩ : Cnt N) = ⟨b.n + a.n⟩; rw [Nat.add_comm]
  assoc a b c := by show (⟨a.n + b.n + c.n⟩ : Cnt N) = ⟨a.n + (b.n + c.n)⟩; rw [Nat.add_assoc]
  unit a := by show (⟨a.n + 0⟩ : Cnt N) = a; simp
  valid_part a b h := by
    have : a.n + b.n ≤ N := h
    show a.n ≤ N; omega
  valid_empty := by show 0 ≤ N; omega

@[simp] theorem join_n (a b : Cnt N) : (join a b).n = a.n + b.n := rfl
@[simp] theorem empty_n : (empty : Cnt N).n = 0 := rfl
theorem valid_iff (x : Cnt N) : valid x ↔ x.n ≤ N := Iff.rfl
theorem ext {a b : Cnt N} (h : a.n = b.n) : a = b := by cases a; cases b; simp_all

theorem big_n (l : List Nat) (g : Nat → Cnt N) : (big l g).n = (l.map (fun t => (g t).n)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [big_cons, ih]

end Cnt

/-- Block 0 is the data: writing needs all `N` shares, reading needs one.
    Other blocks are atomics, accessed at one range. -/
def cntPerm (N : Nat) : Perm (Cnt N) where
  perm x a := (a.blk = 0 → (a.write = true → x.n = N ∧ 1 ≤ x.n) ∧ 1 ≤ x.n) ∧
    (a.blk ≠ 0 → a.atomic = true ∧ a.off = 0 ∧ a.size = 1)
  separate x y a b v pa pb := by
    rintro ⟨⟨hblk, _⟩, hw, hnot⟩
    have v' : x.n + y.n ≤ N := v
    by_cases h0 : a.blk = 0
    · have hb0 : b.blk = 0 := hblk ▸ h0
      obtain ⟨pa1, pa2⟩ := pa.1 h0
      obtain ⟨pb1, pb2⟩ := pb.1 hb0
      rcases hw with w | w
      · have := pa1 w; omega
      · have := pb1 w; omega
    · obtain ⟨aa, ao, as⟩ := pa.2 h0
      obtain ⟨ba, bo, bs⟩ := pb.2 (hblk ▸ h0)
      exact hnot ⟨aa, ba, hblk, ao.trans bo.symm, as.trans bs.symm⟩

def dataW : Access := ⟨0, 0, 1, true, false⟩
def dataR : Access := ⟨0, 0, 1, false, false⟩
def flagRMW : Access := ⟨1, 0, 1, true, true⟩
def flagW : Access := ⟨1, 0, 1, true, true⟩

/-- An operation that touches nothing. -/
def idle : Op := ⟨none, 0, false, fun _ => false, fun _ => 0, false, false, false⟩
def plain (a : Access) : Op := ⟨some a, 0, false, fun _ => false, fun _ => 0, false, false, false⟩
/-- A release store of `v` to the flag. -/
def relStore (v : Nat) : Op := ⟨some flagW, 1, false, fun _ => true, fun _ => v, false, false, true⟩

/-! ### Spin lock

States: 0 CAS(0→1, acq_rel), 1 write data, 2 read data, 3 release-store 0,
10 the initializer's release-store 0, anything else idle. -/

def lockOp : Nat → Op
  | 0 => ⟨some flagRMW, 1, true, fun v => v == 0, fun _ => 1, true, true, true⟩
  | 1 => plain dataW
  | 2 => plain dataR
  | 3 => relStore 0
  | 10 => relStore 0
  | _ => idle

def lockProg : Prog Nat (Cnt 1) where
  start t := if t = 0 then (10, ⟨1⟩) else (0, ⟨0⟩)
  op := lockOp
  next s v := match s with
    | 0 => if v = 0 then 1 else 0
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | _ => 11
  withdraws s v := s == 0 && v == 0
  post s v x i := match s with
    | 0 => if v = 0 then join x i else x
    | 3 => ⟨0⟩
    | 10 => ⟨0⟩
    | _ => x
  dep s _ x _ := match s with
    | 3 => x
    | 10 => x
    | _ => ⟨0⟩

def lockInv : Nat → Cnt 1 → Prop
  | 0, x => x.n = 0
  | 1, x => x.n = 1
  | 2, x => x.n = 1
  | 3, x => x.n = 1
  | 10, x => x.n = 1
  | _, _ => True

/-- What a write of `v` to the flag deposits: the data's share iff `v = 0`. -/
def lockMsg (_loc v : Nat) (d : Cnt 1) : Prop := if v = 0 then d.n = 1 else d.n = 0

theorem lock_ok : lockProg.ok (cntPerm 1) lockInv lockMsg (fun _ _ _ => True) where
  start t := by
    simp only [lockProg]; split <;> simp [lockInv]
  step s v x i _ hinv _ _ hm he := by
    refine ⟨?_, ?_, ?_⟩
    · match s, hinv with
      | 0, hinv =>
        by_cases hv : v = 0
        · have := hm (by simp [lockProg, hv]); simp [lockMsg, hv] at this
          simp [lockProg, lockInv, hv]; simp [lockInv] at hinv; omega
        · simp [lockProg, lockInv, hv]; exact hinv
      | 1, hinv => exact hinv
      | 2, hinv => exact hinv
      | 3, _ => simp [lockProg, lockInv]
      | 10, _ => simp [lockProg, lockInv]
      | n + 4, _ => simp [lockProg]; split <;> simp_all [lockInv]
    · intro f hv
      have i0 : ¬ (s = 0 ∧ v = 0) → i = empty := fun h => he (by simp [lockProg]; omega)
      have hv' : x.n + i.n + f.n ≤ 1 := hv
      show (lockProg.post s v x i).n + (lockProg.dep s v x i).n + f.n ≤ 1
      match s with
      | 0 =>
        by_cases hv0 : v = 0
        · simp [lockProg, hv0]; omega
        · have := i0 (by omega); subst this; simp [lockProg, hv0] at hv' ⊢; omega
      | 3 => have := i0 (by omega); subst this; simp [lockProg] at hv' ⊢; omega
      | 10 => have := i0 (by omega); subst this; simp [lockProg] at hv' ⊢; omega
      | 1 => have := i0 (by omega); subst this; simp [lockProg] at hv' ⊢; omega
      | 2 => have := i0 (by omega); subst this; simp [lockProg] at hv' ⊢; omega
      | n + 4 =>
        have := i0 (by omega); subst this
        simp only [lockProg] at hv' ⊢
        split <;> split <;> simp_all <;> omega
    · intro hw
      match s, hinv with
      | 0, _ =>
        have : v = 0 := by simpa [lockProg, lockOp] using hw
        simp [lockProg, lockOp, lockMsg]
      | 3, hinv => simp [lockProg, lockOp, lockMsg, relStore]; exact hinv
      | 10, hinv => simp [lockProg, lockOp, lockMsg, relStore]; exact hinv
      | 1, _ => simp [lockProg, lockOp, plain] at hw
      | 2, _ => simp [lockProg, lockOp, plain] at hw
      | n + 4, hinv =>
        simp only [lockProg, lockOp] at hw
        split at hw <;> simp_all [idle, relStore, lockProg, lockOp, lockMsg, lockInv]
  copy_step _ _ _ _ h := by simp [lockProg] at h
  rec_step _ _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  rec_copy _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  copy_op _ _ h := by simp [lockProg] at h
  copy_rel _ _ h := by simp [lockProg] at h
  pers_idem _ := Charter.unit _
  pers_core _ := Charter.unit_left _
  permits s x hinv a ha := by
    match s, hinv with
    | 0, _ => simp [lockProg, lockOp] at ha; subst ha; simp [cntPerm, flagRMW]
    | 1, hinv => simp [lockProg, lockOp, plain] at ha; subst ha; simp [cntPerm, dataW]; simp [lockInv] at hinv; omega
    | 2, hinv => simp [lockProg, lockOp, plain] at ha; subst ha; simp [cntPerm, dataR]; simp [lockInv] at hinv; omega
    | 3, _ => simp [lockProg, lockOp, relStore] at ha; subst ha; simp [cntPerm, flagW]
    | 10, _ => simp [lockProg, lockOp, relStore] at ha; subst ha; simp [cntPerm, flagW]
    | n + 4, _ =>
      simp only [lockProg, lockOp] at ha
      split at ha <;> (try simp [idle, relStore, plain] at ha) <;> subst ha <;> first | omega | simp [cntPerm, flagW]
  wd_op s v h := by
    simp [lockProg] at h; obtain ⟨rfl, rfl⟩ := h
    simp [lockProg, lockOp]
  wd_rel s v h s' v' hw hl hv := by
    simp [lockProg] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [lockProg] at hw hl hv ⊢
    match s' with
    | 0 => simp [lockOp] at hv
    | 1 => simp [lockOp, plain] at hw
    | 2 => simp [lockOp, plain] at hw
    | 3 => rfl
    | 10 => rfl
    | n + 4 => simp only [lockOp] at hw ⊢; split at hw <;> simp_all [idle, relStore]

theorem lock_init (n : Nat) :
    valid (big (List.range n) (fun t => (lockProg.start t).2)) := by
  show (big (List.range n) (fun t => (lockProg.start t).2)).n ≤ 1
  rw [Cnt.big_n]
  have : ∀ n, ((List.range n).map (fun t => (lockProg.start t).2.n)).sum = if n = 0 then 0 else 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      by_cases hk : k = 0
      · subst hk; simp [lockProg]
      · simp [lockProg, hk]
  rw [this]; split <;> omega

/-- The spin lock is race-free in every execution graph. -/
theorem lock_drf (X : Exec) (val src : Nat → Nat) (mo : Nat → Nat → Prop)
    (G : GraphOk lockProg X val src mo)
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 :=
  protocol_drf G lock_ok vr_true (lock_init _) e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc

/-! ### Arc

States: 0 read data, 1 fetch_sub (acq_rel), 2 free (write) data, 3 done,
10 the initializer's release-store of `N`. Each fetch_sub withdraws what
the previous one (or the initializer) deposited and deposits that plus its
own share, so a write of `v` to the counter carries `N - v` shares. The one
that reads 1 keeps all `N`. -/

def arcOp (N : Nat) : Nat → Op
  | 0 => plain dataR
  | 1 => ⟨some flagRMW, 1, true, fun _ => true, fun v => v - 1, true, true, true⟩
  | 2 => plain dataW
  | 10 => relStore N
  | _ => idle

def arcProg (N : Nat) : Prog Nat (Cnt N) where
  start t := if t = 0 then (10, ⟨0⟩) else (0, ⟨1⟩)
  op := arcOp N
  next s v := match s with
    | 0 => 1
    | 1 => if v = 1 then 2 else 3
    | _ => 3
  withdraws s _ := s == 1
  post s v x i := match s with
    | 1 => if v = 1 ∨ v = 0 then join x i else ⟨0⟩
    | 10 => ⟨0⟩
    | _ => x
  dep s v x i := match s with
    | 1 => if v = 1 ∨ v = 0 then ⟨0⟩ else join x i
    | 10 => x
    | _ => ⟨0⟩

def arcInv (N : Nat) : Nat → Cnt N → Prop
  | 0, x => x.n = 1
  | 1, x => x.n = 1
  | 2, x => x.n = N ∧ 1 ≤ N
  | 10, x => x.n = 0
  | _, _ => True

/-- A write of `v ≥ 1` to the counter carries `N - v` shares. -/
def arcMsg (N : Nat) (_loc v : Nat) (d : Cnt N) : Prop :=
  if v = 0 then True else v ≤ N ∧ d.n = N - v

theorem arc_ok (N : Nat) : (arcProg N).ok (cntPerm N) (arcInv N) (arcMsg N) (fun _ _ _ => True) where
  start t := by
    simp only [arcProg]; split <;> simp [arcInv]
  step s v x i _ hinv _ _ hm he := by
    have hm1 : s = 1 → arcMsg N 1 v i := fun h => by
      subst h; have := hm (by simp [arcProg]); simpa [arcProg, arcOp] using this
    have i0 : s ≠ 1 → i = empty := fun h => he (by simp [arcProg, h])
    refine ⟨?_, ?_, ?_⟩
    · match s, hinv with
      | 0, hinv => exact hinv
      | 1, hinv =>
        have m := hm1 rfl
        simp only [arcInv] at hinv
        by_cases v1 : v = 1
        · simp [arcMsg, v1] at m
          simp [arcProg, arcInv, v1]; omega
        · simp [arcProg, arcInv, v1]
      | 2, _ => simp [arcProg, arcInv]
      | 10, _ => simp [arcProg, arcInv]
      | n + 3, _ => simp only [arcProg]; split <;> simp_all [arcInv]
    · intro f hv
      have hv' : x.n + i.n + f.n ≤ N := hv
      show ((arcProg N).post s v x i).n + ((arcProg N).dep s v x i).n + f.n ≤ N
      match s with
      | 1 =>
        simp only [arcProg]
        split <;> simp <;> omega
      | 0 => have := i0 (by omega); subst this; simp [arcProg] at hv' ⊢; omega
      | 2 => have := i0 (by omega); subst this; simp [arcProg] at hv' ⊢; omega
      | 10 => have := i0 (by omega); subst this; simp [arcProg] at hv' ⊢; omega
      | n + 3 =>
        have := i0 (by omega); subst this
        simp only [arcProg] at hv' ⊢
        split <;> (try split) <;> simp_all <;> omega
    · intro hw
      match s, hinv with
      | 1, hinv =>
        have m := hm1 rfl
        simp only [arcInv] at hinv
        simp only [arcProg, arcOp, arcMsg] at m ⊢
        by_cases v0 : v = 0
        · simp [v0]
        by_cases v1 : v = 1
        · simp [v1]
        simp only [v0, ite_false] at m
        have : ¬ (v - 1 = 0) := by omega
        simp only [v1, v0, or_self, ite_false, this, Cnt.join_n]
        omega
      | 10, hinv =>
        simp only [arcInv] at hinv
        simp only [arcProg, arcOp, arcMsg, relStore]
        split <;> simp_all
      | 0, _ => simp [arcProg, arcOp, plain] at hw
      | 2, _ => simp [arcProg, arcOp, plain] at hw
      | n + 3, _ =>
        simp only [arcProg, arcOp] at hw
        split at hw <;> simp_all [idle, relStore, plain, arcProg, arcOp, arcMsg, arcInv]
  copy_step _ _ _ _ h := by simp [arcProg] at h
  rec_step _ _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  rec_copy _ _ _ _ _ _ _ _ _ := Prog.recOK_none rfl _ _ _ _
  copy_op _ _ h := by simp [arcProg] at h
  copy_rel _ _ h := by simp [arcProg] at h
  pers_idem _ := Charter.unit _
  pers_core _ := Charter.unit_left _
  permits s x hinv a ha := by
    match s, hinv with
    | 0, hinv =>
      simp [arcProg, arcOp, plain] at ha; subst ha; simp [cntPerm, dataR]; simp [arcInv] at hinv; omega
    | 1, _ => simp [arcProg, arcOp] at ha; subst ha; simp [cntPerm, flagRMW]
    | 2, hinv =>
      simp [arcProg, arcOp, plain] at ha; subst ha; simp [cntPerm, dataW]; simp [arcInv] at hinv; omega
    | n + 3, _ =>
      simp only [arcProg, arcOp] at ha
      split at ha <;> (try simp [idle, relStore, plain] at ha) <;> subst ha <;>
        first | omega | simp [cntPerm, flagW]
  wd_op s v h := by
    simp [arcProg] at h; subst h
    simp [arcProg, arcOp]
  wd_rel s v h s' v' hw hl hv := by
    simp [arcProg] at h; subst h
    simp only [arcProg] at hw hl hv ⊢
    match s' with
    | 0 => simp [arcOp, plain] at hw
    | 1 => rfl
    | 2 => simp [arcOp, plain] at hw
    | n + 3 => simp only [arcOp] at hw ⊢; split at hw <;> simp_all [idle, relStore]

theorem arc_init (N n : Nat) (hn : n ≤ N + 1) :
    valid (big (List.range n) (fun t => ((arcProg N).start t).2)) := by
  show (big (List.range n) (fun t => ((arcProg N).start t).2)).n ≤ N
  rw [Cnt.big_n]
  have : ∀ n, ((List.range n).map (fun t => ((arcProg N).start t).2.n)).sum = n - 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      by_cases hk : k = 0
      · subst hk; simp [arcProg]
      · simp [arcProg, hk]; omega
  rw [this]; omega

/-- Arc is race-free in every execution graph with at most `N` sharing
    threads: in particular the free happens after every other thread's read. -/
theorem arc_drf (N : Nat) (X : Exec) (val src : Nat → Nat) (mo : Nat → Nat → Prop)
    (G : GraphOk (arcProg N) X val src mo) (hn : X.nt ≤ N + 1)
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 :=
  protocol_drf G (arc_ok N) vr_true (arc_init N _ hn) e1 e2 h1 h2 hth a1 a2 ha1 ha2 hc

/-! ### The graph assumptions are satisfiable

A concrete lock execution: thread 0 initializes; thread 1 acquires (its
CAS reads the initial 0), writes, reads, releases. -/

def lockX : Exec where
  nt := 2
  len t := if t = 0 then 1 else 4
  N := 5
  th e := if e = 0 then 0 else 1
  ix e := if e = 0 then 0 else e - 1
  id t j := if t = 0 then j else j + 1
  acc e := if e = 0 then some flagW else if e = 1 then some flagRMW
    else if e = 2 then some dataW else if e = 3 then some dataR
    else if e = 4 then some flagW else none
  sw e e' := e = 0 ∧ e' = 1
  rank e := e

theorem lockX_ok : lockX.ok where
  th_lt e h := by
    simp only [lockX] at *; by_cases h0 : e = 0 <;> simp [h0]
  ix_lt e h := by
    simp only [lockX] at *; by_cases h0 : e = 0 <;> simp [h0] <;> omega
  id_lt t j ht hj := by
    simp only [lockX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [lockX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  ix_id t j ht hj := by
    simp only [lockX] at *
    by_cases h0 : t = 0
    · subst h0; simp at hj; subst hj; rfl
    · simp [h0] at hj ⊢
  id_th e h := by
    simp only [lockX] at *; by_cases h0 : e = 0 <;> simp [h0] <;> omega
  rank_po e e' h h' hp := by
    simp only [lockX, Exec.po] at *
    by_cases h0 : e = 0 <;> by_cases h1 : e' = 0 <;> simp [h0, h1] at hp ⊢ <;> omega
  rank_sw e e' h := by simp only [lockX] at *; omega

def lockVal (_ : Nat) : Nat := 0
def lockSrc (_ : Nat) : Nat := 0
def lockMo (a b : Nat) : Prop := a = 0 ∧ b = 1

theorem lockX_ctl : ∀ e, e < 5 → ctl lockProg lockX lockVal (lockX.th e) (lockX.ix e) =
    if e = 0 then 10 else e - 1 := by
  intro e he
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem lockX_graph : GraphOk lockProg lockX lockVal lockSrc lockMo where
  hX := lockX_ok
  acc e he := by
    have he' : e < 5 := he
    simp only [opAt]; rw [lockX_ctl e he']
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
  src_lt e he _ := by show 0 < 5; omega
  src_w e he hr := by
    have he' : e < 5 := he
    simp only [opAt] at hr ⊢; rw [lockX_ctl e he'] at hr ⊢
    rw [show lockSrc e = 0 from rfl, lockX_ctl 0 (by omega)]
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [lockProg, lockOp, relStore, plain, lockVal] at hr ⊢
  sw e he hr _ _ := by
    have he' : e < 5 := he
    simp only [opAt] at hr; rw [lockX_ctl e he'] at hr
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [lockProg, lockOp, relStore, plain] at hr
    exact ⟨rfl, rfl⟩
  mo_total e e' he he' m1 _ m2 _ _ ne := by
    have he1 : e < 5 := he
    have he2 : e' < 5 := he'
    simp only [opAt] at m1 m2; rw [lockX_ctl e he1] at m1; rw [lockX_ctl e' he2] at m2
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [lockProg, lockOp, relStore, plain] at m1 m2 ne
  atomic e he _ m _ := by
    have he' : e < 5 := he
    simp only [opAt] at m; rw [lockX_ctl e he'] at m
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [lockProg, lockOp, relStore, plain] at m
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro ⟨w, ⟨_, h1⟩, ⟨h2, _⟩⟩
    omega

end Storage.Graph

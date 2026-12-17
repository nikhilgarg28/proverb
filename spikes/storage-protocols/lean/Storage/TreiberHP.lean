/-
A Treiber stack with hazard pointers and address reuse, for any number of
threads running any sequence of pushes and pops (`LENDING.md`).

Cells (block 0, atomic): `head` at 0, the allocator `L` at 1 (a bitmask
of allocated addresses), `hp[u]` at `2 + u`. Node `a` (1 ≤ a ≤ A) has one
plain cell `next` at block `a`, offset 0.

Thread 0 stores `head := 0` and `L := 0` (every node free). Every other
thread `t` runs its script `scr t`: `some true` pushes, `some false` pops,
`none` stops.

* push: `a := alloc` (an RMW on `L` taking the lowest free address;
  retried while none is free); loop { `h := load head`; `a.next := h`;
  CAS `head` from `h` to `a` }.
* pop: loop { `h := load head`; if `h = 0` return; `hp[t] := h`; fence;
  if `load head ≠ h` retry; `n := h.next`; CAS `head` from `h` to `n`;
  `hp[t] := 0`; on CAS failure retry }; then reclaim: loop { fence;
  load every `hp[u]`; if none is `h`, `free h` (an RMW on `L`) and stop }.

Stakes (`Lend.St`): units keyed `(address, w, r)`. A head write `w` that
writes address `x` lends the units `(x, w, r)` (`r < N`) as separate
messages; a validating load `r` takes `(x, src r, r)`; the next `hp[t]`
store returns it; the free collects every unit of `x` nobody else holds.
-/
import Storage.Lend
import Storage.FenceLog

namespace Storage.TreiberHP
open Storage.Graph Storage.Lend Storage.FenceLog Charter Classical

/-! ### The program -/

inductive Ctl
  | I0 | IL | done
  | PA (k : Nat) | PH (k a : Nat) | PW (k a h : Nat) | PC (k a h : Nat)
  | QH (k : Nat) | QC (k h : Nat) | QF (k h : Nat) | QV (k h : Nat) | QN (k h : Nat)
  | QX (k h n : Nat) | QZ (k h : Nat) (ok : Bool)
  | RF (k h : Nat) | RS (k h u : Nat) | RD (k h : Nat)
  deriving DecidableEq

section Prog
variable (A : Nat) (scr : Nat → Nat → Option Bool) (nt : Nat)

/-- The lowest free address of mask `m`, if any. -/
def alloc (m : Nat) : Option Nat := ((List.range A).map (· + 1)).find? (fun a => !m.testBit a)

def begin (t k : Nat) : Ctl :=
  match scr t k with
  | some true => .PA k
  | some false => .QH k
  | none => .done

def start (t : Nat) : Ctl := if t = 0 then .I0 else begin scr t 0

def next (t : Nat) : Ctl → Nat → Ctl
  | .I0, _ => .IL
  | .IL, _ => .done
  | .done, _ => .done
  | .PA k, m => match alloc A m with
    | some a => .PH k a
    | none => .PA k
  | .PH k a, h => .PW k a h
  | .PW k a h, _ => .PC k a h
  | .PC k a h, v => if v = h then begin scr t (k + 1) else .PH k a
  | .QH k, h => if h = 0 then begin scr t (k + 1) else .QC k h
  | .QC k h, _ => .QF k h
  | .QF k h, _ => .QV k h
  | .QV k h, v => if v = h then .QN k h else .QH k
  | .QN k h, n => .QX k h n
  | .QX k h n, v => .QZ k h (decide (v = h))
  | .QZ k h ok, _ => if ok then .RF k h else .QH k
  | .RF k h, _ => .RS k h 0
  | .RS k h u, v => if v = h then .RF k h else if u + 1 < nt then .RS k h (u + 1) else .RD k h
  | .RD k _, _ => begin scr t (k + 1)

end Prog

def headA (w : Bool) : Access := ⟨0, 0, 1, w, true⟩
def LA : Access := ⟨0, 1, 1, true, true⟩
def hpA (u : Nat) (w : Bool) : Access := ⟨0, 2 + u, 1, w, true⟩
def nextA (a : Nat) (w : Bool) : Access := ⟨a, 0, 1, w, false⟩

/-- Each state's access (thread `t`). A CAS is a write access whether it
    succeeds or not; atomics never race, so only the stores the fence
    argument uses need the flag. -/
def accOf (t : Nat) : Ctl → Option Access
  | .I0 => some (headA true)
  | .IL => some LA
  | .done => none
  | .PA _ => some LA
  | .PH _ _ => some (headA false)
  | .PW _ a _ => some (nextA a true)
  | .PC _ _ _ => some (headA true)
  | .QH _ => some (headA false)
  | .QC _ _ => some (hpA t true)
  | .QF _ _ => none
  | .QV _ _ => some (headA false)
  | .QN _ h => some (nextA h false)
  | .QX _ _ _ => some (headA true)
  | .QZ _ _ _ => some (hpA t true)
  | .RF _ _ => none
  | .RS _ _ u => some (hpA u false)
  | .RD _ _ => some LA

/-- Atomic reads (loads, CASes, RMWs). -/
def isRd : Ctl → Bool
  | .PA _ | .PH _ _ | .PC _ _ _ | .QH _ | .QV _ _ | .QX _ _ _ | .RS _ _ _ | .RD _ _ => true
  | _ => false

/-- Atomic writes, given the value read. -/
def isWr : Ctl → Nat → Bool
  | .I0, _ | .IL, _ | .PA _, _ | .QC _ _, _ | .QZ _ _ _, _ | .RD _ _, _ => true
  | .PC _ _ h, v => decide (v = h)
  | .QX _ h _, v => decide (v = h)
  | _, _ => false

/-- The value an atomic write stores, given the value read. -/
def wvOf (A : Nat) : Ctl → Nat → Nat
  | .PA _, m => match alloc A m with
    | some a => m ^^^ 2 ^ a
    | none => m
  | .PC _ a _, _ => a
  | .QX _ _ n, _ => n
  | .QC _ h, _ => h
  | .RD _ h, m => m ^^^ 2 ^ h
  | _, _ => 0

/-- The value a plain write stores. -/
def pwOf : Ctl → Nat
  | .PW _ _ h => h
  | _ => 0

def isFence : Ctl → Bool
  | .QF _ _ | .RF _ _ => true
  | _ => false

/-- The address a successful head write lends (it writes that address). -/
def lendOf : Ctl → Nat → Option Nat
  | .PC _ a h, v => if v = h ∧ a ≠ 0 then some a else none
  | .QX _ h n, v => if v = h ∧ n ≠ 0 then some n else none
  | _, _ => none

/-! ### Executions -/

section Exe
variable (X : Exec) (A : Nat) (scr : Nat → Nat → Option Bool) (val : Nat → Nat)
  (rf : Nat → Option Nat)

def ctl (t : Nat) : Nat → Ctl
  | 0 => start scr t
  | j + 1 => next A scr X.nt t (ctl t j) (val (X.id t j))

def stAt (e : Nat) : Ctl := ctl X A scr val (X.th e) (X.ix e)

def src (e : Nat) : Nat := (rf e).getD 0

def prevE (e : Nat) : Nat := X.id (X.th e) (X.ix e - 1)

/-- The QV event of a QZ: three events back. -/
def qvOf (e : Nat) : Nat := X.id (X.th e) (X.ix e - 3)

/-- The units an event keeps; the rest it deposits. -/
def keep (e : Nat) : Nat → Nat → Nat → Prop :=
  match stAt X A scr val e with
  | .IL | .RD _ _ => fun _ _ _ => False
  | .PA _ => fun b _ _ => alloc A (val e) = some b
  | .PC _ _ h => fun _ _ _ => val e ≠ h
  | .QX _ h _ => fun b _ _ => val e ≠ h ∨ b = h
  | .QZ _ h _ => fun b w r => ¬ (b = h ∧ w = src rf (qvOf X e) ∧ r = qvOf X e)
  | _ => fun _ _ _ => True

/-- The units an event lends: `(x, e, r)` for every `r < N`, where `x` is
    the address it writes to `head`. -/
def lend (e : Nat) : Nat → Nat → Nat → Prop :=
  fun b w r => lendOf (stAt X A scr val e) (val e) = some b ∧ w = e ∧ r < X.N ∧
    ¬ keep X A scr val rf e b w r

/-- Messages: `w * (N + 1) + j` is event `w`'s keyed message for load `j`
    (`j < N`), or its main message (`j = N`). -/
def B : Nat := X.N + 1
def mainM (w : Nat) : Nat := w * B X + X.N
def keyM (w r : Nat) : Nat := w * B X + r

/-- What message `m` carries, out of its source's combined input. -/
def depSet (m : Nat) : Nat → Nat → Nat → Prop :=
  let w := m / B X
  let j := m % B X
  if j = X.N then fun b w' r' => ¬ keep X A scr val rf w b w' r' ∧ ¬ lend X A scr val rf w b w' r'
  else fun b w' r' => lend X A scr val rf w b w' r' ∧ r' = j

/-- Event `r` is a validating load that succeeded. -/
def qvOk (r : Nat) : Prop := ∃ k h, stAt X A scr val r = .QV k h ∧ val r = h

/-- Message `m` is a keyed message its load took. -/
def taken (m : Nat) : Prop :=
  m % B X < X.N ∧ qvOk X A scr val (m % B X) ∧ rf (m % B X) = some (m / B X)

/-- Message `m` carries a unit of address `x` for its collector: a keyed
    message of a write lending `x`, or the main message of a `hp` reset
    returning a unit of `x`. -/
def fragOf (x m : Nat) : Prop :=
  (m % B X < X.N ∧ lendOf (stAt X A scr val (m / B X)) (val (m / B X)) = some x) ∨
  (m % B X = X.N ∧ ∃ k ok, stAt X A scr val (m / B X) = .QZ k x ok)

def isColl (x c : Nat) : Prop := ∃ k, stAt X A scr val c = .RD k x

/-- What a free of `x` collects: every message carrying a unit of `x` that
    happens before it, that no load took, and that no earlier free of `x`
    collected. -/
def collects (c m : Nat) : Prop :=
  ∃ k x, stAt X A scr val c = .RD k x ∧ fragOf X A scr val x m ∧ X.hb (m / B X) c ∧
    ¬ taken X A scr val rf m ∧
    ¬ ∃ c', isColl X A scr val x c' ∧ X.hb c' c ∧ X.hb (m / B X) c'

/-- The main message of the write an atomic read reads from, if any. -/
def srcMain (e : Nat) : List Nat :=
  match rf e with
  | some w => [mainM X w]
  | none => []

noncomputable def wdOf (e : Nat) : List Nat :=
  match stAt X A scr val e with
  | .PA _ => srcMain X rf e
  | .PC _ _ h => if val e = h then srcMain X rf e else []
  | .QX _ h _ => if val e = h then srcMain X rf e else []
  | .QV _ h => if val e = h then (match rf e with | some w => [keyM X w e] | none => []) else []
  | .RD _ _ => srcMain X rf e ++
      (List.range (X.N * B X)).filter (fun m => decide (collects X A scr val rf e m))
  | _ => []

/-- Thread 0 starts with every node, whole, recording nothing. -/
def initOf (t : Nat) : St :=
  fun b _ _ => if t = 0 ∧ 1 ≤ b ∧ b ≤ A then U.one none else U.none

noncomputable def postOf (e : Nat) (J : St) : St :=
  match stAt X A scr val e with
  | .PW _ a h => setval J a (some h)
  | _ => restrict J (keep X A scr val rf e)

noncomputable def depOf (m : Nat) (J : St) : St := restrict J (depSet X A scr val rf m)

/-- Each event's combined input (holding before plus what it withdraws), by
    recursion along happens-before (the guards always hold in a well-formed
    graph). -/
noncomputable def inp (e : Nat) : St :=
  let pre : St :=
    if h : X.ix e ≠ 0 ∧ X.rank (prevE X e) < X.rank e then
      postOf X A scr val rf (prevE X e) (inp (prevE X e))
    else initOf A (X.th e)
  join pre (big (wdOf X A scr val rf e) (fun m =>
    if h : X.rank (m / B X) < X.rank e then depOf X A scr val rf m (inp (m / B X)) else empty))
termination_by X.rank e
decreasing_by
  · exact h.2
  · exact h

noncomputable def flow : Flow St where
  init := initOf A
  post e := postOf X A scr val rf e (inp X A scr val rf e)
  M := X.N * B X
  msrc m := m / B X
  dep m := depOf X A scr val rf m (inp X A scr val rf (m / B X))
  wd := wdOf X A scr val rf

end Exe

/-! ### The graph facts -/

section Facts
variable (X : Exec) (A : Nat) (scr : Nat → Nat → Option Bool) (val : Nat → Nat)
  (rf : Nat → Option Nat)

/-- The cell an event accesses. -/
def cellAt (e : Nat) : Option (Nat × Nat) :=
  (accOf (X.th e) (stAt X A scr val e)).map fun a => (a.blk, a.off)

/-- An atomic write. -/
def AW (e : Nat) : Prop := e < X.N ∧ isWr (stAt X A scr val e) (val e) = true

/-- RC11 (and C++20) facts about the execution graph. -/
structure TG (mo sc : Nat → Nat → Prop) (pl : Nat → Nat) : Prop where
  hX : X.ok
  acc : ∀ e, e < X.N → X.acc e = accOf (X.th e) (stAt X A scr val e)
  /-- An atomic read returns the initial 0 or the value of a write of its cell. -/
  rd : ∀ e, e < X.N → isRd (stAt X A scr val e) = true →
    (rf e = none ∧ val e = 0) ∨
    ∃ w, rf e = some w ∧ w < X.N ∧ isWr (stAt X A scr val w) (val w) = true ∧
      cellAt X A scr val w = cellAt X A scr val e ∧ val e = wvOf A (stAt X A scr val w) (val w)
  /-- An RMW reads the write just before it in modification order. -/
  rmw : ∀ e, e < X.N → isRd (stAt X A scr val e) = true → isWr (stAt X A scr val e) (val e) = true →
    ∃ w, rf e = some w ∧ mo w e ∧ ∀ w', ¬ (mo w w' ∧ mo w' e)
  /-- Every atomic is release/acquire: reading from a write synchronizes. -/
  sw : ∀ e w, e < X.N → rf e = some w → X.sw w e
  mo_asym : ∀ a b, mo a b → ¬ mo b a
  mo_trans : ∀ a b c, mo a b → mo b c → mo a c
  mo_dom : ∀ a b, mo a b → AW X A scr val a ∧ AW X A scr val b ∧
    cellAt X A scr val a = cellAt X A scr val b
  mo_total : ∀ a b, AW X A scr val a → AW X A scr val b →
    cellAt X A scr val a = cellAt X A scr val b → a ≠ b → mo a b ∨ mo b a
  mo_po : ∀ a b, AW X A scr val a → AW X A scr val b →
    cellAt X A scr val a = cellAt X A scr val b → X.po a b → mo a b
  fences : SCFences X rf mo sc (fun f => isFence (stAt X A scr val f) = true)
  /-- A plain read of `h.next` reads a plain write of it: earlier in rank
      (no load buffering), and with no write of the cell in between. -/
  plain : ∀ e, e < X.N → ∀ k h, stAt X A scr val e = .QN k h →
    pl e < X.N ∧ plainWrite X (pl e) (h, 0) ∧ val e = pwOf (stAt X A scr val (pl e)) ∧
    X.rank (pl e) < X.rank e ∧ ∀ w, plainWrite X w (h, 0) → ¬ (X.hb (pl e) w ∧ X.hb w e)

end Facts

/-! ### Message numbering -/

theorem div_B {X : Exec} {w j : Nat} (hj : j < B X) : (w * B X + j) / B X = w := by
  have hB : 0 < B X := by unfold B; omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem mod_B {X : Exec} {w j : Nat} (hj : j < B X) : (w * B X + j) % B X = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem main_div (X : Exec) (w : Nat) : mainM X w / B X = w := div_B (by unfold B; omega)
theorem main_mod (X : Exec) (w : Nat) : mainM X w % B X = X.N := mod_B (by unfold B; omega)
theorem key_div {X : Exec} (w : Nat) {r : Nat} (hr : r < X.N) : keyM X w r / B X = w :=
  div_B (by unfold B; omega)
theorem key_mod {X : Exec} (w : Nat) {r : Nat} (hr : r < X.N) : keyM X w r % B X = r :=
  mod_B (by unfold B; omega)

theorem main_lt {X : Exec} {w : Nat} (hw : w < X.N) : mainM X w < X.N * B X := by
  unfold mainM B
  have : (w + 1) * (X.N + 1) ≤ X.N * (X.N + 1) := Nat.mul_le_mul_right _ hw
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem key_lt {X : Exec} {w r : Nat} (hw : w < X.N) (hr : r < X.N) : keyM X w r < X.N * B X := by
  unfold keyM B
  have : (w + 1) * (X.N + 1) ≤ X.N * (X.N + 1) := Nat.mul_le_mul_right _ hw
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Every message index is a main or a keyed message of its source. -/
theorem msg_eq (X : Exec) (m : Nat) : m = m / B X * B X + m % B X := by
  rw [Nat.mul_comm]; exact (Nat.div_add_mod m (B X)).symm

theorem msrc_lt {X : Exec} {m : Nat} (hm : m < X.N * B X) : m / B X < X.N := by
  have hB : 0 < B X := by unfold B; omega
  exact (Nat.div_lt_iff_lt_mul hB).mpr hm

/-! ### Structural facts about the flow -/

section Struct
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

theorem src_hb {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hw : rf e = some w) : X.hb w e := by
  rcases G.rd e he hr with ⟨h0, _⟩ | ⟨w', hw', w'N, _⟩
  · rw [hw] at h0; cases h0
  · rw [hw] at hw'; cases hw'
    exact Relation.TransGen.single ⟨w'N, he, Or.inr (G.sw e w he hw)⟩

theorem srcMain_hb {e m : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hm : m ∈ srcMain X rf e) : X.hb (m / B X) e := by
  unfold srcMain at hm
  split at hm
  · rename_i w hw
    simp only [List.mem_singleton] at hm; subst hm
    rw [main_div]; exact src_hb G he hr hw
  · simp at hm

/-- What an event withdraws was deposited before it. -/
theorem wd_hb {e m : Nat} (he : e < X.N) (hm : m ∈ wdOf X A scr val rf e) : X.hb (m / B X) e := by
  unfold wdOf at hm
  split at hm
  · exact srcMain_hb G he (by rename_i h; rw [h]; rfl) hm
  · split at hm
    · exact srcMain_hb G he (by rename_i h _; rw [h]; rfl) hm
    · simp at hm
  · split at hm
    · exact srcMain_hb G he (by rename_i h _; rw [h]; rfl) hm
    · simp at hm
  · rename_i k h hs
    split at hm
    · split at hm
      · rename_i w hw
        simp only [List.mem_singleton] at hm; subst hm
        rw [key_div w he]; exact src_hb G he (by rw [hs]; rfl) hw
      · simp at hm
    · simp at hm
  · rename_i hs
    rcases List.mem_append.mp hm with hm | hm
    · exact srcMain_hb G he (by rw [hs]; rfl) hm
    · have := (List.mem_filter.mp hm).2
      obtain ⟨_, _, _, _, hb, _⟩ := of_decide_eq_true this
      exact hb
  · simp at hm

theorem prev_rank {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    X.rank (prevE X e) < X.rank e := by
  have hX := G.hX
  have ht := hX.th_lt e he
  have hi := hX.ix_lt e he
  have hj : X.ix e - 1 < X.len (X.th e) := by omega
  apply hX.rank_po _ _ (hX.id_lt _ _ ht hj) he
  exact ⟨hX.th_id _ _ ht hj, by rw [hX.ix_id _ _ ht hj]; omega⟩

/-- The combined input, with the guards discharged. -/
theorem inp_eq {e : Nat} (he : e < X.N) :
    inp X A scr val rf e = join (Flow.pre X (flow X A scr val rf) e)
      (big (wdOf X A scr val rf e) (flow X A scr val rf).dep) := by
  rw [inp]
  congr 1
  · simp only [Flow.pre, flow, prevE]
    by_cases h0 : X.ix e = 0
    · simp [h0]
    · have := prev_rank G he h0
      simp only [prevE] at this
      simp [h0, this]
  · apply big_congr
    intro m hm
    have := rank_hb G.hX (wd_hb G he hm)
    simp [this, flow]

theorem inS_eq {e : Nat} (he : e < X.N) :
    Flow.inS X (flow X A scr val rf) e = inp X A scr val rf e := by
  rw [inp_eq G he]
  unfold Flow.inS
  simp only [flow, big_nil, Charter.unit]

end Struct

/-! ### What an event produces is what it consumed -/

theorem big_slot {α : Type} (l : List α) (g : α → St) (b w r : Nat) :
    (big l g) b w r = l.foldr (fun i acc => U.join (g i b w r) acc) U.none := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [big_cons, join_apply, ih, List.foldr_cons]

/-- A join where at most one member has a unit in a slot. -/
theorem big_slot_one {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup) (g : α → St)
    (b w r : Nat) (i0 : α) (h : ∀ i ∈ l, i ≠ i0 → g i b w r = U.none) :
    (big l g) b w r = if i0 ∈ l then g i0 b w r else U.none := by
  induction l with
  | nil => simp [big_slot]
  | cons i l ih =>
    have nd' := (List.nodup_cons.mp nd)
    have ih' := ih nd'.2 (fun j hj hne => h j (List.mem_cons_of_mem _ hj) hne)
    simp only [big_cons, join_apply, ih']
    by_cases hi : i = i0
    · subst hi
      have : i ∉ l := nd'.1
      simp [this]
    · rw [h i (List.mem_cons_self) hi]
      simp [List.mem_cons, Ne.symm hi]

theorem msgs_mem {X : Exec} {e m : Nat} :
    m ∈ (List.range (X.N * B X)).filter (fun m => decide (m / B X = e)) ↔
      m < X.N * B X ∧ m / B X = e := by
  simp [List.mem_filter]

section Out
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat}

theorem out_slot {e : Nat} (he : e < X.N) (b w r : Nat) :
    (Flow.out (flow X A scr val rf) e) b w r =
      if keep X A scr val rf e b w r then U.none else inp X A scr val rf e b w r := by
  unfold Flow.out Flow.msgs
  simp only [flow]
  let J := inp X A scr val rf e
  -- the one message that may hold this slot
  let j0 : Nat := if lend X A scr val rf e b w r then r else X.N
  have j0lt : j0 < B X := by
    simp only [j0]; split
    · rename_i hl; have := hl.2.2.1; unfold B; omega
    · unfold B; omega
  have m0 : e * B X + j0 < X.N * B X := by
    have hB : j0 < B X := j0lt
    have : (e + 1) * B X ≤ X.N * B X := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdep : ∀ m, m / B X = e →
      depOf X A scr val rf m (inp X A scr val rf (m / B X)) b w r =
        if depSet X A scr val rf m b w r then J b w r else U.none := by
    intro m hm; simp only [depOf, restrict_apply, hm, J]
  rw [big_slot_one _ (List.nodup_range.filter _) _ b w r (e * B X + j0)]
  · have hmem : e * B X + j0 ∈ (List.range (X.N * B X)).filter (fun m => decide (m / B X = e)) :=
      msgs_mem.mpr ⟨m0, div_B j0lt⟩
    split
    case isFalse hn => exact absurd hmem hn
    rw [hdep _ (div_B j0lt)]
    simp only [depSet, div_B j0lt, mod_B j0lt]
    by_cases hk : keep X A scr val rf e b w r
    · have hl : ¬ lend X A scr val rf e b w r := fun h => h.2.2.2 hk
      simp only [j0, hl, ite_false, ite_true, hk, not_true, false_and, J]
    · simp only [hk, ite_false]
      by_cases hl : lend X A scr val rf e b w r
      · have hr := hl.2.2.1
        have : r ≠ X.N := by omega
        simp [j0, hl, this, J]
      · simp [j0, hl, hk, J]
  · intro m hm hne
    obtain ⟨mlt, hmd⟩ := msgs_mem.mp hm
    rw [hdep m hmd]
    have em := msg_eq X m
    rw [hmd] at em
    have hj : m % B X ≠ j0 := fun h => hne (by rw [em, h])
    simp only [depSet, hmd]
    split
    · rename_i hN
      have : lend X A scr val rf e b w r := Classical.byContradiction fun hl => by
        simp only [j0, hl, ite_false] at hj; exact hj hN
      simp only [this, not_true, and_false, ite_false]
    · rename_i hN
      split
      · rename_i hd
        have : lend X A scr val rf e b w r := hd.1
        simp only [j0, this, ite_true] at hj
        exact absurd hd.2.symm hj
      · rfl

end Out

section OutS
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat}

def isPW : Ctl → Bool
  | .PW _ _ _ => true
  | _ => false

theorem keep_PW {e : Nat} {k a h : Nat} (hs : stAt X A scr val e = .PW k a h) (b w r : Nat) :
    keep X A scr val rf e b w r := by
  unfold keep; rw [hs]; trivial

/-- Every event but a plain write produces exactly what it consumed. -/
theorem outS_eq {e : Nat} (he : e < X.N) (hs : isPW (stAt X A scr val e) = false) :
    Flow.outS (flow X A scr val rf) e = inp X A scr val rf e := by
  funext b w r
  unfold Flow.outS
  rw [join_apply, out_slot he]
  have hp : (flow X A scr val rf).post e = restrict (inp X A scr val rf e) (keep X A scr val rf e) := by
    show postOf X A scr val rf e _ = _
    unfold postOf
    split
    · rename_i h; rw [h] at hs; cases hs
    all_goals rfl
  rw [hp, restrict_apply]
  by_cases hk : keep X A scr val rf e b w r <;> simp [hk]

/-- A plain write produces its input with the node's record set. -/
theorem outS_PW {e : Nat} (he : e < X.N) {k a h : Nat} (hs : stAt X A scr val e = .PW k a h) :
    Flow.outS (flow X A scr val rf) e = setval (inp X A scr val rf e) a (some h) := by
  funext b w r
  unfold Flow.outS
  rw [join_apply, out_slot he]
  have hp : (flow X A scr val rf).post e = setval (inp X A scr val rf e) a (some h) := by
    show postOf X A scr val rf e _ = _
    unfold postOf; rw [hs]
  rw [hp]
  simp [keep_PW (rf := rf) hs b w r]

end OutS

/-! ### The control flow -/

section Ctl
variable {A : Nat} {scr : Nat → Nat → Option Bool} {nt t v : Nat} {s : Ctl}

theorem begin_cases (t k : Nat) : begin scr t k = .PA k ∨ begin scr t k = .QH k ∨ begin scr t k = .done := by
  unfold begin; split <;> simp

theorem next_ne_I0 : next A scr nt t s v ≠ .I0 := by
  cases s <;> simp only [next] <;> (repeat' split) <;> simp_all [begin] <;> (repeat' split) <;> simp

theorem inv_IL (h : next A scr nt t s v = .IL) : s = .I0 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all [begin] <;>
    (repeat' split at h) <;> simp_all

theorem inv_QC {k h : Nat} (hn : next A scr nt t s v = .QC k h) : s = .QH k ∧ v = h ∧ h ≠ 0 := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_QF {k h : Nat} (hn : next A scr nt t s v = .QF k h) : s = .QC k h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_QV {k h : Nat} (hn : next A scr nt t s v = .QV k h) : s = .QF k h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_QN {k h : Nat} (hn : next A scr nt t s v = .QN k h) : s = .QV k h ∧ v = h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_QX {k h n : Nat} (hn : next A scr nt t s v = .QX k h n) : s = .QN k h ∧ v = n := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_QZ {k h : Nat} {ok : Bool} (hn : next A scr nt t s v = .QZ k h ok) :
    ∃ n, s = .QX k h n ∧ ok = decide (v = h) := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> (try simp_all)
  obtain ⟨h1, h2, h3⟩ := hn; subst h1 h2 h3; rfl

theorem inv_RF {k h : Nat} (hn : next A scr nt t s v = .RF k h) :
    s = .QZ k h true ∨ ∃ u, s = .RS k h u ∧ v = h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> (try simp_all)

theorem inv_RS {k h u : Nat} (hn : next A scr nt t s v = .RS k h u) :
    (u = 0 ∧ s = .RF k h) ∨ (1 ≤ u ∧ u < nt ∧ s = .RS k h (u - 1) ∧ v ≠ h) := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> (try simp_all) <;> omega

theorem inv_RD {k h : Nat} (hn : next A scr nt t s v = .RD k h) :
    ∃ u, s = .RS k h u ∧ v ≠ h ∧ nt ≤ u + 1 := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all <;> omega

theorem inv_PH {k a : Nat} (hn : next A scr nt t s v = .PH k a) :
    (s = .PA k ∧ alloc A v = some a) ∨ ∃ h, s = .PC k a h ∧ v ≠ h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_PW {k a h : Nat} (hn : next A scr nt t s v = .PW k a h) : s = .PH k a ∧ v = h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

theorem inv_PC {k a h : Nat} (hn : next A scr nt t s v = .PC k a h) : s = .PW k a h := by
  cases s <;> simp only [next] at hn <;> (repeat' split at hn) <;> simp_all [begin] <;>
    (repeat' split at hn) <;> simp_all

end Ctl

end Storage.TreiberHP

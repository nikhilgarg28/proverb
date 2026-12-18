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
      (List.range (X.N * B X)).filter
        (fun m => decide (collects X A scr val rf e m ∧ m ∉ srcMain X rf e))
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
  rf_lt : ∀ e w, rf e = some w → w < X.N
  mo_asym : ∀ a b, mo a b → ¬ mo b a
  mo_trans : ∀ a b c, mo a b → mo b c → mo a c
  mo_dom : ∀ a b, mo a b → AW X A scr val a ∧ AW X A scr val b ∧
    cellAt X A scr val a = cellAt X A scr val b
  mo_total : ∀ a b, AW X A scr val a → AW X A scr val b →
    cellAt X A scr val a = cellAt X A scr val b → a ≠ b → mo a b ∨ mo b a
  mo_po : ∀ a b, AW X A scr val a → AW X A scr val b →
    cellAt X A scr val a = cellAt X A scr val b → X.po a b → mo a b
  fences : SCFences X rf mo sc (fun f => isFence (stAt X A scr val f) = true)
  /-- Read coherence (RC11's `hb ; fr` irreflexive): a load does not read a
      store that is overwritten, in modification order, by a store that
      happens before the load. -/
  coh : ∀ r w w', r < X.N → rf r = some w → mo w w' → X.hb w' r → False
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
      obtain ⟨_, _, _, _, hb, _⟩ := (of_decide_eq_true this).1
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

/-! ### Initial stores and RMW chains -/

section Chain
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem ctl_I0 {t j : Nat} (h : ctl X A scr val t j = .I0) : t = 0 ∧ j = 0 := by
  cases j with
  | zero =>
    simp only [ctl, start] at h
    split at h
    · rename_i ht; exact ⟨ht, rfl⟩
    · rcases begin_cases (scr := scr) t 0 with h' | h' | h' <;> rw [h'] at h <;> cases h
  | succ j => simp only [ctl] at h; exact absurd h next_ne_I0

theorem ctl_IL {t j : Nat} (h : ctl X A scr val t j = .IL) : t = 0 ∧ j = 1 := by
  cases j with
  | zero =>
    simp only [ctl, start] at h
    split at h
    · cases h
    · rcases begin_cases (scr := scr) t 0 with h' | h' | h' <;> rw [h'] at h <;> cases h
  | succ j =>
    simp only [ctl] at h
    have := ctl_I0 (inv_IL h)
    exact ⟨this.1, by rw [this.2]⟩

/-- The cell of each state. -/
theorem cell_head {e : Nat} (h : stAt X A scr val e = .I0 ∨ (∃ k a h', stAt X A scr val e = .PC k a h') ∨
    (∃ k h' n, stAt X A scr val e = .QX k h' n) ∨ (∃ k a, stAt X A scr val e = .PH k a) ∨
    (∃ k, stAt X A scr val e = .QH k) ∨ (∃ k h', stAt X A scr val e = .QV k h')) :
    cellAt X A scr val e = some (0, 0) := by
  unfold cellAt
  rcases h with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem cell_L {e : Nat} (h : stAt X A scr val e = .IL ∨ (∃ k, stAt X A scr val e = .PA k) ∨
    (∃ k h', stAt X A scr val e = .RD k h')) :
    cellAt X A scr val e = some (0, 1) := by
  unfold cellAt
  rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem cell_hp {e : Nat} (h : (∃ k h', stAt X A scr val e = .QC k h') ∨
    (∃ k h' ok, stAt X A scr val e = .QZ k h' ok)) :
    cellAt X A scr val e = some (0, 2 + X.th e) := by
  unfold cellAt
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl

/-- A write of `head` or `L` is the initial store or an RMW. -/
theorem write_kind {e : Nat} (hw : isWr (stAt X A scr val e) (val e) = true)
    (hc : cellAt X A scr val e = some (0, 0) ∨ cellAt X A scr val e = some (0, 1)) :
    stAt X A scr val e = .I0 ∨ stAt X A scr val e = .IL ∨ isRd (stAt X A scr val e) = true := by
  unfold cellAt at hc
  cases hs : stAt X A scr val e <;> rw [hs] at hw hc <;> simp_all [isWr, isRd, accOf, hpA] <;> omega

variable (G : TG X A scr val rf mo sc pl)
include G

theorem init_eq {i i' : Nat} (hi : i < X.N) (hi' : i' < X.N)
    (h : (stAt X A scr val i = .I0 ∧ stAt X A scr val i' = .I0) ∨
      (stAt X A scr val i = .IL ∧ stAt X A scr val i' = .IL)) : i = i' := by
  have hX := G.hX
  have e1 := hX.id_th i hi; have e2 := hX.id_th i' hi'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := ctl_I0 h1; have b := ctl_I0 h2
    rw [← e1, ← e2, a.1, a.2, b.1, b.2]
  · have a := ctl_IL h1; have b := ctl_IL h2
    rw [← e1, ← e2, a.1, a.2, b.1, b.2]

/-- Nothing comes before an initial store in modification order. -/
theorem init_min : ∀ n a i, X.rank a = n → i < X.N →
    (stAt X A scr val i = .I0 ∨ stAt X A scr val i = .IL) → ¬ mo a i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a i hn hi hI hm
  obtain ⟨⟨aN, aw⟩, _, hc⟩ := G.mo_dom a i hm
  have ci : cellAt X A scr val i = some (0, 0) ∨ cellAt X A scr val i = some (0, 1) := by
    rcases hI with h | h
    · exact Or.inl (cell_head (Or.inl h))
    · exact Or.inr (cell_L (Or.inl h))
  rw [← hc] at ci
  rcases write_kind aw ci with ha | ha | ha
  · -- `a` is the initial store of `head`, so it is `i`
    have : stAt X A scr val i = .I0 := by
      rcases hI with h | h
      · exact h
      · have := cell_L (X := X) (A := A) (scr := scr) (val := val) (Or.inl h)
        rw [← hc, cell_head (Or.inl ha)] at this; cases this
    have := init_eq G aN hi (Or.inl ⟨ha, this⟩)
    subst this; exact G.mo_asym _ _ hm hm
  · have : stAt X A scr val i = .IL := by
      rcases hI with h | h
      · have := cell_head (X := X) (A := A) (scr := scr) (val := val) (Or.inl h)
        rw [← hc, cell_L (Or.inl ha)] at this; cases this
      · exact h
    have := init_eq G aN hi (Or.inr ⟨ha, this⟩)
    subst this; exact G.mo_asym _ _ hm hm
  · obtain ⟨w, hw, hwa, _⟩ := G.rmw a aN ha aw
    have wlt : X.rank w < X.rank a := G.hX.rank_sw _ _ (G.sw a w aN hw)
    exact ih _ (by omega) w i rfl hi hI (G.mo_trans _ _ _ hwa hm)

/-- An RMW of `head` or `L` happens after every write before it in
    modification order (each RMW reads the one just before it). -/
theorem rmw_hb : ∀ n b, X.rank b = n → b < X.N → isRd (stAt X A scr val b) = true →
    isWr (stAt X A scr val b) (val b) = true → ∀ a, mo a b → X.hb a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro b hn bN br bw a hab
  obtain ⟨w, hw, hwb, himm⟩ := G.rmw b bN br bw
  have hs : X.hb w b := src_hb G bN br hw
  by_cases haw : a = w
  · subst haw; exact hs
  obtain ⟨⟨aN, aW⟩, _, hc1⟩ := G.mo_dom a b hab
  obtain ⟨⟨wN, wW⟩, _, hc2⟩ := G.mo_dom w b hwb
  rcases G.mo_total a w ⟨aN, aW⟩ ⟨wN, wW⟩ (hc1.trans hc2.symm) haw with h | h
  · -- `w` is an RMW too, or the initial store (impossible: `a` is before it)
    have cw : cellAt X A scr val w = some (0, 0) ∨ cellAt X A scr val w = some (0, 1) := by
      have cb : cellAt X A scr val b = some (0, 0) ∨ cellAt X A scr val b = some (0, 1) := by
        unfold cellAt
        cases hsb : stAt X A scr val b <;> rw [hsb] at br bw <;>
          simp_all [isWr, isRd, accOf, LA, headA]
      rw [hc2]; exact cb
    rcases write_kind wW cw with hi | hi | hi
    · exact absurd h (init_min G _ a w rfl wN (Or.inl hi))
    · exact absurd h (init_min G _ a w rfl wN (Or.inr hi))
    · have wlt : X.rank w < X.rank b := rank_hb G.hX hs
      exact Relation.TransGen.trans (ih _ (by omega) w rfl wN hi wW a h) hs
  · exact absurd ⟨h, hab⟩ (himm a)

end Chain

/-! ### The flow is well-formed -/

section WF
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

/-- How an event may withdraw a message: as the RMW reading its source's
    main message, as the validating load taking its own keyed message, or
    as the free collecting it. -/
theorem wd_cases {e m : Nat} (hm : m ∈ wdOf X A scr val rf e) :
    (isRd (stAt X A scr val e) = true ∧ isWr (stAt X A scr val e) (val e) = true ∧
      (∃ k h', stAt X A scr val e = .PA k ∨ stAt X A scr val e = .RD k h' ∨
        (∃ a, stAt X A scr val e = .PC k a h') ∨ (∃ n, stAt X A scr val e = .QX k h' n)) ∧
      ∃ w, rf e = some w ∧ m = mainM X w) ∨
    (qvOk X A scr val e ∧ ∃ w, rf e = some w ∧ m = keyM X w e) ∨
    collects X A scr val rf e m := by
  have sm : ∀ (P : Prop), P → m ∈ srcMain X rf e → P ∧ ∃ w, rf e = some w ∧ m = mainM X w := by
    intro P hP h
    unfold srcMain at h
    split at h
    · rename_i w hw; exact ⟨hP, w, hw, List.mem_singleton.mp h⟩
    · simp at h
  unfold wdOf at hm
  split at hm
  · rename_i k hs
    left
    obtain ⟨_, w, hw, hmw⟩ := sm True trivial hm
    exact ⟨by rw [hs]; rfl, by rw [hs]; rfl, ⟨k, 0, Or.inl hs⟩, w, hw, hmw⟩
  · rename_i k a h hs
    split at hm
    · rename_i hv
      left
      obtain ⟨_, w, hw, hmw⟩ := sm True trivial hm
      exact ⟨by rw [hs]; rfl, by rw [hs]; simp [isWr, hv], ⟨k, h, Or.inr (Or.inr (Or.inl ⟨a, hs⟩))⟩,
        w, hw, hmw⟩
    · simp at hm
  · rename_i k h n hs
    split at hm
    · rename_i hv
      left
      obtain ⟨_, w, hw, hmw⟩ := sm True trivial hm
      exact ⟨by rw [hs]; rfl, by rw [hs]; simp [isWr, hv], ⟨k, h, Or.inr (Or.inr (Or.inr ⟨n, hs⟩))⟩,
        w, hw, hmw⟩
    · simp at hm
  · rename_i k h hs
    split at hm
    · rename_i hv
      split at hm
      · rename_i w hw
        right; left
        exact ⟨⟨k, h, hs, hv⟩, w, hw, List.mem_singleton.mp hm⟩
      · simp at hm
    · simp at hm
  · rename_i k h hs
    rcases List.mem_append.mp hm with hm | hm
    · left
      obtain ⟨_, w, hw, hmw⟩ := sm True trivial hm
      exact ⟨by rw [hs]; rfl, by rw [hs]; rfl, ⟨k, h, Or.inr (Or.inl hs)⟩, w, hw, hmw⟩
    · right; right
      exact (of_decide_eq_true (List.mem_filter.mp hm).2).1
  · simp at hm

theorem fragOf_unique {x x' m : Nat} (h : fragOf X A scr val x m) (h' : fragOf X A scr val x' m) :
    x = x' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, k, ok, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', k', ok', h2'⟩
  · rw [h2] at h2'; cases h2'; rfl
  · omega
  · omega
  · rw [h2] at h2'; cases h2'; rfl

variable (G : TG X A scr val rf mo sc pl)
include G

/-- Two frees of one address are ordered by happens-before. -/
theorem coll_ordered {x c c' : Nat} (hc : c < X.N) (hc' : c' < X.N)
    (h1 : isColl X A scr val x c) (h2 : isColl X A scr val x c') (hne : c ≠ c') :
    X.hb c c' ∨ X.hb c' c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h2
  have w1 : AW X A scr val c := ⟨hc, by rw [hk]; rfl⟩
  have w2 : AW X A scr val c' := ⟨hc', by rw [hk']; rfl⟩
  have cc : cellAt X A scr val c = cellAt X A scr val c' := by
    rw [cell_L (Or.inr (Or.inr ⟨_, _, hk⟩)), cell_L (Or.inr (Or.inr ⟨_, _, hk'⟩))]
  rcases G.mo_total c c' w1 w2 cc hne with h | h
  · exact Or.inl (rmw_hb G _ c' rfl hc' (by rw [hk']; rfl) (by rw [hk']; rfl) c h)
  · exact Or.inr (rmw_hb G _ c rfl hc (by rw [hk]; rfl) (by rw [hk]; rfl) c' h)

/-- An RMW's source is a write of the same cell. -/
theorem src_cell {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hw : rf e = some w) : w < X.N ∧ cellAt X A scr val w = cellAt X A scr val e ∧
      isWr (stAt X A scr val w) (val w) = true ∧ val e = wvOf A (stAt X A scr val w) (val w) := by
  rcases G.rd e he hr with ⟨h0, _⟩ | ⟨w', hw', w'N, ww, hc, hv⟩
  · rw [hw] at h0; cases h0
  · rw [hw] at hw'; cases hw'; exact ⟨w'N, hc, ww, hv⟩

/-- Each message is withdrawn at most once. -/
theorem wd_once {e e' m : Nat} (he : e < X.N) (he' : e' < X.N)
    (h1 : m ∈ wdOf X A scr val rf e) (h2 : m ∈ wdOf X A scr val rf e') : e = e' := by
  refine Classical.byContradiction fun hne => ?_
  -- an RMW's source is `head` or `L`, never a hazard slot
  have notQZ : ∀ e w k x ok, e < X.N → isRd (stAt X A scr val e) = true →
      (∃ k h', stAt X A scr val e = .PA k ∨ stAt X A scr val e = .RD k h' ∨
        (∃ a, stAt X A scr val e = .PC k a h') ∨ (∃ n, stAt X A scr val e = .QX k h' n)) →
      rf e = some w → stAt X A scr val w ≠ .QZ k x ok := by
    intro e w k x ok he hr hk hw hq
    obtain ⟨_, hc, _⟩ := src_cell G he hr hw
    rw [cell_hp (Or.inr ⟨_, _, _, hq⟩)] at hc
    obtain ⟨k', h', hk⟩ := hk
    rcases hk with hk | hk | ⟨_, hk⟩ | ⟨_, hk⟩
    · rw [cell_L (Or.inr (Or.inl ⟨_, hk⟩))] at hc; simp at hc; omega
    · rw [cell_L (Or.inr (Or.inr ⟨_, _, hk⟩))] at hc; simp at hc; omega
    · rw [cell_head (Or.inr (Or.inl ⟨_, _, _, hk⟩))] at hc; simp at hc
    · rw [cell_head (Or.inr (Or.inr (Or.inl ⟨_, _, _, hk⟩)))] at hc; simp at hc
  -- a collected message is not an RMW's source main message
  have notColl : ∀ e e' w, e < X.N → isRd (stAt X A scr val e) = true →
      (∃ k h', stAt X A scr val e = .PA k ∨ stAt X A scr val e = .RD k h' ∨
        (∃ a, stAt X A scr val e = .PC k a h') ∨ (∃ n, stAt X A scr val e = .QX k h' n)) →
      rf e = some w → ¬ collects X A scr val rf e' (mainM X w) := by
    intro e e' w he hr hk hw hc
    obtain ⟨_, x, _, hf, _⟩ := hc
    rcases hf with ⟨h1, _⟩ | ⟨_, k, ok, hq⟩
    · rw [main_mod] at h1; omega
    · rw [main_div] at hq; exact notQZ e w k x ok he hr hk hw hq
  rcases wd_cases h1 with ⟨r1, w1, k1, s1, hs1, hm1⟩ | ⟨q1, s1, hs1, hm1⟩ | c1 <;>
  rcases wd_cases h2 with ⟨r2, w2, k2, s2, hs2, hm2⟩ | ⟨q2, s2, hs2, hm2⟩ | c2
  · -- two RMWs reading one write
    rw [hm1] at hm2
    have := main_div X s1; rw [hm2, main_div] at this; subst this
    obtain ⟨_, c1, _⟩ := src_cell G he r1 hs1
    obtain ⟨_, c2, _⟩ := src_cell G he' r2 hs2
    obtain ⟨v1, hv1, mo1, imm1⟩ := G.rmw e he r1 w1
    obtain ⟨v2, hv2, mo2, imm2⟩ := G.rmw e' he' r2 w2
    rw [hs1] at hv1; cases hv1; rw [hs2] at hv2; cases hv2
    rcases G.mo_total e e' ⟨he, w1⟩ ⟨he', w2⟩ (c1.symm.trans c2) hne with h | h
    · exact imm2 e ⟨mo1, h⟩
    · exact imm1 e' ⟨mo2, h⟩
  · rw [hm1] at hm2
    have := main_mod X s1; rw [hm2, key_mod _ he'] at this; omega
  · rw [hm1] at c2; exact notColl e e' s1 he r1 k1 hs1 c2
  · rw [hm1] at hm2
    have := main_mod X s2; rw [← hm2, key_mod _ he] at this; omega
  · rw [hm1] at hm2
    have := key_mod (X := X) s1 he; rw [hm2, key_mod _ he'] at this; exact hne this.symm
  · obtain ⟨_, _, _, _, _, nt, _⟩ := c2
    apply nt
    rw [hm1]
    refine ⟨by rw [key_mod _ he]; exact he, by rw [key_mod _ he]; exact q1, ?_⟩
    rw [key_mod _ he, key_div _ he]; exact hs1
  · rw [hm2] at c1; exact notColl e' e s2 he' r2 k2 hs2 c1
  · obtain ⟨_, _, _, _, _, nt, _⟩ := c1
    apply nt
    rw [hm2]
    refine ⟨by rw [key_mod _ he']; exact he', by rw [key_mod _ he']; exact q2, ?_⟩
    rw [key_mod _ he', key_div _ he']; exact hs2
  · obtain ⟨k, x, hk, hf, hb, _, nx⟩ := c1
    obtain ⟨k', x', hk', hf', hb', _, nx'⟩ := c2
    have := fragOf_unique hf hf'; subst this
    rcases coll_ordered G he he' ⟨k, hk⟩ ⟨k', hk'⟩ hne with h | h
    · exact nx' ⟨e, ⟨k, hk⟩, h, hb⟩
    · exact nx ⟨e', ⟨k', hk'⟩, h, hb'⟩

end WF

section WF2
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem big_append' {α : Type} (l1 l2 : List α) (g : α → St) :
    big (l1 ++ l2) g = join (big l1 g) (big l2 g) := by
  induction l1 with
  | nil => simp [big_nil, Charter.unit_left]
  | cons a l ih => simp only [List.cons_append, big_cons, ih, Charter.assoc]

theorem init_slot (n : Nat) (b w r : Nat) :
    (big (List.range n) (initOf A)) b w r = if 0 < n ∧ 1 ≤ b ∧ b ≤ A then U.one none else U.none := by
  induction n with
  | zero => simp [big_slot]
  | succ n ih =>
    rw [List.range_succ, big_append', join_apply, ih]
    simp only [big_cons, big_nil, Charter.unit, initOf]
    by_cases hn : n = 0
    · subst hn; simp
    · have : 0 < n := by omega
      simp [hn, this]

theorem init_valid (n : Nat) : valid (big (List.range n) (initOf A)) := by
  intro b
  refine ⟨fun w r => ?_, fun w r w' r' v v' h1 h2 => ?_⟩
  · rw [init_slot]; split <;> simp
  · rw [init_slot] at h1 h2
    split at h1
    · rename_i hc
      simp only [hc, and_self, ite_true, U.one.injEq] at h1 h2
      rw [← h1, ← h2]
    · cases h1

theorem wd_nodup' (e : Nat) : (wdOf X A scr val rf e).Nodup := by
  have s1 : (srcMain X rf e).Nodup := by
    unfold srcMain; split <;> simp
  unfold wdOf
  split
  · exact s1
  · split
    · exact s1
    · simp
  · split
    · exact s1
    · simp
  · split
    · split <;> simp
    · simp
  · refine List.nodup_append.mpr ⟨s1, (List.nodup_range).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (of_decide_eq_true (List.mem_filter.mp hb).2).2 ha
  · simp

variable (G : TG X A scr val rf mo sc pl)
include G

theorem wd_lt {e m : Nat} (he : e < X.N) (hm : m ∈ wdOf X A scr val rf e) : m < X.N * B X := by
  rcases wd_cases hm with ⟨r1, _, _, w, hw, hm1⟩ | ⟨q, w, hw, hm1⟩ | c
  · subst hm1; exact main_lt (src_cell G he r1 hw).1
  · subst hm1
    obtain ⟨k, h, hs, _⟩ := q
    exact key_lt (src_cell G he (by rw [hs]; rfl) hw).1 he
  · obtain ⟨k, _, hk, _⟩ := c
    unfold wdOf at hm; rw [hk] at hm
    rcases List.mem_append.mp hm with h | h
    · unfold srcMain at h; split at h
      · rename_i w hw
        rw [List.mem_singleton.mp h]; exact main_lt (src_cell G he (by rw [hk]; rfl) hw).1
      · simp at h
    · exact List.mem_range.mp (List.mem_filter.mp h).1

theorem flow_wf : (flow X A scr val rf).wf X where
  wd_nodup e := wd_nodup' e
  wd_lt e m he hm := wd_lt G he hm
  wd_hb e m he hm := wd_hb G he hm
  wd_once e e' m he he' h1 h2 := wd_once G he he' h1 h2
  pers_idem a := Charter.unit _
  pers_core a := Charter.unit_left _
  cp_lt _ _ _ h := by simp [flow] at h
  cp_hb _ _ _ h := by simp [flow] at h
  init_valid := init_valid X.nt

end WF2

/-! ### Permissions, records, and the invariants -/

/-- What a Stake permits: an atomic word of block 0 always; a plain write
    of node `a`'s cell needs every key of `a`, a plain read one key. -/
def tperm (x : St) (a : Access) : Prop :=
  (a.atomic = true ∧ a.blk = 0 ∧ a.size = 1) ∨
  (a.atomic = false ∧ 1 ≤ a.blk ∧ a.size = 1 ∧ a.off = 0 ∧
    (a.write = true → Whole x a.blk) ∧ (a.write = false → ∃ w r, x a.blk w r ≠ U.none))

theorem tperm_sep (x y : St) (a b : Access) (h : valid (join x y)) (pa : tperm x a) (pb : tperm y b) :
    ¬ conflict a b := by
  rintro ⟨⟨hblk, k, k1, k2, k3, k4⟩, hw, hna⟩
  rcases pa with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ <;>
  rcases pb with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4, b5, b6⟩
  · exact hna ⟨a1, b1, hblk, by omega, by omega⟩
  · omega
  · omega
  · have ux : ∃ w r, x a.blk w r ≠ U.none := by
      by_cases haw : a.write = true
      · exact ⟨0, 0, a5 haw 0 0⟩
      · exact a6 (by simpa using haw)
    have uy : ∃ w r, y b.blk w r ≠ U.none := by
      by_cases hbw : b.write = true
      · exact ⟨0, 0, b5 hbw 0 0⟩
      · exact b6 (by simpa using hbw)
    rcases hw with hw | hw
    · obtain ⟨w, r, hu⟩ := uy
      exact whole_excl h (a5 hw) (w := w) (r := r) (by rw [hblk]; exact hu)
    · obtain ⟨w, r, hu⟩ := ux
      rw [Charter.comm] at h
      exact whole_excl h (b5 hw) (w := w) (r := r) (by rw [← hblk]; exact hu)

def P : Perm St := ⟨tperm, tperm_sep⟩

section Inv
variable (X : Exec) (A : Nat) (scr : Nat → Nat → Option Bool) (val : Nat → Nat)
  (rf : Nat → Option Nat)

def Emp (x : St) : Prop := ∀ b w r, x b w r = U.none
def Only (x : St) (a : Nat) : Prop := ∀ b w r, b ≠ a → x b w r = U.none
/-- Exactly one unit, at `(a, w0, r0)`, recording some value. -/
def Unit1 (x : St) (a w0 r0 : Nat) : Prop :=
  (∃ v, x a w0 r0 = U.one (some v)) ∧ ∀ b w r, ¬ (b = a ∧ w = w0 ∧ r = r0) → x b w r = U.none
def Vals (x : St) (a : Nat) (v : Option Nat) : Prop := ∀ w r u, x a w r = U.one u → u = v
/-- `x` holds the never-lent key of `a`: it owns the node. -/
def Owns (x : St) (a : Nat) : Prop := x a X.N 0 ≠ U.none

/-- The head message of a write `w` of value `v`: the pools of a duplicate-
    free list of nodes starting at `v`, each recording the next one, each
    holding every key not lent by a write before `w` (nor by `w` itself, for
    the top node). -/
def HeadOK (v : Nat) (d : St) (w : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ l.getD 0 0 = v ∧ (∀ b, b ∉ l → ∀ w' r, d b w' r = U.none) ∧
    ∀ i (hi : i < l.length), 1 ≤ l[i] ∧ l[i] ≤ A ∧ Vals d l[i] (some (l.getD (i + 1) 0)) ∧
      ∀ w' r, ¬ X.hb w' w → ¬ (w' = w ∧ i = 0 ∧ r < X.N) → d l[i] w' r ≠ U.none

/-- The allocator's message for mask `m`: every free node, whole. -/
def LOK (m : Nat) (d : St) : Prop :=
  ∀ b, (1 ≤ b ∧ b ≤ A ∧ m.testBit b = false → Whole d b) ∧
    (¬ (1 ≤ b ∧ b ≤ A ∧ m.testBit b = false) → ∀ w r, d b w r = U.none)

/-- What a thread holds in each state, at position `j` of thread `t`. -/
def HI (s : Ctl) (t j : Nat) (x : St) : Prop :=
  match s with
  | .I0 | .IL => ∀ b w r, x b w r = if 1 ≤ b ∧ b ≤ A then U.one none else U.none
  | .done | .PA _ | .QH _ | .QC _ _ | .QF _ _ | .QV _ _ => Emp x
  | .PH _ a | .PW _ a _ => 1 ≤ a ∧ a ≤ A ∧ Whole x a ∧ Only x a
  | .PC _ a h => 1 ≤ a ∧ a ≤ A ∧ Whole x a ∧ Only x a ∧ Vals x a (some h)
  | .QN _ h => 1 ≤ h ∧ h ≤ A ∧ Unit1 x h (src rf (X.id t (j - 1))) (X.id t (j - 1))
  | .QX _ h n => 1 ≤ h ∧ h ≤ A ∧ Unit1 x h (src rf (X.id t (j - 2))) (X.id t (j - 2)) ∧
      Vals x h (some n)
  | .QZ _ h ok => 1 ≤ h ∧ h ≤ A ∧
      (∃ v, x h (src rf (X.id t (j - 3))) (X.id t (j - 3)) = U.one (some v)) ∧
      (if ok then Only x h ∧ Owns X x h else Unit1 x h (src rf (X.id t (j - 3))) (X.id t (j - 3)))
  | .RF _ h | .RS _ h _ | .RD _ h => 1 ≤ h ∧ h ≤ A ∧ Only x h ∧ Owns X x h

def HInv (t j : Nat) (x : St) : Prop := HI X A rf (ctl X A scr val t j) t j x

/-- What each message carries. -/
def MI (m : Nat) (d : St) : Prop :=
  let w := m / B X
  let s := stAt X A scr val w
  if m % B X = X.N then
    match s with
    | .I0 => HeadOK X A 0 d w
    | .PC _ a h => if val w = h then HeadOK X A a d w else Emp d
    | .QX _ h n => if val w = h then HeadOK X A n d w else Emp d
    | .IL | .PA _ | .RD _ _ => LOK A (wvOf A s (val w)) d
    | .QZ _ h _ => 1 ≤ h ∧ h ≤ A ∧ Unit1 d h (src rf (qvOf X w)) (qvOf X w)
    | _ => Emp d
  else
    match lendOf s (val w) with
    | some x => 1 ≤ x ∧ x ≤ A ∧ Unit1 d x w (m % B X)
    | none => Emp d

end Inv

/-! ### Generic step facts -/

section Generic
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

/-- The value each event's plain write stores. -/
def wvP (X : Exec) (A : Nat) (scr : Nat → Nat → Option Bool) (val : Nat → Nat) (e : Nat) : Nat :=
  pwOf (stAt X A scr val e)

/-- An event is good: justified, and what it leaves behind satisfies the
    invariants. -/
def Good (X : Exec) (A : Nat) (scr : Nat → Nat → Option Bool) (val : Nat → Nat)
    (rf : Nat → Option Nat) (e : Nat) : Prop :=
  Flow.good X P (flow X A scr val rf) rec (wvP X A scr val) e ∧
  HInv X A scr val rf (X.th e) (X.ix e + 1) ((flow X A scr val rf).post e) ∧
  ∀ j, j < B X → MI X A scr val rf (e * B X + j) ((flow X A scr val rf).dep (e * B X + j))

theorem post_eq {e : Nat} (hs : isPW (stAt X A scr val e) = false) :
    (flow X A scr val rf).post e = restrict (inp X A scr val rf e) (keep X A scr val rf e) := by
  show postOf X A scr val rf e _ = _
  unfold postOf
  split
  · rename_i h; rw [h] at hs; cases hs
  all_goals rfl

theorem dep_eq (m : Nat) :
    (flow X A scr val rf).dep m = restrict (inp X A scr val rf (m / B X)) (depSet X A scr val rf m) := rfl

theorem plain_isPW {e : Nat} {k : Nat × Nat} (G : TG X A scr val rf mo sc pl) (he : e < X.N)
    (h : plainWrite X e k) : ∃ kk a hh, stAt X A scr val e = .PW kk a hh ∧ k = (a, 0) := by
  obtain ⟨ac, hac, hw, hat, hk⟩ := h
  rw [G.acc e he] at hac
  cases hs : stAt X A scr val e <;> rw [hs] at hac <;> simp [accOf, headA, LA, hpA, nextA] at hac <;>
    subst hac <;> simp_all [cellOf] <;> exact ⟨_, _, ⟨rfl, rfl⟩, hk.symm⟩

/-- An event that is not a plain write is justified as soon as its Stake
    permits its access. -/
theorem good_of {e : Nat} (G : TG X A scr val rf mo sc pl) (he : e < X.N)
    (hs : isPW (stAt X A scr val e) = false)
    (hperm : ∀ a, X.acc e = some a → tperm (Flow.pre X (flow X A scr val rf) e) a) :
    Flow.good X P (flow X A scr val rf) rec (wvP X A scr val) e := by
  have eq : Flow.outS (flow X A scr val rf) e = Flow.inS X (flow X A scr val rf) e := by
    rw [outS_eq he hs, inS_eq G he]
  refine ⟨fun f hf => ?_, ⟨fun k hk => ?_, fun k _ f u _ hr => ?_⟩, hperm⟩
  · show valid (join (Flow.outS _ e) f); rw [eq]; exact hf
  · obtain ⟨_, _, _, h1, _⟩ := plain_isPW G he hk
    rw [h1] at hs; cases hs
  · rw [eq] at hr; exact hr

/-- A plain write of a node held whole is justified. -/
theorem good_PW {e : Nat} (G : TG X A scr val rf mo sc pl) (he : e < X.N) {k a h : Nat}
    (hs : stAt X A scr val e = .PW k a h) (ha : 1 ≤ a)
    (hw : Whole (Flow.pre X (flow X A scr val rf) e) a) :
    Flow.good X P (flow X A scr val rf) rec (wvP X A scr val) e := by
  have hwd : wdOf X A scr val rf e = [] := by unfold wdOf; rw [hs]
  have hin : Flow.inS X (flow X A scr val rf) e = Flow.pre X (flow X A scr val rf) e := by
    rw [inS_eq G he, inp_eq G he, hwd, big_nil, Charter.unit]
  have hout : Flow.outS (flow X A scr val rf) e =
      setval (Flow.pre X (flow X A scr val rf) e) a (some h) := by
    rw [outS_PW he hs, ← inS_eq G he, hin]
  refine ⟨fun f hf => ?_, ⟨fun k' hk f u hv hr => ?_, fun k' hk f u hv hr => ?_⟩, ?_⟩
  · have : Flow.inS X (flow X A scr val rf) e = _ := hin
    unfold Flow.inS at this; rw [this] at hf
    have := setval_valid hw (some h) hf
    unfold Flow.outS at hout; rw [hout]; exact this
  · obtain ⟨_, a', _, h1, hk'⟩ := plain_isPW G he hk
    rw [hs] at h1; cases h1
    subst hk'
    rw [hout] at hv hr
    unfold Lend.rec at hr; simp only [ite_true] at hr
    obtain ⟨w, r, hu⟩ := recv_some hr
    have fa : f a w r = U.none := Classical.byContradiction fun hne =>
      disjoint hv (by simp only [setval, ite_true]; have := hw w r
                      cases hp : (Flow.pre X (flow X A scr val rf) e) a w r <;> simp_all) hne
    simp only [join_apply, fa, U.join_none, setval, ite_true] at hu
    cases hp : (Flow.pre X (flow X A scr val rf) e) a w r <;> rw [hp] at hu <;> simp at hu
    · cases hu; simp [wvP, hs, pwOf]
  · rw [hout] at hr; rw [hin]
    have hne : k'.1 ≠ a ∨ k'.2 ≠ 0 := by
      by_cases h1 : k'.1 = a
      · by_cases h2 : k'.2 = 0
        · exact absurd ⟨nextA a true, by rw [G.acc e he, hs]; rfl, rfl, rfl, by
            simp only [cellOf, nextA]; exact Prod.ext h1.symm h2.symm⟩ hk
        · exact Or.inr h2
      · exact Or.inl h1
    unfold Lend.rec at hr ⊢
    split at hr
    · rename_i h0
      have : k'.1 ≠ a := by rcases hne with h | h; exact h; exact absurd h0 h
      simp only [h0, ite_true]
      have eq : (join (setval (Flow.pre X (flow X A scr val rf) e) a (some h)) f) k'.1 =
          (join (Flow.pre X (flow X A scr val rf) e) f) k'.1 := by
        funext w r; simp [setval, this]
      rw [eq] at hr; exact hr
    · cases hr
  · intro ac hac
    rw [G.acc e he, hs] at hac; cases hac
    right
    exact ⟨rfl, ha, rfl, rfl, fun _ => hw, fun h' => by cases h'⟩

end Generic

/-! ### Steps that keep everything -/

section Keep
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem ctl_next (G : TG X A scr val rf mo sc pl) {e : Nat} (he : e < X.N) :
    ctl X A scr val (X.th e) (X.ix e + 1) =
      next A scr X.nt (X.th e) (stAt X A scr val e) (val e) := by
  simp only [ctl, stAt, G.hX.id_th e he]

theorem inp_nowd (G : TG X A scr val rf mo sc pl) {e : Nat} (he : e < X.N)
    (h : wdOf X A scr val rf e = []) :
    inp X A scr val rf e = Flow.pre X (flow X A scr val rf) e := by
  rw [inp_eq G he, h, big_nil, Charter.unit]

theorem MI_eq {e j : Nat} (hj : j < B X) (d : St) :
    MI X A scr val rf (e * B X + j) d =
      if j = X.N then
        (match stAt X A scr val e with
        | .I0 => HeadOK X A 0 d e
        | .PC _ a h => if val e = h then HeadOK X A a d e else Emp d
        | .QX _ h n => if val e = h then HeadOK X A n d e else Emp d
        | .IL | .PA _ | .RD _ _ => LOK A (wvOf A (stAt X A scr val e) (val e)) d
        | .QZ _ h _ => 1 ≤ h ∧ h ≤ A ∧ Unit1 d h (src rf (qvOf X e)) (qvOf X e)
        | _ => Emp d)
      else
        (match lendOf (stAt X A scr val e) (val e) with
        | some x => 1 ≤ x ∧ x ≤ A ∧ Unit1 d x e j
        | none => Emp d) := by
  simp only [MI, div_B hj, mod_B hj]

theorem dep_slot {e j : Nat} (hj : j < B X) (b w r : Nat) :
    (flow X A scr val rf).dep (e * B X + j) b w r =
      if (if j = X.N then ¬ keep X A scr val rf e b w r ∧ ¬ lend X A scr val rf e b w r
          else lend X A scr val rf e b w r ∧ r = j)
      then inp X A scr val rf e b w r else U.none := by
  rw [dep_eq, restrict_apply, div_B hj]
  simp only [depSet, div_B hj, mod_B hj]
  split <;> rfl

theorem dep_main {e : Nat} (b w r : Nat) :
    (flow X A scr val rf).dep (e * B X + X.N) b w r =
      if ¬ keep X A scr val rf e b w r ∧ ¬ lend X A scr val rf e b w r
      then inp X A scr val rf e b w r else U.none := by
  rw [dep_slot (Nat.lt_succ_self _)]; simp only [ite_true]

theorem dep_key {e j : Nat} (hj : j < X.N) (b w r : Nat) :
    (flow X A scr val rf).dep (e * B X + j) b w r =
      if lend X A scr val rf e b w r ∧ r = j
      then inp X A scr val rf e b w r else U.none := by
  rw [dep_slot (Nat.lt_succ_of_lt hj)]; simp only [Nat.ne_of_lt hj, ite_false]

/-- A step that keeps everything deposits nothing. -/
theorem dep_keepall {e : Nat} (hk : ∀ b w r, keep X A scr val rf e b w r) {j : Nat} (hj : j < B X) :
    Emp ((flow X A scr val rf).dep (e * B X + j)) := by
  intro b w r
  rw [dep_slot hj]
  have hl : ¬ lend X A scr val rf e b w r := fun h => h.2.2.2 (hk b w r)
  by_cases hN : j = X.N
  · simp [hN, hk b w r]
  · simp [hN, hl]

theorem post_keepall {e : Nat} (hs : isPW (stAt X A scr val e) = false)
    (hk : ∀ b w r, keep X A scr val rf e b w r) :
    (flow X A scr val rf).post e = inp X A scr val rf e := by
  rw [post_eq hs]; funext b w r; simp [hk b w r]

theorem emp_headOK (e : Nat) {d : St} (h : Emp d) : HeadOK X A 0 d e :=
  ⟨[], List.nodup_nil, rfl, fun b _ w r => h b w r, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The atomic accesses are always permitted. -/
theorem perm_atomic (G : TG X A scr val rf mo sc pl) {e : Nat} (he : e < X.N) (x : St)
    (hs : ∀ a, accOf (X.th e) (stAt X A scr val e) = some a → a.atomic = true ∧ a.blk = 0 ∧ a.size = 1) :
    ∀ a, X.acc e = some a → tperm x a := by
  intro a ha; rw [G.acc e he] at ha; exact Or.inl (hs a ha)

/-- A step that keeps everything, deposits nothing, and lends nothing. -/
theorem good_keepall (G : TG X A scr val rf mo sc pl) {e : Nat} (he : e < X.N)
    (hs : isPW (stAt X A scr val e) = false) (hk : ∀ b w r, keep X A scr val rf e b w r)
    (hl : lendOf (stAt X A scr val e) (val e) = none)
    (hmain : ∀ d, Emp d → MI X A scr val rf (e * B X + X.N) d)
    (hperm : ∀ a, X.acc e = some a → tperm (Flow.pre X (flow X A scr val rf) e) a)
    (hnext : HI X A rf (next A scr X.nt (X.th e) (stAt X A scr val e) (val e)) (X.th e) (X.ix e + 1)
      (inp X A scr val rf e)) :
    Good X A scr val rf e := by
  refine ⟨good_of G he hs hperm, ?_, fun j hj => ?_⟩
  · unfold HInv; rw [ctl_next G he, post_keepall hs hk]; exact hnext
  · by_cases hN : j = X.N
    · subst hN; exact hmain _ (dep_keepall hk hj)
    · rw [MI_eq hj, ite_cond_eq_false _ _ (eq_false hN), hl]; exact dep_keepall hk hj

end Keep

theorem NB (X : Exec) : X.N < B X := by unfold B; omega

/-! ### The simple steps -/

section Simple
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

/-- The simple steps: they keep everything and withdraw nothing. -/
theorem good_simple {e : Nat} (he : e < X.N)
    (hs : stAt X A scr val e = .I0 ∨ stAt X A scr val e = .done ∨
      (∃ k a, stAt X A scr val e = .PH k a) ∨ (∃ k, stAt X A scr val e = .QH k) ∨
      (∃ k h, stAt X A scr val e = .QC k h) ∨ (∃ k h, stAt X A scr val e = .QF k h) ∨
      (∃ k h, stAt X A scr val e = .RF k h) ∨ (∃ k h u, stAt X A scr val e = .RS k h u) ∨
      (∃ k a h, stAt X A scr val e = .PC k a h ∧ val e ≠ h) ∨
      (∃ k h n, stAt X A scr val e = .QX k h n ∧ val e ≠ h) ∨
      (∃ k h, stAt X A scr val e = .QV k h ∧ val e ≠ h))
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e)) :
    Good X A scr val rf e := by
  unfold HInv at hpre
  have hst : ctl X A scr val (X.th e) (X.ix e) = stAt X A scr val e := rfl
  rw [hst] at hpre
  have hwd : wdOf X A scr val rf e = [] := by
    unfold wdOf
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h] <;> simp [*]
  have hinp := inp_nowd G he hwd
  have hk : ∀ b w r, keep X A scr val rf e b w r := by
    intro b w r; unfold keep
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h] <;> simp [*]
  have hpw : isPW (stAt X A scr val e) = false := by
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h] <;> rfl
  have hl : lendOf (stAt X A scr val e) (val e) = none := by
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h] <;> simp [lendOf, *]
  have hperm : ∀ a, X.acc e = some a → tperm (Flow.pre X (flow X A scr val rf) e) a := by
    apply perm_atomic G he
    intro a ha
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h] at ha <;>
      simp [accOf, headA, hpA] at ha <;> subst ha <;> simp
  refine good_keepall G he hpw hk hl ?_ hperm ?_
  · intro d hd
    rw [MI_eq (NB X), if_pos rfl]
    rcases hs with h | h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h, hv⟩ | ⟨_, _, _, h, hv⟩ | ⟨_, _, h, hv⟩ <;> rw [h]
    · exact emp_headOK e hd
    all_goals simp only [*, ite_false]
  · rw [hinp]
    rcases hs with h | h | ⟨k, a, h⟩ | ⟨k, h⟩ | ⟨k, hh, h⟩ | ⟨k, hh, h⟩ | ⟨k, hh, h⟩ | ⟨k, hh, u, h⟩ |
      ⟨k, a, hh, h, hv⟩ | ⟨k, hh, n, h, hv⟩ | ⟨k, hh, h, hv⟩ <;> rw [h] at hpre ⊢
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [HI] at hpre
      simp only [next]
      split
      · rcases begin_cases (scr := scr) (X.th e) (k + 1) with h' | h' | h' <;> rw [h'] <;>
          simp only [HI] <;> exact hpre
      · simp only [HI]; exact hpre
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [next, HI] at hpre ⊢; exact hpre
    · simp only [HI] at hpre
      simp only [next]
      split
      · simp only [HI]; exact hpre
      · split <;> simp only [HI] <;> exact hpre
    · simp only [HI] at hpre
      simp only [next, if_neg hv, HI]; exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1⟩
    · simp only [HI] at hpre
      simp only [next, hv, decide_false, HI]
      obtain ⟨h1, h2, ⟨⟨v, hu⟩, hun⟩, _⟩ := hpre
      have ix3 : X.ix e + 1 - 3 = X.ix e - 2 := by omega
      rw [ix3]
      exact ⟨h1, h2, ⟨v, hu⟩, ⟨v, hu⟩, hun⟩
    · simp only [HI] at hpre
      simp only [next, if_neg hv, HI]; exact hpre

end Simple

/-! ### Steps with no messages in: plain write, plain read, init, reset -/

theorem alloc_spec {A m a : Nat} (h : alloc A m = some a) : 1 ≤ a ∧ a ≤ A ∧ m.testBit a = false := by
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at h2
  obtain ⟨i, hi, rfl⟩ := h2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h1
  exact ⟨by omega, by omega, h1⟩

theorem testBit_flip (m a b : Nat) : (m ^^^ 2 ^ a).testBit b = (m.testBit b ^^ decide (a = b)) := by
  rw [Nat.testBit_xor]
  by_cases h : a = b
  · subst h; rw [Nat.testBit_two_pow_self]; simp
  · rw [Nat.testBit_two_pow_of_ne h]; simp [h]

section Steps1
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

theorem hpre_st {e : Nat} (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e)) :
    HI X A rf (stAt X A scr val e) (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e) := hpre

theorem good_PWs {e : Nat} (he : e < X.N) {k a h : Nat} (hs : stAt X A scr val e = .PW k a h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, hw, ho⟩ := hp
  have hwd : wdOf X A scr val rf e = [] := by unfold wdOf; rw [hs]
  have hinp := inp_nowd G he hwd
  refine ⟨good_PW G he hs a1 hw, ?_, fun j hj => ?_⟩
  · unfold HInv; rw [ctl_next G he, hs]; simp only [next, HI]
    have hpost : (flow X A scr val rf).post e =
        setval (Flow.pre X (flow X A scr val rf) e) a (some h) := by
      show postOf X A scr val rf e _ = _; unfold postOf; rw [hs, hinp]
    rw [hpost]
    refine ⟨a1, a2, fun w r => ?_, fun b w r hb => ?_, fun w r u hu => ?_⟩
    · have := hw w r
      simp only [setval, ite_true]
      cases hc : (Flow.pre X (flow X A scr val rf) e) a w r <;> simp_all
    · simp only [setval, hb, ite_false]; exact ho b w r hb
    · simp only [setval, ite_true] at hu
      cases hc : (Flow.pre X (flow X A scr val rf) e) a w r <;> rw [hc] at hu <;> simp at hu
      · cases hu; rfl
  · have hk : ∀ b w r, keep X A scr val rf e b w r := keep_PW hs
    by_cases hN : j = X.N
    · subst hN; rw [MI_eq hj, if_pos rfl, hs]; exact dep_keepall hk hj
    · rw [MI_eq hj, ite_cond_eq_false _ _ (eq_false hN), hs]; exact dep_keepall hk hj

theorem good_QN {e : Nat} (he : e < X.N) {k h : Nat} (hs : stAt X A scr val e = .QN k h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hval : ∀ w r v, (Flow.pre X (flow X A scr val rf) e) h w r = U.one (some v) → val e = v) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, ⟨v, hu⟩, hun⟩ := hp
  have hwd : wdOf X A scr val rf e = [] := by unfold wdOf; rw [hs]
  have hinp := inp_nowd G he hwd
  have hk : ∀ b w r, keep X A scr val rf e b w r := by intro b w r; unfold keep; rw [hs]; trivial
  refine good_keepall G he (by rw [hs]; rfl) hk (by rw [hs]; rfl) ?_ ?_ ?_
  · intro d hd; rw [MI_eq (NB X), if_pos rfl, hs]; exact hd
  · intro ac hac; rw [G.acc e he, hs] at hac; cases hac
    right
    refine ⟨rfl, a1, rfl, rfl, fun h' => absurd h' (by simp [nextA]), fun _ => ?_⟩
    refine ⟨src rf (X.id (X.th e) (X.ix e - 1)), X.id (X.th e) (X.ix e - 1), ?_⟩
    show Flow.pre X (flow X A scr val rf) e h _ _ ≠ U.none
    rw [hu]; simp
  · rw [hs, hinp]; simp only [next, HI]
    have ix2 : X.ix e + 1 - 2 = X.ix e - 1 := by omega
    rw [ix2]
    refine ⟨a1, a2, ⟨⟨v, hu⟩, hun⟩, fun w r u hw => ?_⟩
    by_cases hk' : h = h ∧ w = src rf (X.id (X.th e) (X.ix e - 1)) ∧ r = X.id (X.th e) (X.ix e - 1)
    · obtain ⟨_, rfl, rfl⟩ := hk'
      rw [hu] at hw; cases hw
      rw [hval _ _ v hu]
    · rw [hun h w r hk'] at hw; cases hw

theorem good_IL {e : Nat} (he : e < X.N) (hs : stAt X A scr val e = .IL)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  have hwd : wdOf X A scr val rf e = [] := by unfold wdOf; rw [hs]
  have hinp := inp_nowd G he hwd
  have hk : ∀ b w r, ¬ keep X A scr val rf e b w r := by intro b w r; unfold keep; rw [hs]; simp
  have hl : ∀ b w r, ¬ lend X A scr val rf e b w r := by
    intro b w r h; have := h.1; rw [hs] at this; cases this
  refine ⟨good_of G he (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G he; intro a ha; rw [hs] at ha; cases ha; simp [LA]
  · unfold HInv; rw [ctl_next G he, hs]; simp only [next, HI]
    rw [post_eq (by rw [hs]; rfl)]
    intro b w r; simp [hk b w r]
  · rw [MI_eq hj]
    by_cases hN : j = X.N
    · subst hN; rw [if_pos rfl, hs]
      simp only [wvOf]
      intro b
      refine ⟨fun hb w r => ?_, fun hb w r => ?_⟩
      · rw [dep_main, if_pos ⟨hk b w r, hl b w r⟩, hinp, hp, if_pos ⟨hb.1, hb.2.1⟩]; simp
      · rw [dep_main, if_pos ⟨hk b w r, hl b w r⟩, hinp, hp]
        have : ¬ (1 ≤ b ∧ b ≤ A) := fun h' => hb ⟨h'.1, h'.2, Nat.zero_testBit b⟩
        rw [if_neg this]
    · rw [if_neg hN, hs]; simp only [lendOf]
      have hj' : j < X.N := by unfold B at hj; omega
      intro b w r; rw [dep_key hj', if_neg (fun h' => hl b w r h'.1)]

theorem good_QZ {e : Nat} (he : e < X.N) {k h : Nat} {ok : Bool} (hs : stAt X A scr val e = .QZ k h ok)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, ⟨v, hu⟩, hrest⟩ := hp
  have hwd : wdOf X A scr val rf e = [] := by unfold wdOf; rw [hs]
  have hinp := inp_nowd G he hwd
  let r0 := X.id (X.th e) (X.ix e - 3)
  have hq : qvOf X e = r0 := rfl
  have hkeep : ∀ b w r, keep X A scr val rf e b w r ↔ ¬ (b = h ∧ w = src rf r0 ∧ r = r0) := by
    intro b w r; unfold keep; rw [hs]; exact Iff.rfl
  have hl : ∀ b w r, ¬ lend X A scr val rf e b w r := by
    intro b w r h'; have := h'.1; rw [hs] at this; cases this
  have src_ne : src rf r0 ≠ X.N := by
    unfold src; cases hr : rf r0 with
    | none => simp; omega
    | some w => simp; exact Nat.ne_of_lt (G.rf_lt _ _ hr)
  refine ⟨good_of G he (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G he; intro a ha; rw [hs] at ha; cases ha; simp [hpA]
  · unfold HInv; rw [ctl_next G he, hs]
    rw [post_eq (by rw [hs]; rfl), hinp]
    cases ok
    · simp only [next, HI, ite_false, Bool.false_eq_true] at hrest ⊢
      intro b w r
      simp only [restrict_apply, hkeep]
      by_cases hc : b = h ∧ w = src rf r0 ∧ r = r0
      · simp [hc]
      · simp only [hc, not_false_eq_true, ite_true]; exact hrest.2 b w r hc
    · simp only [next, HI, ite_true] at hrest ⊢
      refine ⟨a1, a2, fun b w r hb => ?_, ?_⟩
      · simp only [restrict_apply]; split
        · exact hrest.1 b w r hb
        · rfl
      · unfold Owns at hrest ⊢
        have : ¬ (h = h ∧ X.N = src rf r0 ∧ 0 = r0) := fun h' => src_ne h'.2.1.symm
        simp only [restrict_apply]; rw [if_pos ((hkeep _ _ _).2 this)]; exact hrest.2
  · rw [MI_eq hj]
    by_cases hN : j = X.N
    · subst hN; rw [if_pos rfl, hs]
      refine ⟨a1, a2, ⟨v, ?_⟩, fun b w r hb => ?_⟩
      · rw [dep_main, hinp, hq]
        have : ¬ keep X A scr val rf e h (src rf r0) r0 := by rw [hkeep]; simp
        rw [if_pos ⟨this, hl _ _ _⟩]; exact hu
      · rw [dep_main]
        have : keep X A scr val rf e b w r := by rw [hkeep]; rw [hq] at hb; exact hb
        rw [if_neg (fun h' => h'.1 this)]
    · rw [if_neg hN, hs]; simp only [lendOf]
      have hj' : j < X.N := by unfold B at hj; omega
      intro b w r; rw [dep_key hj', if_neg (fun h' => hl b w r h'.1)]

end Steps1

/-! ### Steps that withdraw the allocator's message -/

section Steps2
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

/-- A step withdrawing one message holds its own Stake joined with it. -/
theorem inp_one {e m : Nat} (he : e < X.N) (h : wdOf X A scr val rf e = [m]) (b w r : Nat) :
    inp X A scr val rf e b w r =
      U.join (Flow.pre X (flow X A scr val rf) e b w r) ((flow X A scr val rf).dep m b w r) := by
  rw [inp_eq G he, h, big_cons, big_nil, Charter.unit]; rfl

/-- An RMW reads some write. -/
theorem rmw_src {e : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hw : isWr (stAt X A scr val e) (val e) = true) : ∃ w, rf e = some w := by
  obtain ⟨w, hw, _⟩ := G.rmw e he hr hw; exact ⟨w, hw⟩

/-- The writers of the allocator's mask `L`. -/
theorem L_src {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hc : cellAt X A scr val e = some (0, 1)) (hw : rf e = some w) :
    (stAt X A scr val w = .IL ∨ (∃ k, stAt X A scr val w = .PA k) ∨
      ∃ k h, stAt X A scr val w = .RD k h) ∧
    val e = wvOf A (stAt X A scr val w) (val w) := by
  obtain ⟨_, hcw, hww, hv⟩ := src_cell G he hr hw
  refine ⟨?_, hv⟩
  rw [hc] at hcw
  unfold cellAt at hcw
  cases hs : stAt X A scr val w <;> rw [hs] at hcw hww <;>
    simp_all [accOf, headA, LA, hpA, nextA, isWr] <;> omega

/-- What the allocator's message carries, seen by a reader of it. -/
theorem L_msg {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hc : cellAt X A scr val e = some (0, 1)) (hw : rf e = some w)
    (hm : MI X A scr val rf (mainM X w) ((flow X A scr val rf).dep (mainM X w))) :
    LOK A (val e) ((flow X A scr val rf).dep (mainM X w)) := by
  obtain ⟨hk, hv⟩ := L_src G he hr hc hw
  unfold mainM at hm
  rw [MI_eq (NB X), if_pos rfl] at hm
  rw [hv]
  rcases hk with h | ⟨k, h⟩ | ⟨k, h', h⟩ <;> rw [h] at hm ⊢ <;> exact hm

theorem good_PA {e : Nat} (he : e < X.N) {k : Nat} (hs : stAt X A scr val e = .PA k)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hsrc : ∀ m ∈ wdOf X A scr val rf e,
      MI X A scr val rf m ((flow X A scr val rf).dep m)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  have hr : isRd (stAt X A scr val e) = true := by rw [hs]; rfl
  obtain ⟨w, hw⟩ := rmw_src G he hr (by rw [hs]; rfl)
  have hwd : wdOf X A scr val rf e = [mainM X w] := by
    unfold wdOf; rw [hs]; unfold srcMain; rw [hw]
  have hL : LOK A (val e) ((flow X A scr val rf).dep (mainM X w)) :=
    L_msg G he hr (by unfold cellAt; rw [hs]; rfl) hw
      (hsrc _ (by rw [hwd]; exact List.mem_singleton_self _))
  have hinp : ∀ b w' r, inp X A scr val rf e b w' r = ((flow X A scr val rf).dep (mainM X w)) b w' r := by
    intro b w' r; rw [inp_one G he hwd, hp b w' r]; cases ((flow X A scr val rf).dep (mainM X w) b w' r) <;> rfl
  have hkeep : ∀ b w' r, keep X A scr val rf e b w' r ↔ alloc A (val e) = some b := by
    intro b w' r; unfold keep; rw [hs]
  have hl : ∀ b w' r, ¬ lend X A scr val rf e b w' r := by
    intro b w' r h'; have := h'.1; rw [hs] at this; cases this
  refine ⟨good_of G he (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G he; intro a ha; rw [hs] at ha; cases ha; simp [LA]
  · unfold HInv; rw [ctl_next G he, hs, post_eq (by rw [hs]; rfl)]
    simp only [next]
    cases ha : alloc A (val e) with
    | none =>
      simp only [HI]; intro b w' r
      rw [restrict_apply, if_neg (by rw [hkeep, ha]; simp)]
    | some a =>
      obtain ⟨a1, a2, a3⟩ := alloc_spec ha
      simp only [HI]
      refine ⟨a1, a2, fun w' r => ?_, fun b w' r hb => ?_⟩
      · rw [restrict_apply, if_pos (by rw [hkeep, ha]), hinp]
        exact ((hL a).1 ⟨a1, a2, a3⟩) w' r
      · rw [restrict_apply, if_neg (by rw [hkeep, ha]; simp; exact fun h => hb h.symm)]
  · by_cases hN : j = X.N
    · subst hN; rw [MI_eq hj, if_pos rfl, hs]
      simp only [wvOf]
      cases ha : alloc A (val e) with
      | none =>
        simp only
        intro b
        have hd : ∀ w' r, (flow X A scr val rf).dep (e * B X + X.N) b w' r = ((flow X A scr val rf).dep (mainM X w)) b w' r := by
          intro w' r
          rw [dep_main, if_pos ⟨by rw [hkeep, ha]; simp, hl _ _ _⟩, hinp]
        refine ⟨fun hb w' r => ?_, fun hb w' r => ?_⟩
        · rw [hd]; exact (hL b).1 hb w' r
        · rw [hd]; exact (hL b).2 hb w' r
      | some a =>
        simp only
        obtain ⟨a1, a2, a3⟩ := alloc_spec ha
        intro b
        by_cases hab : b = a
        · subst hab
          have hd : ∀ w' r, (flow X A scr val rf).dep (e * B X + X.N) b w' r = U.none := by
            intro w' r; rw [dep_main, if_neg (fun h' => h'.1 (by rw [hkeep, ha]))]
          refine ⟨fun hb => ?_, fun _ w' r => hd w' r⟩
          exfalso; have := hb.2.2; rw [testBit_flip, a3] at this; simp at this
        · have hd : ∀ w' r, (flow X A scr val rf).dep (e * B X + X.N) b w' r = ((flow X A scr val rf).dep (mainM X w)) b w' r := by
            intro w' r
            rw [dep_main, if_pos ⟨by rw [hkeep, ha]; simp; exact fun h => hab h.symm, hl _ _ _⟩, hinp]
          have hbit : (val e ^^^ 2 ^ a).testBit b = (val e).testBit b := by
            rw [testBit_flip]; simp [Ne.symm hab]
          refine ⟨fun hb w' r => ?_, fun hb w' r => ?_⟩
          · rw [hd]; exact (hL b).1 ⟨hb.1, hb.2.1, by rw [← hbit]; exact hb.2.2⟩ w' r
          · rw [hd]; exact (hL b).2 (fun h' => hb ⟨h'.1, h'.2.1, by rw [hbit]; exact h'.2.2⟩) w' r
    · have hj' : j < X.N := by unfold B at hj; omega
      rw [MI_eq hj, if_neg hN, hs]; simp only [lendOf]
      intro b w' r; rw [dep_key hj', if_neg (fun h' => hl b w' r h'.1)]

end Steps2

/-! ### Steps that read the head -/

section Steps3
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem start_cases (t : Nat) :
    start scr t = .I0 ∨ start scr t = .PA 0 ∨ start scr t = .QH 0 ∨ start scr t = .done := by
  unfold start; split
  · exact Or.inl rfl
  · rcases begin_cases (scr := scr) t 0 with h | h | h <;> simp [h]

/-- A validating load reads a nonzero address. -/
theorem ctl_QV_ne {t j k h : Nat} (hc : ctl X A scr val t j = .QV k h) : h ≠ 0 := by
  match j, hc with
  | 0, hc => rcases start_cases (scr := scr) t with h' | h' | h' | h' <;>
      simp only [ctl] at hc <;> rw [h'] at hc <;> cases hc
  | j + 1, hc =>
    simp only [ctl] at hc
    have h1 := inv_QV hc
    match j, h1 with
    | 0, h1 => rcases start_cases (scr := scr) t with h' | h' | h' | h' <;>
        simp only [ctl] at h1 <;> rw [h'] at h1 <;> cases h1
    | j + 1, h1 =>
      simp only [ctl] at h1
      have h2 := inv_QF h1
      match j, h2 with
      | 0, h2 => rcases start_cases (scr := scr) t with h' | h' | h' | h' <;>
          simp only [ctl] at h2 <;> rw [h'] at h2 <;> cases h2
      | j + 1, h2 => simp only [ctl] at h2; exact (inv_QC h2).2.2

variable (G : TG X A scr val rf mo sc pl)
include G

/-- The writers of the head. -/
theorem head_src {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hc : cellAt X A scr val e = some (0, 0)) (hw : rf e = some w) :
    (stAt X A scr val w = .I0 ∨ (∃ k a h, stAt X A scr val w = .PC k a h ∧ val w = h) ∨
      ∃ k h n, stAt X A scr val w = .QX k h n ∧ val w = h) ∧
    val e = wvOf A (stAt X A scr val w) (val w) := by
  obtain ⟨_, hcw, hww, hv⟩ := src_cell G he hr hw
  refine ⟨?_, hv⟩
  rw [hc] at hcw
  unfold cellAt at hcw
  cases hs : stAt X A scr val w <;> rw [hs] at hcw hww <;>
    simp_all [accOf, headA, LA, hpA, nextA, isWr] <;> omega

/-- The head message seen by a reader of it. -/
theorem head_msg {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hc : cellAt X A scr val e = some (0, 0)) (hw : rf e = some w)
    (hm : MI X A scr val rf (mainM X w) ((flow X A scr val rf).dep (mainM X w))) :
    HeadOK X A (val e) ((flow X A scr val rf).dep (mainM X w)) w := by
  obtain ⟨hk, hv⟩ := head_src G he hr hc hw
  unfold mainM at hm
  rw [MI_eq (NB X), if_pos rfl] at hm
  rw [hv]
  rcases hk with h | ⟨k, a, h', h, hh⟩ | ⟨k, h', n, h, hh⟩ <;> rw [h] at hm ⊢
  · exact hm
  · simp only [hh, ite_true] at hm; exact hm
  · simp only [hh, ite_true] at hm; exact hm

/-- What a head write lends: the address it wrote, if not null. -/
theorem head_lend {e w : Nat} (he : e < X.N) (hr : isRd (stAt X A scr val e) = true)
    (hc : cellAt X A scr val e = some (0, 0)) (hw : rf e = some w) :
    lendOf (stAt X A scr val w) (val w) = if val e ≠ 0 then some (val e) else none := by
  obtain ⟨hk, hv⟩ := head_src G he hr hc hw
  rw [hv]
  rcases hk with h | ⟨k, a, h', h, hh⟩ | ⟨k, h', n, h, hh⟩ <;> rw [h]
  · simp [lendOf, wvOf]
  · simp only [lendOf, wvOf, hh, true_and]; split <;> simp_all
  · simp only [lendOf, wvOf, hh, true_and]; split <;> simp_all

/-- A validating load that matched takes its keyed piece. -/
theorem good_QVok {e : Nat} (he : e < X.N) {k h : Nat} (hs : stAt X A scr val e = .QV k h)
    (hv : val e = h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hsrc : ∀ m ∈ wdOf X A scr val rf e,
      MI X A scr val rf m ((flow X A scr val rf).dep m)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  have hr : isRd (stAt X A scr val e) = true := by rw [hs]; rfl
  have h0 : h ≠ 0 := ctl_QV_ne (X := X) (A := A) (scr := scr) (val := val) hs
  obtain ⟨w, hw⟩ : ∃ w, rf e = some w := by
    rcases G.rd e he hr with ⟨_, h'⟩ | ⟨w, hw, _⟩
    · exact absurd (hv ▸ h') h0
    · exact ⟨w, hw⟩
  have hwd : wdOf X A scr val rf e = [keyM X w e] := by
    unfold wdOf; rw [hs]; simp only [hv, ite_true, hw]
  have hc : cellAt X A scr val e = some (0, 0) := by unfold cellAt; rw [hs]; rfl
  have hl := head_lend G he hr hc hw
  rw [if_pos (by rw [hv]; exact h0), hv] at hl
  have hm := hsrc _ (by rw [hwd]; exact List.mem_singleton_self _)
  unfold keyM at hm
  have hjB : e < B X := by unfold B; omega
  rw [MI_eq hjB, if_neg (Nat.ne_of_lt he), hl] at hm
  obtain ⟨a1, a2, hu⟩ := hm
  have hinp : ∀ b w' r, inp X A scr val rf e b w' r = (flow X A scr val rf).dep (keyM X w e) b w' r := by
    intro b w' r; rw [inp_one G he hwd, hp b w' r]
    cases ((flow X A scr val rf).dep (keyM X w e) b w' r) <;> rfl
  have hk : ∀ b w r, keep X A scr val rf e b w r := by intro b w r; unfold keep; rw [hs]; trivial
  refine good_keepall G he (by rw [hs]; rfl) hk (by rw [hs]; rfl) (fun d hd => ?_) ?_ ?_
  · rw [MI_eq (NB X), if_pos rfl, hs]; exact hd
  · apply perm_atomic G he; intro a ha; rw [hs] at ha; cases ha; simp [headA]
  · rw [hs]; simp only [next, if_pos hv, HI]
    have hid : X.id (X.th e) (X.ix e + 1 - 1) = e := by
      rw [Nat.add_sub_cancel]; exact G.hX.id_th e he
    rw [hid]
    have hsrc' : src rf e = w := by unfold src; rw [hw]; rfl
    rw [hsrc']
    refine ⟨a1, a2, ?_, fun b w' r hb => ?_⟩
    · obtain ⟨⟨v, hv'⟩, _⟩ := hu; exact ⟨v, by rw [hinp]; exact hv'⟩
    · rw [hinp]; exact hu.2 b w' r hb

end Steps3

/-! ### The push CAS -/

section Steps4
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem U_one_of {u : U} (h1 : u ≠ U.none) (h2 : u ≠ U.bot) : ∃ v, u = U.one v := by
  cases u <;> simp_all

theorem begin_emp {t k : Nat} {x : St} (hx : Emp x) (j : Nat) :
    HI X A rf (begin scr t k) t j x := by
  rcases begin_cases (scr := scr) t k with h | h | h <;> rw [h] <;> exact hx

variable (G : TG X A scr val rf mo sc pl)
include G

/-- A node held whole is not on a list whose pools another part holds. -/
theorem not_on_list {x d : St} {v w : Nat} (hv : Charter.valid (Charter.join x d))
    (hd : HeadOK X A v d w) (hw : w < X.N) {a : Nat} (ha : Whole x a) {l : List Nat}
    (hl : l.Nodup ∧ l.getD 0 0 = v ∧ (∀ b, b ∉ l → ∀ w' r, d b w' r = U.none) ∧
      ∀ i (hi : i < l.length), 1 ≤ l[i] ∧ l[i] ≤ A ∧ Vals d l[i] (some (l.getD (i + 1) 0)) ∧
        ∀ w' r, ¬ X.hb w' w → ¬ (w' = w ∧ i = 0 ∧ r < X.N) → d l[i] w' r ≠ U.none) : a ∉ l := by
  intro hal
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hal
  have hX := G.hX
  have := (hl.2.2.2 i hi).2.2.2 X.N 0 (fun h' => Nat.lt_irrefl _ (hb_dom hX h').1)
    (fun h' => Nat.lt_irrefl _ (h'.1 ▸ hw))
  exact disjoint hv (ha _ _) this

theorem good_PCok {e : Nat} (he : e < X.N) {k a h : Nat} (hs : stAt X A scr val e = .PC k a h)
    (hv : val e = h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hsrc : ∀ m ∈ wdOf X A scr val rf e,
      MI X A scr val rf m ((flow X A scr val rf).dep m))
    (hval : Charter.valid (inp X A scr val rf e)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, hwh, hon, hva⟩ := hp
  have hr : isRd (stAt X A scr val e) = true := by rw [hs]; rfl
  obtain ⟨w, hw⟩ := rmw_src G he hr (by rw [hs]; simp [isWr, hv])
  have hwN : w < X.N := G.rf_lt _ _ hw
  have hwe : X.hb w e := src_hb G he hr hw
  have hwd : wdOf X A scr val rf e = [mainM X w] := by
    unfold wdOf; rw [hs]; simp only [hv, ite_true]; unfold srcMain; rw [hw]
  have hc : cellAt X A scr val e = some (0, 0) := by unfold cellAt; rw [hs]; rfl
  have hH := head_msg G he hr hc hw (hsrc _ (by rw [hwd]; exact List.mem_singleton_self _))
  rw [hv] at hH
  have hJ : inp X A scr val rf e =
      Charter.join (Flow.pre X (flow X A scr val rf) e) ((flow X A scr val rf).dep (mainM X w)) := by
    rw [inp_eq G he, hwd, big_cons, big_nil, Charter.unit]
  rw [hJ] at hval
  obtain ⟨l, hl⟩ := hH
  have hal : a ∉ l := not_on_list G hval ⟨l, hl⟩ hwN hwh hl
  obtain ⟨nd, h0, hout, rows⟩ := hl
  have inp_a : ∀ w' r, inp X A scr val rf e a w' r = Flow.pre X (flow X A scr val rf) e a w' r := by
    intro w' r; rw [hJ, join_apply, hout a hal]; cases Flow.pre X (flow X A scr val rf) e a w' r <;> rfl
  have inp_b : ∀ b, b ≠ a → ∀ w' r, inp X A scr val rf e b w' r =
      (flow X A scr val rf).dep (mainM X w) b w' r := by
    intro b hb w' r; rw [hJ, join_apply, hon b w' r hb]; rfl
  have hkeep : ∀ b w' r, ¬ keep X A scr val rf e b w' r := by
    intro b w' r; unfold keep; rw [hs]; simp [hv]
  have hlend : ∀ b w' r, lend X A scr val rf e b w' r ↔ (b = a ∧ w' = e ∧ r < X.N) := by
    intro b w' r; unfold lend; rw [hs]
    simp only [lendOf, hv, true_and, Nat.ne_of_gt a1, ne_eq, not_false_eq_true, and_true, ite_true,
      Option.some.injEq]
    constructor
    · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1.symm, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2, h3, hkeep _ _ _⟩
  have hdm : ∀ b w' r, (flow X A scr val rf).dep (e * B X + X.N) b w' r =
      if ¬ (b = a ∧ w' = e ∧ r < X.N) then inp X A scr val rf e b w' r else U.none := by
    intro b w' r; rw [dep_main]; simp only [hkeep, not_false_eq_true, true_and, hlend]
  have pa_one : ∀ w' r, ∃ u, Flow.pre X (flow X A scr val rf) e a w' r = U.one u := by
    intro w' r
    have := valid_slot hval a w' r
    rw [join_apply, hout a hal] at this
    exact U_one_of (hwh w' r) (by intro h'; rw [h'] at this; exact this rfl)
  refine ⟨good_of G he (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G he; intro ac hac; rw [hs] at hac; cases hac; simp [headA]
  · unfold HInv; rw [ctl_next G he, hs, post_eq (by rw [hs]; rfl)]
    simp only [next, hv, ite_true]
    exact begin_emp (fun b w' r => by rw [restrict_apply, if_neg (hkeep _ _ _)]) _
  · by_cases hN : j = X.N
    · subst hN; rw [MI_eq hj, if_pos rfl, hs]
      simp only [hv, ite_true]
      refine ⟨a :: l, List.nodup_cons.2 ⟨hal, nd⟩, rfl, fun b hb w' r => ?_, fun i hi => ?_⟩
      · rw [hdm]
        have hba : b ≠ a := fun h' => hb (h' ▸ List.mem_cons_self ..)
        have hbl : b ∉ l := fun h' => hb (List.mem_cons_of_mem _ h')
        rw [if_pos (fun h' => hba h'.1), inp_b b hba, hout b hbl]
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getD_cons_succ]
          refine ⟨a1, a2, fun w' r u hu => ?_, fun w' r hnb hnl => ?_⟩
          · rw [hdm] at hu; split at hu
            · rw [inp_a] at hu; rw [hva w' r u hu]
              cases l with
              | nil => simp at h0; simp [← h0]
              | cons x l => simp at h0 ⊢; exact h0.symm
            · cases hu
          · rw [hdm, if_pos (fun (h' : a = a ∧ w' = e ∧ r < X.N) => hnl (by simp [h'.2.1, h'.2.2])),
              inp_a]; exact hwh w' r
        | succ i =>
          have hi' : i < l.length := by simp at hi; omega
          simp only [List.getElem_cons_succ, List.getD_cons_succ]
          obtain ⟨b1, b2, bv, bk⟩ := rows i hi'
          have hne : l[i] ≠ a := fun h' => hal (h' ▸ List.getElem_mem hi')
          refine ⟨b1, b2, fun w' r u hu => ?_, fun w' r hnb _ => ?_⟩
          · rw [hdm, if_pos (fun h' => hne h'.1), inp_b _ hne] at hu; exact bv w' r u hu
          · rw [hdm, if_pos (fun h' => hne h'.1), inp_b _ hne]
            refine bk w' r (fun h' => hnb (Relation.TransGen.trans h' hwe)) ?_
            rintro ⟨rfl, _, _⟩; exact hnb hwe
    · have hj' : j < X.N := by unfold B at hj; omega
      rw [MI_eq hj, if_neg hN, hs]
      simp only [lendOf, hv, true_and, Nat.ne_of_gt a1, ne_eq, not_false_eq_true, ite_true]
      have hdk : ∀ b w' r, (flow X A scr val rf).dep (e * B X + j) b w' r =
          if b = a ∧ w' = e ∧ r = j then inp X A scr val rf e b w' r else U.none := by
        intro b w' r; rw [dep_key hj']
        by_cases hc : b = a ∧ w' = e ∧ r = j
        · rw [if_pos ((and_congr_left fun h' => (hlend b w' r)).2 ⟨⟨hc.1, hc.2.1, hc.2.2 ▸ hj'⟩, hc.2.2⟩),
            if_pos hc]
        · rw [if_neg (fun h' => hc ⟨((hlend b w' r).1 h'.1).1, ((hlend b w' r).1 h'.1).2.1, h'.2⟩),
            if_neg hc]
      refine ⟨a1, a2, ⟨?_, fun b w' r hb => ?_⟩⟩
      · obtain ⟨u, hu⟩ := pa_one e j
        have := hva e j u hu
        subst this
        exact ⟨h, by rw [hdk, if_pos ⟨rfl, rfl, rfl⟩, inp_a, hu]⟩
      · rw [hdk, if_neg hb]

theorem good_QXok {e : Nat} (he : e < X.N) {k h n : Nat} (hs : stAt X A scr val e = .QX k h n)
    (hv : val e = h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hsrc : ∀ m ∈ wdOf X A scr val rf e,
      MI X A scr val rf m ((flow X A scr val rf).dep m))
    (hval : Charter.valid (inp X A scr val rf e)) :
    Good X A scr val rf e := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, ⟨⟨v0, hu0⟩, hun⟩, hvn⟩ := hp
  have hr : isRd (stAt X A scr val e) = true := by rw [hs]; rfl
  obtain ⟨w, hw⟩ := rmw_src G he hr (by rw [hs]; simp [isWr, hv])
  have hwN : w < X.N := G.rf_lt _ _ hw
  have hwe : X.hb w e := src_hb G he hr hw
  have hX := G.hX
  have hew : ¬ X.hb e w := fun h' => hb_irrefl hX e (Relation.TransGen.trans h' hwe)
  have hwne : w ≠ e := fun h' => hb_irrefl hX e (h' ▸ hwe)
  have hwd : wdOf X A scr val rf e = [mainM X w] := by
    unfold wdOf; rw [hs]; simp only [hv, ite_true]; unfold srcMain; rw [hw]
  have hc : cellAt X A scr val e = some (0, 0) := by unfold cellAt; rw [hs]; rfl
  have hH := head_msg G he hr hc hw (hsrc _ (by rw [hwd]; exact List.mem_singleton_self _))
  rw [hv] at hH
  have hJ : inp X A scr val rf e =
      Charter.join (Flow.pre X (flow X A scr val rf) e) ((flow X A scr val rf).dep (mainM X w)) := by
    rw [inp_eq G he, hwd, big_cons, big_nil, Charter.unit]
  have hval' := hval
  rw [hJ] at hval'
  obtain ⟨l, nd, h0, hout, rows⟩ := hH
  -- the list starts at `h`
  cases l with
  | nil => simp at h0; omega
  | cons x l1 =>
  simp only [List.getD_cons_zero] at h0
  subst h0
  have hxl : x ∉ l1 := (List.nodup_cons.1 nd).1
  have nd1 : l1.Nodup := (List.nodup_cons.1 nd).2
  obtain ⟨_, _, xv, xk⟩ := rows 0 (by simp)
  simp only [List.getElem_cons_zero, List.getD_cons_succ] at xv xk
  set_option linter.unusedVariables false in
  have xN : (flow X A scr val rf).dep (mainM X w) x X.N 0 ≠ U.none :=
    xk X.N 0 (fun h' => Nat.lt_irrefl _ (hb_dom hX h').1) (fun h' => Nat.lt_irrefl _ (h'.1 ▸ hwN))
  -- the value read from the node is the list's next address
  have hn : n = l1.getD 0 0 := by
    obtain ⟨u, hu⟩ := U_one_of xN (fun h' => valid_slot hval' x X.N 0 (by
      rw [join_apply, h']; cases Flow.pre X (flow X A scr val rf) e x X.N 0 <;> rfl))
    have e1 := join_one_left hval' hu0
    have e2 := join_one_right hval' hu
    have := valid_agree hval' e1 e2
    rw [xv _ _ _ hu] at this
    have := hvn _ _ _ hu0
    simp_all
  have inp_b : ∀ b, b ≠ x → ∀ w' r, inp X A scr val rf e b w' r =
      (flow X A scr val rf).dep (mainM X w) b w' r := by
    intro b hb w' r; rw [hJ, join_apply, hun b w' r (fun h' => hb h'.1)]; rfl
  have hkeep : ∀ b w' r, keep X A scr val rf e b w' r ↔ b = x := by
    intro b w' r; unfold keep; rw [hs]; simp [hv]
  have hlend : ∀ b w' r, lend X A scr val rf e b w' r ↔ (n ≠ 0 ∧ b = n ∧ w' = e ∧ r < X.N) := by
    intro b w' r; unfold lend; rw [hs]
    simp only [lendOf, hv, true_and]
    constructor
    · rintro ⟨h1, h2, h3, _⟩
      split at h1
      · rename_i hn0; simp at h1; exact ⟨hn0, h1.symm, h2, h3⟩
      · cases h1
    · rintro ⟨hn0, h1, h2, h3⟩
      refine ⟨by rw [if_pos hn0, h1], h2, h3, ?_⟩
      rw [hkeep]; intro hbx; subst hbx h1
      cases l1 with
      | nil => simp at hn; exact hn0 hn
      | cons y l2 => simp at hn; exact hxl (hn ▸ List.mem_cons_self ..)
  have hdm : ∀ b w' r, (flow X A scr val rf).dep (e * B X + X.N) b w' r =
      if b ≠ x ∧ ¬ (n ≠ 0 ∧ b = n ∧ w' = e ∧ r < X.N) then inp X A scr val rf e b w' r else U.none := by
    intro b w' r; rw [dep_main]; simp only [hkeep, hlend]
  refine ⟨good_of G he (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G he; intro ac hac; rw [hs] at hac; cases hac; simp [headA]
  · unfold HInv; rw [ctl_next G he, hs, post_eq (by rw [hs]; rfl)]
    simp only [next, hv, decide_true, HI, ite_true]
    have hj3 : X.ix e + 1 - 3 = X.ix e - 2 := by omega
    rw [hj3]
    refine ⟨a1, a2, ⟨v0, ?_⟩, fun b w' r hb => ?_, ?_⟩
    · rw [restrict_apply, if_pos ((hkeep _ _ _).2 rfl), hJ]; exact join_one_left hval' hu0
    · rw [restrict_apply, if_neg (fun h' => hb ((hkeep _ _ _).1 h'))]
    · unfold Owns
      rw [restrict_apply, if_pos ((hkeep _ _ _).2 rfl), hJ, join_apply]
      intro h'; apply xN
      cases hq : Flow.pre X (flow X A scr val rf) e x X.N 0 <;>
        cases hd : (flow X A scr val rf).dep (mainM X w) x X.N 0 <;> simp_all [U.join]
  · by_cases hN : j = X.N
    · subst hN; rw [MI_eq hj, if_pos rfl, hs]
      simp only [hv, ite_true]
      refine ⟨l1, nd1, hn.symm, fun b hb w' r => ?_, fun i hi => ?_⟩
      · rw [hdm]
        by_cases hbx : b = x
        · rw [if_neg (fun h' => h'.1 hbx)]
        · have hnl : ¬ (n ≠ 0 ∧ b = n ∧ w' = e ∧ r < X.N) := by
            rintro ⟨hn0, rfl, _, _⟩
            cases l1 with
            | nil => simp_all
            | cons y l2 => simp at hn; exact hb (hn ▸ List.mem_cons_self ..)
          rw [if_pos ⟨hbx, hnl⟩, inp_b b hbx]
          exact hout b (fun h'' => by
            rcases List.mem_cons.1 h'' with h3 | h3
            · exact hbx h3
            · exact hb h3) w' r
      · obtain ⟨b1, b2, bv, bk⟩ := rows (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.getD_cons_succ] at b1 b2 bv bk
        have hne : l1[i] ≠ x := fun h' => hxl (h' ▸ List.getElem_mem hi)
        have nl : ∀ w' r, ¬ (i = 0 ∧ w' = e ∧ r < X.N) →
            ¬ (n ≠ 0 ∧ l1[i] = n ∧ w' = e ∧ r < X.N) := by
          rintro w' r hc ⟨_, h1, h2, h3⟩
          apply hc; refine ⟨?_, h2, h3⟩
          cases i with
          | zero => rfl
          | succ i =>
            exfalso
            cases l1 with
            | nil => simp at hi
            | cons y l2 =>
              simp at hn h1
              have h4 := h1.trans hn
              exact (List.nodup_cons.1 nd1).1 (h4 ▸ List.getElem_mem (by simp at hi; omega))
        refine ⟨b1, b2, fun w' r u hu => ?_, fun w' r hnb hnl => ?_⟩
        · rw [hdm] at hu; split at hu
          · rw [inp_b _ hne] at hu; exact bv w' r u hu
          · cases hu
        · rw [hdm, if_pos ⟨hne, nl w' r (fun h' => hnl ⟨h'.2.1, h'.1, h'.2.2⟩)⟩, inp_b _ hne]
          refine bk w' r (fun h' => hnb (Relation.TransGen.trans h' hwe)) ?_
          rintro ⟨rfl, h', _⟩; omega
    · have hj' : j < X.N := by unfold B at hj; omega
      rw [MI_eq hj, if_neg hN, hs]
      simp only [lendOf, hv, true_and]
      have hdk : ∀ b w' r, (flow X A scr val rf).dep (e * B X + j) b w' r =
          if n ≠ 0 ∧ b = n ∧ w' = e ∧ r = j then inp X A scr val rf e b w' r else U.none := by
        intro b w' r; rw [dep_key hj']
        by_cases hc : n ≠ 0 ∧ b = n ∧ w' = e ∧ r = j
        · rw [if_pos ⟨(hlend b w' r).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2 ▸ hj'⟩, hc.2.2.2⟩, if_pos hc]
        · rw [if_neg (fun h' => hc (by
            obtain ⟨h1, h2, h3, _⟩ := (hlend b w' r).1 h'.1; exact ⟨h1, h2, h3, h'.2⟩)), if_neg hc]
      by_cases hn0 : n ≠ 0
      · rw [if_pos hn0]; dsimp only
        cases l1 with
        | nil => simp at hn; exact absurd hn hn0
        | cons y l2 =>
        simp only [List.getD_cons_zero] at hn
        subst n
        obtain ⟨c1, c2, cv, ck⟩ := rows 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getD_cons_succ] at c1 c2 cv ck
        have hyx : y ≠ x := fun h' => hxl (h' ▸ List.mem_cons_self ..)
        refine ⟨c1, c2, ?_, fun b w' r hb => ?_⟩
        · have hk := ck e j hew (fun h' => hwne h'.1.symm)
          obtain ⟨u, hu⟩ := U_one_of hk (fun h' => by
            have := valid_slot hval y e j; rw [inp_b y hyx, h'] at this; exact this rfl)
          have hu' := hu
          rw [cv _ _ _ hu] at hu'
          exact ⟨_, by rw [hdk, if_pos ⟨hn0, rfl, rfl, rfl⟩, inp_b y hyx]; exact hu'⟩
        · rw [hdk, if_neg (fun h' => hb ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩)]
      · rw [if_neg hn0]; dsimp only
        intro b w' r
        rw [hdk, if_neg (fun h' => hn0 h'.1)]

end Steps4

/-! ### The reclaim chain: what a free's thread did before it -/

section Chain
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}

/-- The states between a successful pop and its free. -/
def Recl (k x : Nat) (s : Ctl) : Prop :=
  s = .QZ k x true ∨ s = .RF k x ∨ (∃ u, s = .RS k x u) ∨ s = .RD k x

theorem ctl_succ (t j : Nat) :
    ctl X A scr val t (j + 1) = next A scr X.nt t (ctl X A scr val t j) (val (X.id t j)) := rfl

theorem start_not_recl {t k x : Nat} : ¬ Recl k x (start scr t) := by
  rcases start_cases (scr := scr) t with h | h | h | h <;> rw [h] <;>
    rintro (h' | h' | ⟨u, h'⟩ | h') <;> cases h'

/-- Walking back from a reclaim state reaches the successful pop. -/
theorem recl_back {t k x : Nat} : ∀ j, Recl k x (ctl X A scr val t j) →
    ∃ i n, i < j ∧ ctl X A scr val t i = .QX k x n ∧ val (X.id t i) = x ∧
      ∀ i', i < i' → i' ≤ j → Recl k x (ctl X A scr val t i') := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro hr
  cases j with
  | zero => exact absurd hr start_not_recl
  | succ j =>
  have ext : (∃ i n, i < j ∧ ctl X A scr val t i = .QX k x n ∧ val (X.id t i) = x ∧
      ∀ i', i < i' → i' ≤ j → Recl k x (ctl X A scr val t i')) →
      ∃ i n, i < j + 1 ∧ ctl X A scr val t i = .QX k x n ∧ val (X.id t i) = x ∧
      ∀ i', i < i' → i' ≤ j + 1 → Recl k x (ctl X A scr val t i') := by
    rintro ⟨i, n, hi, hq, hv, hall⟩
    refine ⟨i, n, by omega, hq, hv, fun i' h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i' (j + 1) with h3 | h3
    · exact hall i' h1 (by omega)
    · rw [show i' = j + 1 by omega]; exact hr
  rw [ctl_succ] at hr
  rcases hr with h | h | ⟨u, h⟩ | h
  · obtain ⟨n, hq, hok⟩ := inv_QZ h
    refine ⟨j, n, by omega, hq, by simpa using hok.symm, fun i' h1 h2 => ?_⟩
    rw [show i' = j + 1 by omega, ctl_succ, h]; exact Or.inl rfl
  · rcases inv_RF h with h' | ⟨u, h', _⟩
    · exact ext (ih j (by omega) (Or.inl h'))
    · exact ext (ih j (by omega) (Or.inr (Or.inr (Or.inl ⟨u, h'⟩))))
  · rcases inv_RS h with ⟨_, h'⟩ | ⟨_, _, h', _⟩
    · exact ext (ih j (by omega) (Or.inr (Or.inl h')))
    · exact ext (ih j (by omega) (Or.inr (Or.inr (Or.inl ⟨u - 1, h'⟩))))
  · obtain ⟨u, h', _, _⟩ := inv_RD h
    exact ext (ih j (by omega) (Or.inr (Or.inr (Or.inl ⟨u, h'⟩))))

/-- A scan state `RS u` follows `u` earlier scans that read other values,
    and the fence `RF` before them. -/
theorem scan_back {t k x : Nat} : ∀ u j, ctl X A scr val t j = .RS k x u →
    u + 1 ≤ j ∧ ctl X A scr val t (j - u - 1) = .RF k x ∧ (u ≥ 1 → u < X.nt) ∧
      ∀ u', u' ≤ u → ctl X A scr val t (j - u + u') = .RS k x u' ∧
        (u' < u → val (X.id t (j - u + u')) ≠ x) := by
  intro u
  induction u with
  | zero =>
    intro j hj
    cases j with
    | zero => exact absurd (Or.inr (Or.inr (Or.inl ⟨0, hj⟩))) start_not_recl
    | succ j =>
      rw [ctl_succ] at hj
      rcases inv_RS hj with ⟨_, h'⟩ | ⟨h1, _⟩
      · refine ⟨by omega, by simpa using h', fun h => absurd h (by omega), fun u' hu' => ?_⟩
        have : u' = 0 := by omega
        subst this; refine ⟨by rw [show j + 1 - 0 + 0 = j + 1 by omega, ctl_succ]; exact hj,
          fun h => absurd h (by omega)⟩
      · omega
  | succ u ih =>
    intro j hj
    cases j with
    | zero => exact absurd (Or.inr (Or.inr (Or.inl ⟨u + 1, hj⟩))) start_not_recl
    | succ j =>
      have hj' := hj
      rw [ctl_succ] at hj
      rcases inv_RS hj with ⟨h1, _⟩ | ⟨_, hlt, h', hv⟩
      · omega
      · simp only [Nat.add_sub_cancel] at h'
        obtain ⟨a1, a2, _, a4⟩ := ih j h'
        refine ⟨by omega, by rw [show j + 1 - (u + 1) - 1 = j - u - 1 by omega]; exact a2,
          fun _ => hlt, fun u' hu' => ?_⟩
        rcases Nat.lt_or_ge u' (u + 1) with h3 | h3
        · rw [show j + 1 - (u + 1) + u' = j - u + u' by omega]
          refine ⟨(a4 u' (by omega)).1, fun h4 => ?_⟩
          rcases Nat.lt_or_ge u' u with h5 | h5
          · exact (a4 u' (by omega)).2 h5
          · rw [show j - u + u' = j by omega]; exact hv
        · have : u' = u + 1 := by omega
          subst this
          rw [show j + 1 - (u + 1) + (u + 1) = j + 1 by omega]
          exact ⟨hj', fun h => absurd h (by omega)⟩

/-- The free's scan: the fence `RF` at `j - nt - 1`, then one scan of each
    hazard slot, each reading another value. -/
theorem scan_of_RD {t k x j : Nat} (hj : ctl X A scr val t j = .RD k x) (hnt : 1 ≤ X.nt) :
    X.nt + 1 ≤ j ∧ ctl X A scr val t (j - X.nt - 1) = .RF k x ∧
      ∀ u, u < X.nt → ctl X A scr val t (j - X.nt + u) = .RS k x u ∧
        val (X.id t (j - X.nt + u)) ≠ x := by
  cases j with
  | zero => exact absurd (Or.inr (Or.inr (Or.inr hj))) start_not_recl
  | succ j =>
  rw [ctl_succ] at hj
  obtain ⟨u, hu, hv, hnu⟩ := inv_RD hj
  obtain ⟨b1, b2, b3, b4⟩ := scan_back u j hu
  have hu' : u = X.nt - 1 := by
    rcases Nat.lt_or_ge u 1 with h | h
    · omega
    · have := b3 h; omega
  subst hu'
  refine ⟨by omega, by rw [show j + 1 - X.nt - 1 = j - (X.nt - 1) - 1 by omega]; exact b2,
    fun u' hu' => ?_⟩
  rw [show j + 1 - X.nt + u' = j - (X.nt - 1) + u' by omega]
  refine ⟨(b4 u' (by omega)).1, ?_⟩
  rcases Nat.lt_or_ge u' (X.nt - 1) with h | h
  · exact (b4 u' (by omega)).2 h
  · rw [show j - (X.nt - 1) + u' = j by omega]; exact hv

end Chain

/-! ### Where a piece is, at a cut -/

section Locate
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

theorem foldr_ne {α : Type} (l : List α) (g : α → U) (h : l.foldr (fun i acc => U.join (g i) acc) U.none ≠ U.none) :
    ∃ i ∈ l, g i ≠ U.none := by
  induction l with
  | nil => exact absurd rfl h
  | cons i l ih =>
    by_cases hi : g i = U.none
    · simp only [List.foldr_cons, hi] at h
      obtain ⟨j, hj, hg⟩ := ih (by intro h'; apply h; rw [h']; rfl)
      exact ⟨j, List.mem_cons_of_mem _ hj, hg⟩
    · exact ⟨i, List.mem_cons_self .., hi⟩

theorem big_ne {α : Type} (l : List α) (g : α → St) {a w r : Nat} (h : big l g a w r ≠ U.none) :
    ∃ i ∈ l, g i a w r ≠ U.none := by
  rw [big_slot] at h; exact foldr_ne l (fun i => g i a w r) h

theorem join_ne {x y : St} {a w r : Nat} (h : Charter.join x y a w r ≠ U.none) :
    x a w r ≠ U.none ∨ y a w r ≠ U.none := by
  rw [join_apply] at h
  cases hx : x a w r <;> cases hy : y a w r <;> simp_all [U.join]

variable (G : TG X A scr val rf mo sc pl)
include G

/-- A piece of a node is somewhere in every cut: a thread holds it, or a
    message sent and not yet withdrawn carries it. -/
theorem located {c : Nat → Nat} (hc : Closed X c)
    (hex : ∀ e, inCut X c e → (flow X A scr val rf).exchAt X e)
    {a w r : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ A) (hnt : 1 ≤ X.nt) :
    (∃ t, t < X.nt ∧ hold X (flow X A scr val rf) c t a w r ≠ U.none) ∨
    (∃ m, m < X.N * B X ∧ active X (flow X A scr val rf) c m a w r ≠ U.none) := by
  have hX := G.hX
  have hwf : (flow X A scr val rf).wf X := flow_wf G
  let κ : St → Nat := fun y => U.cnt (y a w r)
  have hj : ∀ y z : St, Charter.valid (Charter.join y z) → κ (Charter.join y z) = κ y + κ z := by
    intro y z hv; show U.cnt _ = _; rw [join_apply]; exact U.cnt_join (by
      have := valid_slot hv a w r; rwa [join_apply] at this)
  have hev : ∀ e, inCut X c e → Charter.valid (Flow.inS X (flow X A scr val rf) e) →
      κ (Flow.inS X (flow X A scr val rf) e) = κ (Flow.outS (flow X A scr val rf) e) := by
    intro e he _
    by_cases hs : isPW (stAt X A scr val e) = true
    · obtain ⟨k, a', h', hpw⟩ : ∃ k a' h', stAt X A scr val e = .PW k a' h' := by
        cases h : stAt X A scr val e <;> rw [h] at hs <;> simp [isPW] at hs; exact ⟨_, _, _, rfl⟩
      rw [outS_PW he.1 hpw, inS_eq G he.1]
      show U.cnt _ = U.cnt _
      unfold setval; split
      · cases inp X A scr val rf e a w r <;> rfl
      · rfl
    · rw [outS_eq he.1 (by simpa using hs), inS_eq G he.1]
  have hk := conserve hX hwf κ hj _ c rfl hc hex hev
  have hinit : κ (big (List.range X.nt) (flow X A scr val rf).init) = 1 := by
    show U.cnt _ = 1
    rw [big_slot_one (List.range X.nt) List.nodup_range _ a w r 0 (fun i _ hi => by
      show initOf A i a w r = U.none; unfold initOf; simp [hi])]
    rw [if_pos (List.mem_range.2 hnt)]
    show U.cnt (initOf A 0 a w r) = 1
    unfold initOf; simp [ha1, ha2, U.cnt]
  rw [hinit] at hk
  have ht : total X (flow X A scr val rf) c a w r ≠ U.none := by
    intro h'; have : κ (total X (flow X A scr val rf) c) = 0 := by show U.cnt _ = 0; rw [h']; rfl
    omega
  unfold total at ht
  rcases join_ne ht with h1 | h1
  · rcases join_ne h1 with h2 | h2
    · obtain ⟨t, htl, hh⟩ := big_ne _ _ h2
      exact Or.inl ⟨t, List.mem_range.1 htl, hh⟩
    · obtain ⟨m, hml, hm⟩ := big_ne _ _ h2
      exact Or.inr ⟨m, List.mem_range.1 hml, hm⟩
  · exfalso
    obtain ⟨m, _, hm⟩ := big_ne _ _ h1
    apply hm; unfold sent; split <;> rfl

omit G in
/-- Two threads' holdings at a valid cut share no piece. -/
theorem sep_hold {c : Nat → Nat} (hv : Charter.valid (total X (flow X A scr val rf) c))
    {t1 t2 : Nat} (h1 : t1 < X.nt) (h2 : t2 < X.nt) (hne : t1 ≠ t2) {a w r : Nat}
    (p1 : hold X (flow X A scr val rf) c t1 a w r ≠ U.none)
    (p2 : hold X (flow X A scr val rf) c t2 a w r ≠ U.none) : False := by
  unfold total at hv
  have VT := valid_part _ _ (valid_part _ _ hv)
  have m1 : t1 ∈ List.range X.nt := List.mem_range.mpr h1
  have m2 : t2 ∈ (List.range X.nt).erase t1 :=
    (List.mem_erase_of_ne hne.symm).mpr (List.mem_range.mpr h2)
  rw [big_erase _ _ _ m1 List.nodup_range, big_erase _ _ _ m2 (List.nodup_range.erase _), ← assoc] at VT
  have V2 := valid_part _ _ VT
  exact disjoint V2 p1 p2

omit G in
/-- A thread's holding and a message in transit share no piece. -/
theorem sep_active {c : Nat → Nat} (hv : Charter.valid (total X (flow X A scr val rf) c))
    {t m : Nat} (h1 : t < X.nt) (h2 : m < X.N * B X) {a w r : Nat}
    (p1 : hold X (flow X A scr val rf) c t a w r ≠ U.none)
    (p2 : active X (flow X A scr val rf) c m a w r ≠ U.none) : False := by
  unfold total at hv
  have VT := valid_part _ _ hv
  have m1 : t ∈ List.range X.nt := List.mem_range.mpr h1
  have m2 : m ∈ List.range (flow X A scr val rf).M := List.mem_range.mpr h2
  rw [big_erase _ _ _ m1 List.nodup_range, big_erase _ _ _ m2 List.nodup_range] at VT
  have : Charter.valid (Charter.join (hold X (flow X A scr val rf) c t)
      (active X (flow X A scr val rf) c m)) := by
    have e : Charter.join (Charter.join (hold X (flow X A scr val rf) c t)
        (big ((List.range X.nt).erase t) (hold X (flow X A scr val rf) c)))
        (Charter.join (active X (flow X A scr val rf) c m)
          (big ((List.range (flow X A scr val rf).M).erase m) (active X (flow X A scr val rf) c))) =
        Charter.join (Charter.join (hold X (flow X A scr val rf) c t) (active X (flow X A scr val rf) c m))
          (Charter.join (big ((List.range X.nt).erase t) (hold X (flow X A scr val rf) c))
            (big ((List.range (flow X A scr val rf).M).erase m) (active X (flow X A scr val rf) c))) := by
      simp only [assoc]; congr 1; rw [← assoc, ← assoc, comm (big _ _) (active _ _ _ m)]
    rw [e] at VT; exact valid_part _ _ VT
  exact disjoint this p1 p2

omit G in
/-- Two messages in transit share no piece. -/
theorem sep_msgs {c : Nat → Nat} (hv : Charter.valid (total X (flow X A scr val rf) c))
    {m1 m2 : Nat} (h1 : m1 < X.N * B X) (h2 : m2 < X.N * B X) (hne : m1 ≠ m2) {a w r : Nat}
    (p1 : active X (flow X A scr val rf) c m1 a w r ≠ U.none)
    (p2 : active X (flow X A scr val rf) c m2 a w r ≠ U.none) : False := by
  unfold total at hv
  have VT := valid_part _ _ hv
  rw [comm] at VT
  have VA := valid_part _ _ VT
  have i1 : m1 ∈ List.range (flow X A scr val rf).M := List.mem_range.mpr h1
  have i2 : m2 ∈ (List.range (flow X A scr val rf).M).erase m1 :=
    (List.mem_erase_of_ne hne.symm).mpr (List.mem_range.mpr h2)
  rw [big_erase _ _ _ i1 List.nodup_range, big_erase _ _ _ i2 (List.nodup_range.erase _), ← assoc] at VA
  exact disjoint (valid_part _ _ VA) p1 p2

end Locate

/-! ### What a holder of a piece of a node can be -/

section Kinds
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}

/-- Reader states are reached only by a step. -/
theorem ctl_pred {t j : Nat} {s : Ctl} (hj : ctl X A scr val t j = s) (hns : start scr t ≠ s) :
    ∃ j', j = j' + 1 ∧ next A scr X.nt t (ctl X A scr val t j') (val (X.id t j')) = s := by
  cases j with
  | zero => exact absurd hj hns
  | succ j => exact ⟨j, rfl, hj⟩

theorem start_ne_QN {t k h : Nat} : start scr t ≠ .QN k h := by
  rcases start_cases (scr := scr) t with h' | h' | h' | h' <;> rw [h'] <;> simp
theorem start_ne_QX {t k h n : Nat} : start scr t ≠ .QX k h n := by
  rcases start_cases (scr := scr) t with h' | h' | h' | h' <;> rw [h'] <;> simp
theorem start_ne_QZ {t k h : Nat} {ok : Bool} : start scr t ≠ .QZ k h ok := by
  rcases start_cases (scr := scr) t with h' | h' | h' | h' <;> rw [h'] <;> simp

/-- The validating load behind a reader state. -/
theorem reader_QN {t j k h : Nat} (hj : ctl X A scr val t j = .QN k h) :
    1 ≤ j ∧ ctl X A scr val t (j - 1) = .QV k h ∧ val (X.id t (j - 1)) = h := by
  obtain ⟨j', rfl, h1⟩ := ctl_pred hj start_ne_QN
  obtain ⟨a, b⟩ := inv_QN h1
  exact ⟨by omega, by simpa using a, by simpa using b⟩

theorem reader_QX {t j k h n : Nat} (hj : ctl X A scr val t j = .QX k h n) :
    2 ≤ j ∧ ctl X A scr val t (j - 2) = .QV k h ∧ val (X.id t (j - 2)) = h := by
  obtain ⟨j', rfl, h1⟩ := ctl_pred hj start_ne_QX
  obtain ⟨a, _⟩ := inv_QX h1
  obtain ⟨b1, b2, b3⟩ := reader_QN a
  exact ⟨by omega, by rw [show j' + 1 - 2 = j' - 1 by omega]; exact b2,
    by rw [show j' + 1 - 2 = j' - 1 by omega]; exact b3⟩

theorem reader_QZ {t j k h : Nat} {ok : Bool} (hj : ctl X A scr val t j = .QZ k h ok) :
    3 ≤ j ∧ ctl X A scr val t (j - 3) = .QV k h ∧ val (X.id t (j - 3)) = h := by
  obtain ⟨j', rfl, h1⟩ := ctl_pred hj start_ne_QZ
  obtain ⟨n, a, _⟩ := inv_QZ h1
  obtain ⟨b1, b2, b3⟩ := reader_QX a
  exact ⟨by omega, by rw [show j' + 1 - 3 = j' - 2 by omega]; exact b2,
    by rw [show j' + 1 - 3 = j' - 2 by omega]; exact b3⟩

/-- What a thread's holding can contain of node `x`: the never-lent key
    (it owns or holds the node whole), or one reader's piece, taken by a
    validating load fewer than three steps back. -/
theorem HI_slot {t j : Nat} {y : St} (hh : HI X A rf (ctl X A scr val t j) t j y)
    {x w0 r0 : Nat} (hx1 : 1 ≤ x) (hxA : x ≤ A) (hy : y x w0 r0 ≠ U.none) :
    y x X.N 0 ≠ U.none ∨ ∃ i k, i < j ∧ j ≤ i + 3 ∧ ctl X A scr val t i = .QV k x ∧
      val (X.id t i) = x ∧ w0 = src rf (X.id t i) ∧ r0 = X.id t i := by
  generalize hs : ctl X A scr val t j = s at hh
  cases s with
  | I0 | IL => left; simp only [HI] at hh; rw [hh]; simp [hx1, hxA]
  | done | PA | QH | QC | QF | QV => exfalso; exact hy (hh x w0 r0)
  | PH k a | PW k a h =>
    obtain ⟨_, _, hw, ho⟩ := hh
    by_cases hxa : x = a
    · subst hxa; exact Or.inl (hw _ _)
    · exact absurd (ho x w0 r0 hxa) hy
  | PC k a h =>
    obtain ⟨_, _, hw, ho, _⟩ := hh
    by_cases hxa : x = a
    · subst hxa; exact Or.inl (hw _ _)
    · exact absurd (ho x w0 r0 hxa) hy
  | QN k h =>
    obtain ⟨_, _, _, hu⟩ := hh
    by_cases hc : x = h ∧ w0 = src rf (X.id t (j - 1)) ∧ r0 = X.id t (j - 1)
    · obtain ⟨rfl, h2, h3⟩ := hc
      obtain ⟨b1, b2, b3⟩ := reader_QN hs
      exact Or.inr ⟨j - 1, k, by omega, by omega, b2, b3, h2, h3⟩
    · exact absurd (hu x w0 r0 hc) hy
  | QX k h n =>
    obtain ⟨_, _, ⟨_, hu⟩, _⟩ := hh
    by_cases hc : x = h ∧ w0 = src rf (X.id t (j - 2)) ∧ r0 = X.id t (j - 2)
    · obtain ⟨rfl, h2, h3⟩ := hc
      obtain ⟨b1, b2, b3⟩ := reader_QX hs
      exact Or.inr ⟨j - 2, k, by omega, by omega, b2, b3, h2, h3⟩
    · exact absurd (hu x w0 r0 hc) hy
  | QZ k h ok =>
    obtain ⟨_, _, _, hr⟩ := hh
    cases ok
    · simp only [Bool.false_eq_true, ite_false] at hr
      by_cases hc : x = h ∧ w0 = src rf (X.id t (j - 3)) ∧ r0 = X.id t (j - 3)
      · obtain ⟨rfl, h2, h3⟩ := hc
        obtain ⟨b1, b2, b3⟩ := reader_QZ hs
        exact Or.inr ⟨j - 3, k, by omega, by omega, b2, b3, h2, h3⟩
      · exact absurd (hr.2 x w0 r0 hc) hy
    · simp only [ite_true] at hr
      by_cases hxa : x = h
      · subst hxa; exact Or.inl hr.2
      · exact absurd (hr.1 x w0 r0 hxa) hy
  | RF k h | RS k h u | RD k h =>
    obtain ⟨_, _, ho, hw⟩ := hh
    by_cases hxa : x = h
    · subst hxa; exact Or.inl hw
    · exact absurd (ho x w0 r0 hxa) hy

/-- A head message holds a node's never-lent key with any other key. -/
theorem headOK_slot {v w : Nat} {d : St} (hd : HeadOK X A v d w) (hw : w < X.N) (hX : X.ok)
    {x w0 r0 : Nat} (hy : d x w0 r0 ≠ U.none) : d x X.N 0 ≠ U.none := by
  obtain ⟨l, _, _, hout, rows⟩ := hd
  by_cases hx : x ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (rows i hi).2.2.2 X.N 0 (fun h' => Nat.lt_irrefl _ (hb_dom hX h').1)
      (fun h' => Nat.lt_irrefl _ (h'.1 ▸ hw))
  · exact absurd (hout x hx w0 r0) hy

/-- What a message can carry of node `x`: the never-lent key, or a piece
    the free collects (a returned piece, or a lent piece). -/
theorem MI_slot {m : Nat} (hmN : m / B X < X.N) (hX : X.ok)
    (hmi : MI X A scr val rf m ((flow X A scr val rf).dep m))
    {x w0 r0 : Nat} (hy : (flow X A scr val rf).dep m x w0 r0 ≠ U.none) :
    (flow X A scr val rf).dep m x X.N 0 ≠ U.none ∨
    (fragOf X A scr val x m ∧
      ((m % B X = X.N ∧ w0 = src rf (qvOf X (m / B X)) ∧ r0 = qvOf X (m / B X)) ∨
       (m % B X < X.N ∧ w0 = m / B X ∧ r0 = m % B X))) := by
  unfold MI at hmi
  simp only at hmi
  split at hmi
  · rename_i hN
    cases hs : stAt X A scr val (m / B X) with
    | I0 => rw [hs] at hmi; exact Or.inl (headOK_slot hmi hmN hX hy)
    | PC k a h =>
      rw [hs] at hmi; simp only at hmi
      split at hmi
      · exact Or.inl (headOK_slot hmi hmN hX hy)
      · exact absurd (hmi x w0 r0) hy
    | QX k h n =>
      rw [hs] at hmi; simp only at hmi
      split at hmi
      · exact Or.inl (headOK_slot hmi hmN hX hy)
      · exact absurd (hmi x w0 r0) hy
    | IL =>
      rw [hs] at hmi; simp only at hmi
      by_cases hf : 1 ≤ x ∧ x ≤ A ∧ (wvOf A .IL (val (m / B X))).testBit x = false
      · exact Or.inl ((hmi x).1 hf _ _)
      · exact absurd ((hmi x).2 hf w0 r0) hy
    | PA k =>
      rw [hs] at hmi; simp only at hmi
      by_cases hf : 1 ≤ x ∧ x ≤ A ∧ (wvOf A (.PA k) (val (m / B X))).testBit x = false
      · exact Or.inl ((hmi x).1 hf _ _)
      · exact absurd ((hmi x).2 hf w0 r0) hy
    | RD k h =>
      rw [hs] at hmi; simp only at hmi
      by_cases hf : 1 ≤ x ∧ x ≤ A ∧ (wvOf A (.RD k h) (val (m / B X))).testBit x = false
      · exact Or.inl ((hmi x).1 hf _ _)
      · exact absurd ((hmi x).2 hf w0 r0) hy
    | QZ k h ok =>
      rw [hs] at hmi; simp only at hmi
      obtain ⟨_, _, _, hu⟩ := hmi
      by_cases hc : x = h ∧ w0 = src rf (qvOf X (m / B X)) ∧ r0 = qvOf X (m / B X)
      · obtain ⟨rfl, h2, h3⟩ := hc
        exact Or.inr ⟨Or.inr ⟨hN, k, ok, hs⟩, Or.inl ⟨hN, h2, h3⟩⟩
      · exact absurd (hu x w0 r0 hc) hy
    | _ => rw [hs] at hmi; simp only at hmi; exact absurd (hmi x w0 r0) hy
  · rename_i hN
    have hlt : m % B X < X.N := by
      have h1 := Nat.mod_lt m (show 0 < B X by unfold B; omega)
      have h2 : B X = X.N + 1 := rfl
      omega
    split at hmi
    · rename_i x' hl
      obtain ⟨_, _, _, hu⟩ := hmi
      by_cases hc : x = x' ∧ w0 = m / B X ∧ r0 = m % B X
      · obtain ⟨rfl, h2, h3⟩ := hc
        exact Or.inr ⟨Or.inl ⟨hlt, hl⟩, Or.inr ⟨hlt, h2, h3⟩⟩
      · exact absurd (hu x w0 r0 hc) hy
    · exact absurd (hmi x w0 r0) hy

end Kinds

/-! ### Facts about the events below a free -/

section Below
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

theorem HI_start (t : Nat) : HI X A rf (ctl X A scr val t 0) t 0 (initOf A t) := by
  show HI X A rf (start scr t) t 0 (initOf A t)
  unfold start; split
  · rename_i ht0; subst ht0; simp only [HI]; intro b w r; unfold initOf; simp
  · rename_i ht0
    have : Emp (initOf A t) := fun b w r => by unfold initOf; simp [ht0]
    rcases begin_cases (scr := scr) t 0 with h | h | h <;> rw [h] <;> exact this

/-- At a cut whose events are justified, each thread's holding meets its
    state's invariant. -/
theorem hold_HI {cc : Nat → Nat} (hc : Closed X cc) (hg : ∀ e, inCut X cc e → Good X A scr val rf e)
    {t : Nat} (ht : t < X.nt) :
    HI X A rf (ctl X A scr val t (cc t)) t (cc t) (hold X (flow X A scr val rf) cc t) := by
  have hX := G.hX
  unfold hold
  split
  · rename_i h0; rw [h0]; exact HI_start G t
  · rename_i h0
    have hl : cc t - 1 < X.len t := by have := hc.le t; omega
    have heN := hX.id_lt t _ ht hl
    have hin : inCut X cc (X.id t (cc t - 1)) :=
      ⟨heN, by rw [hX.th_id t _ ht hl, hX.ix_id t _ ht hl]; omega⟩
    have := (hg _ hin).2.1
    unfold HInv at this
    rw [hX.th_id t _ ht hl, hX.ix_id t _ ht hl, show cc t - 1 + 1 = cc t by omega] at this
    exact this

theorem hb_prev {e : Nat} (he : e < X.N) (hi : X.ix e ≠ 0) : X.hb (prevE X e) e := by
  have hX := G.hX
  have ht := hX.th_lt e he
  have hl : X.ix e - 1 < X.len (X.th e) := by have := hX.ix_lt e he; omega
  apply Relation.TransGen.single
  refine ⟨hX.id_lt _ _ ht hl, he, Or.inl ⟨hX.th_id _ _ ht hl, ?_⟩⟩
  unfold prevE; rw [hX.ix_id _ _ ht hl]; omega

/-- What an event needs from the events before it. -/
theorem ready_of {e : Nat} (he : e < X.N) (hg : ∀ e', X.hb e' e → Good X A scr val rf e') :
    HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e) ∧
    (∀ m ∈ wdOf X A scr val rf e, MI X A scr val rf m ((flow X A scr val rf).dep m)) ∧
    Charter.valid (inp X A scr val rf e) := by
  have hX := G.hX
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · unfold Flow.pre; split
    · rename_i h0; unfold HInv; rw [h0]; exact HI_start G _
    · rename_i h0
      have := (hg _ (hb_prev G he h0)).2.1
      unfold HInv at this ⊢
      have ht := hX.th_lt e he
      have hl : X.ix e - 1 < X.len (X.th e) := by have := hX.ix_lt e he; omega
      unfold prevE at this
      rw [hX.th_id _ _ ht hl, hX.ix_id _ _ ht hl, show X.ix e - 1 + 1 = X.ix e by omega] at this
      exact this
  · have hg' := (hg _ (wd_hb G he hm)).2.2 (m % B X) (Nat.mod_lt _ (by unfold B; omega))
    rw [← msg_eq] at hg'; exact hg'
  · rw [← inS_eq G he]
    exact inS_valid G.hX (flow_wf G) he (fun x _ hx => (hg x hx).1.1)

omit G in
/-- A free withdraws every collectable message. -/
theorem mem_wd_of_collects {c m : Nat} (hm : m < X.N * B X) (h : collects X A scr val rf c m) :
    m ∈ wdOf X A scr val rf c := by
  obtain ⟨k, x, hs, _⟩ := id h
  unfold wdOf; rw [hs]
  by_cases hsm : m ∈ srcMain X rf c
  · exact List.mem_append_left _ hsm
  · apply List.mem_append_right
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hm, h, hsm⟩

/-- A returned or lent piece of `x`, sent before a free of `x` and not
    taken, is collected by that free, unless an earlier free withdrew it. -/
theorem collected {c x k : Nat} (hs : stAt X A scr val c = .RD k x) {m : Nat}
    (hm : m < X.N * B X) (hmc : X.hb (m / B X) c)
    (hnot : ∀ e, e < X.N → X.hb e c → m ∉ wdOf X A scr val rf e)
    (hf : fragOf X A scr val x m) (hnt : ¬ taken X A scr val rf m) :
    m ∈ wdOf X A scr val rf c := by
  have hX := G.hX
  let P : Nat → Prop := fun c' => isColl X A scr val x c' ∧ X.hb c' c ∧ X.hb (m / B X) c'
  have none : ∀ n c', X.rank c' = n → P c' → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
    intro c' hr hP
    by_cases h3 : ∃ c3, isColl X A scr val x c3 ∧ X.hb c3 c' ∧ X.hb (m / B X) c3
    · obtain ⟨c3, i3, b3, a3⟩ := h3
      exact ih _ (hr ▸ rank_hb hX b3) c3 rfl ⟨i3, Relation.TransGen.trans b3 hP.2.1, a3⟩
    · obtain ⟨k', hk'⟩ := hP.1
      have hcol : collects X A scr val rf c' m := ⟨k', x, hk', hf, hP.2.2, hnt, h3⟩
      exact hnot c' (hb_dom hX hP.2.1).1 hP.2.1 (mem_wd_of_collects hm hcol)
  have hcol : collects X A scr val rf c m :=
    ⟨k, x, hs, hf, hmc, hnt, fun ⟨c', i', b', a'⟩ => none _ c' rfl ⟨i', b', a'⟩⟩
  exact mem_wd_of_collects hm hcol

end Below

/-! ### A pop's view of the list -/

section QXFacts
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

/-- A successful pop of `h` swings the head to a different node `n`, which
    the message it read held with its never-lent key. -/
theorem qx_list {e : Nat} (he : e < X.N) {k h n : Nat} (hs : stAt X A scr val e = .QX k h n)
    (hv : val e = h)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hsrc : ∀ m ∈ wdOf X A scr val rf e,
      MI X A scr val rf m ((flow X A scr val rf).dep m))
    (hval : Charter.valid (inp X A scr val rf e)) :
    ∃ w, rf e = some w ∧ Vals ((flow X A scr val rf).dep (mainM X w)) h (some n) ∧ n ≠ h ∧
      (n ≠ 0 → (flow X A scr val rf).dep (mainM X w) n X.N 0 ≠ U.none) := by
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, a2, ⟨⟨v0, hu0⟩, hun⟩, hvn⟩ := hp
  have hr : isRd (stAt X A scr val e) = true := by rw [hs]; rfl
  obtain ⟨w, hw⟩ := rmw_src G he hr (by rw [hs]; simp [isWr, hv])
  have hwN : w < X.N := G.rf_lt _ _ hw
  have hX := G.hX
  have hwd : wdOf X A scr val rf e = [mainM X w] := by
    unfold wdOf; rw [hs]; simp only [hv, ite_true]; unfold srcMain; rw [hw]
  have hc : cellAt X A scr val e = some (0, 0) := by unfold cellAt; rw [hs]; rfl
  have hH := head_msg G he hr hc hw (hsrc _ (by rw [hwd]; exact List.mem_singleton_self _))
  rw [hv] at hH
  have hJ : inp X A scr val rf e =
      Charter.join (Flow.pre X (flow X A scr val rf) e) ((flow X A scr val rf).dep (mainM X w)) := by
    rw [inp_eq G he, hwd, big_cons, big_nil, Charter.unit]
  rw [hJ] at hval
  obtain ⟨l, nd, h0, hout, rows⟩ := hH
  cases l with
  | nil => simp at h0; omega
  | cons x l1 =>
  simp only [List.getD_cons_zero] at h0
  subst h0
  have hxl : x ∉ l1 := (List.nodup_cons.1 nd).1
  obtain ⟨_, _, xv, xk⟩ := rows 0 (by simp)
  simp only [List.getElem_cons_zero, List.getD_cons_succ] at xv xk
  have xN : (flow X A scr val rf).dep (mainM X w) x X.N 0 ≠ U.none :=
    xk X.N 0 (fun h' => Nat.lt_irrefl _ (hb_dom hX h').1) (fun h' => Nat.lt_irrefl _ (h'.1 ▸ hwN))
  have hn : n = l1.getD 0 0 := by
    obtain ⟨u, hu⟩ := U_one_of xN (fun h' => valid_slot hval x X.N 0 (by
      rw [join_apply, h']; cases Flow.pre X (flow X A scr val rf) e x X.N 0 <;> rfl))
    have e1 := join_one_left hval hu0
    have e2 := join_one_right hval hu
    have := valid_agree hval e1 e2
    rw [xv _ _ _ hu] at this
    have := hvn _ _ _ hu0
    simp_all
  refine ⟨w, hw, hn ▸ xv, ?_, fun hn0 => ?_⟩
  · intro hnx
    cases l1 with
    | nil => simp at hn; omega
    | cons y l2 => simp at hn; exact hxl (by rw [← hnx, hn]; exact List.mem_cons_self ..)
  · cases l1 with
    | nil => simp at hn; exact absurd hn hn0
    | cons y l2 =>
      simp only [List.getD_cons_zero] at hn
      subst hn
      obtain ⟨_, _, _, ck⟩ := rows 1 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ck
      exact ck X.N 0 (fun h' => Nat.lt_irrefl _ (hb_dom hX h').1) (fun h' => Nat.lt_irrefl _ (h'.1 ▸ hwN))

end QXFacts

/-! ### The free: nobody writes the freed node to the head after its pop -/

section Free
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

omit G in
theorem recl_owns {s : Ctl} {t j k x : Nat} {y : St} (hh : HI X A rf s t j y) (hr : Recl k x s) :
    y x X.N 0 ≠ U.none := by
  rcases hr with rfl | rfl | ⟨u, rfl⟩ | rfl
  · simp only [HI, ite_true] at hh; exact hh.2.2.2.2
  · exact hh.2.2.2
  · exact hh.2.2.2
  · exact hh.2.2.2

omit G in
theorem recl_not_PC {k x k' a h : Nat} (hr : Recl k x (.PC k' a h)) : False := by
  rcases hr with h1 | h1 | ⟨u, h1⟩ | h1 <;> cases h1

omit G in
theorem recl_not_QX {k x k' h n : Nat} (hr : Recl k x (.QX k' h n)) : False := by
  rcases hr with h1 | h1 | ⟨u, h1⟩ | h1 <;> cases h1

/-- A head write of `x` that is at or after (in modification order) the
    pop of `x` that a free follows cannot happen before the free: the
    freeing thread owned `x` from that pop to the free, and the write
    needed `x` too. -/
theorem no_rewrite {c k x ip n : Nat} (hcN : c < X.N) (hx1 : 1 ≤ x)
    (hg : ∀ e, X.hb e c → Good X A scr val rf e)
    (hip : ip < X.ix c) (hqx : ctl X A scr val (X.th c) ip = .QX k x n)
    (hpv : val (X.id (X.th c) ip) = x)
    (hrec : ∀ i', ip < i' → i' ≤ X.ix c → Recl k x (ctl X A scr val (X.th c) i'))
    {w0 : Nat} (hw0N : w0 < X.N) (hw0c : X.hb w0 c)
    (hwr : (∃ k' a h', stAt X A scr val w0 = .PC k' a h' ∧ val w0 = h' ∧ a = x) ∨
      (∃ k' h' n', stAt X A scr val w0 = .QX k' h' n' ∧ val w0 = h' ∧ n' = x))
    (hpw : w0 = X.id (X.th c) ip ∨ mo (X.id (X.th c) ip) w0) : False := by
  have hX := G.hX
  have hT := hX.th_lt c hcN
  have hl : ip < X.len (X.th c) := by have := hX.ix_lt c hcN; omega
  have pN := hX.id_lt _ _ hT hl
  have pth := hX.th_id _ _ hT hl
  have pix := hX.ix_id _ _ hT hl
  have pst : stAt X A scr val (X.id (X.th c) ip) = .QX k x n := by
    unfold stAt; rw [pth, pix]; exact hqx
  have hpc : X.hb (X.id (X.th c) ip) c :=
    Relation.TransGen.single ⟨pN, hcN, Or.inl ⟨pth, by rw [pix]; exact hip⟩⟩
  have hgp : ∀ e', X.hb e' (X.id (X.th c) ip) → Good X A scr val rf e' :=
    fun e' h' => hg e' (Relation.TransGen.trans h' hpc)
  have hgw : ∀ e', X.hb e' w0 → Good X A scr val rf e' :=
    fun e' h' => hg e' (Relation.TransGen.trans h' hw0c)
  rcases hpw with rfl | hmo
  · -- the pop itself wrote `x`: its next node would be itself
    rcases hwr with ⟨k', a, h', hs', _, _⟩ | ⟨k', h', n', hs', hv', hn'⟩
    · rw [pst] at hs'; cases hs'
    · rw [pst] at hs'; cases hs'
      obtain ⟨r1, r2, r3⟩ := ready_of G pN hgp
      obtain ⟨_, _, _, hne, _⟩ := qx_list G pN pst hpv r1 r2 r3
      exact hne hn'
  · -- a later head write of `x` happens after the pop
    have hrd : isRd (stAt X A scr val w0) = true := by
      rcases hwr with ⟨k', a, h', hs', _⟩ | ⟨k', h', n', hs', _⟩ <;> rw [hs'] <;> rfl
    have hwr' : isWr (stAt X A scr val w0) (val w0) = true := by
      rcases hwr with ⟨k', a, h', hs', hv', _⟩ | ⟨k', h', n', hs', hv', _⟩ <;> rw [hs'] <;> simp [isWr, hv']
    have hpw0 := rmw_hb G _ w0 rfl hw0N hrd hwr' _ hmo
    obtain ⟨C0, hC, cin, fr, _⟩ := below_cut X hX w0 w0 hw0N hw0N
    have fe := fr (hb_irrefl hX w0)
    have hgC : ∀ e, inCut X C0 e → Good X A scr val rf e := fun e he =>
      hgw e (by rcases ((cin e he.1).mp he).2 with h | h <;> exact h)
    have V := cut_valid hX (flow_wf G) _ C0 rfl hC (fun e he => (hgC e he).1.1)
    -- the freeing thread is between its pop and its free
    have pin : X.ix (X.id (X.th c) ip) < C0 (X.th c) := by
      have := ((cin _ pN).mpr ⟨pN, Or.inl hpw0⟩).2; rw [pth] at this; exact this
    rw [pix] at pin
    have cout : C0 (X.th c) ≤ X.ix c := by
      apply Nat.le_of_not_lt; intro h'
      have : inCut X C0 c := ⟨hcN, h'⟩
      rcases ((cin c hcN).mp this).2 with h | h <;>
        exact hb_irrefl hX c (Relation.TransGen.trans h hw0c)
    have hrT := hrec _ pin cout
    have own := recl_owns (hold_HI G hC hgC hT) hrT
    have thne : X.th w0 ≠ X.th c := by
      intro h'
      have : stAt X A scr val w0 = ctl X A scr val (X.th c) (C0 (X.th c)) := by
        unfold stAt; rw [h']; rw [h'] at fe; rw [fe]
      rw [this] at hrd
      rcases hwr with ⟨k', a, h'', hs', _⟩ | ⟨k', h'', n', hs', _⟩
      · rw [show stAt X A scr val w0 = ctl X A scr val (X.th c) (C0 (X.th c)) from this] at hs'
        rw [hs'] at hrT; exact recl_not_PC hrT
      · rw [show stAt X A scr val w0 = ctl X A scr val (X.th c) (C0 (X.th c)) from this] at hs'
        rw [hs'] at hrT; exact recl_not_QX hrT
    have hold0 : hold X (flow X A scr val rf) C0 (X.th w0) = Flow.pre X (flow X A scr val rf) w0 := by
      simp only [hold, Flow.pre, fe]
    obtain ⟨r1, r2, r3⟩ := ready_of G hw0N hgw
    rcases hwr with ⟨k', a, h', hs', hv', rfl⟩ | ⟨k', h', n', hs', hv', rfl⟩
    · have hp := hpre_st G r1
      rw [hs'] at hp; simp only [HI] at hp
      have : hold X (flow X A scr val rf) C0 (X.th w0) a X.N 0 ≠ U.none := by
        rw [hold0]; exact hp.2.2.1 _ _
      exact sep_hold V hT (hX.th_lt w0 hw0N) (Ne.symm thne) own this
    · obtain ⟨wq, hwq, _, _, hrow⟩ := qx_list G hw0N hs' hv' r1 r2 r3
      have hm := hrow (by omega)
      have hwd : mainM X wq ∈ wdOf X A scr val rf w0 := by
        unfold wdOf; rw [hs']; simp only [hv', ite_true]; unfold srcMain; rw [hwq]
        exact List.mem_singleton_self _
      have wqN : wq < X.N := G.rf_lt _ _ hwq
      have hact : active X (flow X A scr val rf) C0 (mainM X wq) = (flow X A scr val rf).dep (mainM X wq) := by
        unfold active
        rw [if_pos]
        refine ⟨?_, fun ⟨e, he, hm'⟩ => ?_⟩
        · show inCut X C0 (mainM X wq / B X)
          rw [main_div]
          exact (cin wq wqN).mpr ⟨wqN, Or.inl (src_hb G hw0N hrd hwq)⟩
        · have := wd_once G he.1 hw0N hm' hwd
          subst this
          rcases ((cin e he.1).mp he).2 with h | h <;> exact hb_irrefl hX e h
      exact sep_active V hT (main_lt wqN) own (by rw [hact]; exact hm)


omit G in
/-- Only thread `u` writes hazard slot `u`, by `QC` or `QZ`. -/
theorem hp_writer {w u : Nat} (hw : isWr (stAt X A scr val w) (val w) = true)
    (hc : cellAt X A scr val w = some (0, 2 + u)) :
    X.th w = u ∧ ((∃ k h, stAt X A scr val w = .QC k h) ∨ ∃ k h ok, stAt X A scr val w = .QZ k h ok) := by
  unfold cellAt at hc
  cases hs : stAt X A scr val w <;> rw [hs] at hw hc <;>
    simp_all [accOf, headA, LA, hpA, nextA, isWr] <;> omega

omit G in
/-- The validating load's fence and hazard store, two and one steps back. -/
theorem qv_back {t i k h : Nat} (hc : ctl X A scr val t i = .QV k h) :
    2 ≤ i ∧ ctl X A scr val t (i - 1) = .QF k h ∧ ctl X A scr val t (i - 2) = .QC k h := by
  obtain ⟨j, rfl, h1⟩ := ctl_pred hc (by
    rcases start_cases (scr := scr) t with h' | h' | h' | h' <;> rw [h'] <;> simp)
  have a := inv_QV h1
  obtain ⟨j', rfl, h2⟩ := ctl_pred a (by
    rcases start_cases (scr := scr) t with h' | h' | h' | h' <;> rw [h'] <;> simp)
  have b := (inv_QF h2)
  exact ⟨by omega, by simpa using a, by simpa using b⟩

/-- The two places a reader's piece and a free meet: either the free's scan
    saw the reader's hazard (then the reader returned its piece before the
    free), or the reader's validating load saw the pop, or a later head write. -/
theorem reader_sees {c k x ip n : Nat} (hcN : c < X.N) (hs : stAt X A scr val c = .RD k x)
    (hnt : 1 ≤ X.nt) (hip : ip + X.nt + 1 < X.ix c)
    (hqx : ctl X A scr val (X.th c) ip = .QX k x n) (hpv : val (X.id (X.th c) ip) = x)
    {r1 w0 k' : Nat} (hr1N : r1 < X.N) (hrs : stAt X A scr val r1 = .QV k' x) (hrv : val r1 = x)
    (hrf : rf r1 = some w0) (hth : X.th r1 ≠ X.th c)
    (hafter : ∀ e, e < X.N → X.th e = X.th r1 → X.ix r1 + 3 ≤ X.ix e → ¬ X.hb e c) :
    w0 = X.id (X.th c) ip ∨ mo (X.id (X.th c) ip) w0 := by
  have hX := G.hX
  set_option linter.unusedVariables false in
  have hT := hX.th_lt c hcN
  have hJ := hX.ix_lt c hcN
  have ev : ∀ t j, t < X.nt → j < X.len t → X.id t j < X.N ∧ X.th (X.id t j) = t ∧ X.ix (X.id t j) = j :=
    fun t j ht hj => ⟨hX.id_lt t j ht hj, hX.th_id t j ht hj, hX.ix_id t j ht hj⟩
  have stEv : ∀ t j, t < X.nt → j < X.len t → stAt X A scr val (X.id t j) = ctl X A scr val t j := by
    intro t j ht hj; unfold stAt; rw [hX.th_id t j ht hj, hX.ix_id t j ht hj]
  -- the collector's side
  have hcRD : ctl X A scr val (X.th c) (X.ix c) = .RD k x := hs
  obtain ⟨_, hfc, hscan⟩ := scan_of_RD hcRD hnt
  have tr := hX.th_lt r1 hr1N
  obtain ⟨pN, pth, pix⟩ := ev (X.th c) ip hT (by omega)
  obtain ⟨fN, fth, fix⟩ := ev (X.th c) (X.ix c - X.nt - 1) hT (by omega)
  obtain ⟨sN, sth, six⟩ := ev (X.th c) (X.ix c - X.nt + X.th r1) hT (by omega)
  obtain ⟨sst, sv⟩ := hscan (X.th r1) tr
  -- the reader's side
  have hrc : ctl X A scr val (X.th r1) (X.ix r1) = .QV k' x := hrs
  obtain ⟨i2, hqf, hqc⟩ := qv_back hrc
  have hri := hX.ix_lt r1 hr1N
  obtain ⟨clN, clth, clix⟩ := ev (X.th r1) (X.ix r1 - 2) tr (by omega)
  obtain ⟨gN, gth, gix⟩ := ev (X.th r1) (X.ix r1 - 1) tr (by omega)
  have acc_cl : X.acc (X.id (X.th r1) (X.ix r1 - 2)) = some (hpA (X.th r1) true) := by
    rw [G.acc _ clN, stEv _ _ tr (by omega), clth, hqc]; rfl
  have acc_s : X.acc (X.id (X.th c) (X.ix c - X.nt + X.th r1)) = some (hpA (X.th r1) false) := by
    rw [G.acc _ sN, stEv _ _ hT (by omega), sth, sst]; rfl
  have acc_p : X.acc (X.id (X.th c) ip) = some (headA true) := by
    rw [G.acc _ pN, stEv _ _ hT (by omega), pth, hqx]; rfl
  have acc_r : X.acc r1 = some (headA false) := by rw [G.acc _ hr1N, hrs]; rfl
  have po : ∀ t a b, t < X.nt → a < b → b < X.len t → X.po (X.id t a) (X.id t b) := by
    intro t a b ht hab hb
    exact ⟨by rw [hX.th_id t a ht (by omega), hX.th_id t b ht hb],
      by rw [hX.ix_id t a ht (by omega), hX.ix_id t b ht hb]; exact hab⟩
  have rr : X.id (X.th r1) (X.ix r1) = r1 := hX.id_th r1 hr1N
  have d := dekker G.fences clN gN hr1N pN fN sN
    (by show isFence (stAt X A scr val _) = true; rw [stEv _ _ tr (by omega), hqf]; rfl)
    (by show isFence (stAt X A scr val _) = true; rw [stEv _ _ hT (by omega), hfc]; rfl)
    (fun h' => hth (by rw [← gth, h', fth]))
    (po _ _ _ tr (by omega) (by omega))
    (by have := po (X.th r1) (X.ix r1 - 1) (X.ix r1) tr (by omega) hri; rwa [rr] at this)
    (po _ _ _ hT (by omega) (by omega))
    (po _ _ _ hT (by omega) (by omega))
    ⟨_, _, acc_cl, rfl, rfl, acc_s, rfl, rfl, rfl, rfl⟩
    ⟨_, _, acc_p, rfl, rfl, acc_r, rfl, rfl, rfl, rfl⟩
  rcases d with ⟨w', hw', hcw⟩ | ⟨w', hw', hpw⟩
  · -- the scan saw the hazard store or a later one
    exfalso
    have hrdS : isRd (stAt X A scr val (X.id (X.th c) (X.ix c - X.nt + X.th r1))) = true := by
      rw [stEv _ _ hT (by omega), sst]; rfl
    obtain ⟨w'N, wcell, wwr, wval⟩ := src_cell G sN hrdS hw'
    rcases hcw with rfl | hmo
    · apply sv
      rw [wval, stEv _ _ tr (by omega), hqc]; rfl
    · have cellS : cellAt X A scr val (X.id (X.th c) (X.ix c - X.nt + X.th r1)) = some (0, 2 + X.th r1) := by
        unfold cellAt; rw [sth, stEv _ _ hT (by omega), sst]; rfl
      obtain ⟨wth, wkind⟩ := hp_writer wwr (wcell.trans cellS)
      -- `w'` is a later store of the reader's thread
      have hne : w' ≠ X.id (X.th r1) (X.ix r1 - 2) := fun h' => G.mo_asym _ _ hmo (h' ▸ hmo)
      have hlt : X.ix r1 - 2 < X.ix w' := by
        rcases Nat.lt_trichotomy (X.ix w') (X.ix r1 - 2) with h' | h' | h'
        · exfalso
          have ⟨a1, a2, _⟩ := G.mo_dom _ _ hmo
          have := G.mo_po _ _ a2 a1 (G.mo_dom _ _ hmo).2.2.symm ⟨by rw [wth, clth], by rw [clix]; exact h'⟩
          exact G.mo_asym _ _ hmo this
        · exfalso; apply hne; rw [← hX.id_th w' w'N, wth, h']
        · exact h'
      have hge : X.ix r1 + 3 ≤ X.ix w' := by
        have wst : stAt X A scr val w' = ctl X A scr val (X.th r1) (X.ix w') := by unfold stAt; rw [wth]
        have c1 : ctl X A scr val (X.th r1) (X.ix r1 + 1) = .QN k' x := by
          rw [ctl_succ, rr, hrc]; simp [next, hrv]
        have c2 : ∃ n', ctl X A scr val (X.th r1) (X.ix r1 + 2) = .QX k' x n' := by
          rw [show X.ix r1 + 2 = (X.ix r1 + 1) + 1 by omega, ctl_succ, c1]; exact ⟨_, rfl⟩
        apply Nat.le_of_not_lt; intro hlt'
        have bad : ∀ s : Ctl,
            ((∃ k h, s = .QC k h) ∨ ∃ k h ok, s = .QZ k h ok) → s = .QF k' x ∨ s = .QV k' x ∨
              s = .QN k' x ∨ (∃ n', s = .QX k' x n') → False := by
          rintro s (⟨k1, h1, rfl⟩ | ⟨k1, h1, o1, rfl⟩) (h2 | h2 | h2 | ⟨n2, h2⟩) <;> cases h2
        rw [wst] at wkind
        rcases (show X.ix w' = X.ix r1 - 1 ∨ X.ix w' = X.ix r1 ∨ X.ix w' = X.ix r1 + 1 ∨
            X.ix w' = X.ix r1 + 2 by omega) with h | h | h | h <;> rw [h] at wkind
        · exact bad _ wkind (Or.inl hqf)
        · exact bad _ wkind (Or.inr (Or.inl hrc))
        · exact bad _ wkind (Or.inr (Or.inr (Or.inl c1)))
        · obtain ⟨n', c2⟩ := c2; exact bad _ wkind (Or.inr (Or.inr (Or.inr ⟨n', c2⟩)))
      exact hafter w' w'N wth hge (Relation.TransGen.trans (src_hb G sN hrdS hw')
        (Relation.TransGen.single ⟨sN, hcN, Or.inl ⟨sth, by rw [six]; omega⟩⟩))
  · rw [hrf] at hw'; cases hw'
    exact hpw


/-- The freeing thread's own later validating load reads the pop or a
    later head write (read coherence). -/
theorem self_sees {c k x ip n : Nat} (hcN : c < X.N) (hip : ip < X.ix c)
    (hqx : ctl X A scr val (X.th c) ip = .QX k x n) (hpv : val (X.id (X.th c) ip) = x)
    {r0 w0 k' : Nat} (hr0N : r0 < X.N) (hrs : stAt X A scr val r0 = .QV k' x)
    (hrf : rf r0 = some w0) (hth : X.th r0 = X.th c) (hlt : X.ix c < X.ix r0) :
    w0 = X.id (X.th c) ip ∨ mo (X.id (X.th c) ip) w0 := by
  have hX := G.hX
  have hT := hX.th_lt c hcN
  have hl : ip < X.len (X.th c) := by have := hX.ix_lt c hcN; omega
  have pN := hX.id_lt _ _ hT hl
  have pth := hX.th_id _ _ hT hl
  have pix := hX.ix_id _ _ hT hl
  have pst : stAt X A scr val (X.id (X.th c) ip) = .QX k x n := by
    unfold stAt; rw [pth, pix]; exact hqx
  have hpr : X.hb (X.id (X.th c) ip) r0 :=
    Relation.TransGen.single ⟨pN, hr0N, Or.inl ⟨by rw [pth, hth], by rw [pix]; omega⟩⟩
  have hrd : isRd (stAt X A scr val r0) = true := by rw [hrs]; rfl
  obtain ⟨w0N, wcell, wwr, _⟩ := src_cell G hr0N hrd hrf
  by_cases heq : w0 = X.id (X.th c) ip
  · exact Or.inl heq
  · right
    have awp : AW X A scr val (X.id (X.th c) ip) := ⟨pN, by rw [pst]; simp [isWr, hpv]⟩
    have aww : AW X A scr val w0 := ⟨w0N, wwr⟩
    have cp : cellAt X A scr val (X.id (X.th c) ip) = cellAt X A scr val w0 := by
      rw [wcell]; unfold cellAt; rw [pst, hrs]; rfl
    rcases G.mo_total _ _ awp aww cp (Ne.symm heq) with h | h
    · exact h
    · exact (G.coh r0 w0 _ hr0N hrf h hpr).elim

/-- A load of the head that read `x ≠ 0` read a push of `x` or a pop that
    left `x` on top. -/
theorem writer_of {r w x : Nat} (hrN : r < X.N) (hrd : isRd (stAt X A scr val r) = true)
    (hc : cellAt X A scr val r = some (0, 0)) (hrf : rf r = some w) (hv : val r = x) (hx : x ≠ 0) :
    (∃ k' a h', stAt X A scr val w = .PC k' a h' ∧ val w = h' ∧ a = x) ∨
    (∃ k' h' n', stAt X A scr val w = .QX k' h' n' ∧ val w = h' ∧ n' = x) := by
  obtain ⟨hk, hval⟩ := head_src G hrN hrd hc hrf
  rcases hk with h | ⟨k', a, h', h, hh⟩ | ⟨k', h', n', h, hh⟩
  · rw [h] at hval; exact absurd (hv ▸ hval) hx
  · rw [h] at hval; exact Or.inl ⟨k', a, h', h, hh, by rw [← hv, hval]; rfl⟩
  · rw [h] at hval; exact Or.inr ⟨k', h', n', h, hh, by rw [← hv, hval]; rfl⟩

/-- A validating load of a nonzero address read some head write. -/
theorem qv_src {r k h : Nat} (hrN : r < X.N) (hrs : stAt X A scr val r = .QV k h) (hv : val r = h)
    (h0 : h ≠ 0) : ∃ w, rf r = some w := by
  rcases G.rd r hrN (by rw [hrs]; rfl) with ⟨_, h'⟩ | ⟨w, hw, _⟩
  · exact absurd (hv ▸ h') h0
  · exact ⟨w, hw⟩


omit G in
theorem join_ne_left {x y : St} {a w r : Nat} (h : x a w r ≠ U.none) : Charter.join x y a w r ≠ U.none := by
  rw [join_apply]; cases hx : x a w r <;> cases hy : y a w r <;> simp_all [U.join]

omit G in
theorem join_ne_right {x y : St} {a w r : Nat} (h : y a w r ≠ U.none) : Charter.join x y a w r ≠ U.none := by
  rw [Charter.comm]; exact join_ne_left h

omit G in
theorem big_ne_of_mem {α : Type} {l : List α} {g : α → St} {i : α} (hi : i ∈ l) {a w r : Nat}
    (h : g i a w r ≠ U.none) : big l g a w r ≠ U.none := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [big_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · exact join_ne_left h
    · exact join_ne_right (ih hi')

/-- Completeness: when a free runs, every piece of the node is in its
    hands: its own, the allocator's, or in a message it collects. -/
theorem complete {c k x : Nat} (hcN : c < X.N) (hs : stAt X A scr val c = .RD k x)
    (hg : ∀ e, X.hb e c → Good X A scr val rf e) (w0 r0 : Nat) :
    inp X A scr val rf c x w0 r0 ≠ U.none := by
  intro hn
  obtain ⟨hpre, _, _⟩ := ready_of G hcN hg
  have hp := hpre_st G hpre; rw [hs] at hp; simp only [HI] at hp
  obtain ⟨hx1, hxA, _, hown⟩ := hp
  have hX := G.hX
  have hT := hX.th_lt c hcN
  have hnt : 1 ≤ X.nt := by omega
  have hcRD : ctl X A scr val (X.th c) (X.ix c) = .RD k x := hs
  obtain ⟨ip, n, hipJ, hqx, hpv, hrec⟩ := recl_back (X.ix c) (Or.inr (Or.inr (Or.inr hcRD)))
  obtain ⟨hJ1, hfc, hscan⟩ := scan_of_RD hcRD hnt
  have hip : ip + X.nt + 1 < X.ix c := by
    apply Nat.lt_of_not_le; intro hle
    by_cases h1 : ip = X.ix c - X.nt - 1
    · rw [h1, hfc] at hqx; cases hqx
    · have e1 : ip = X.ix c - X.nt + (ip - (X.ix c - X.nt)) := by omega
      have hu : ip - (X.ix c - X.nt) < X.nt := by omega
      rw [e1, (hscan _ hu).1] at hqx; cases hqx
  have inp_pre : Flow.pre X (flow X A scr val rf) c x w0 r0 ≠ U.none → False := fun h =>
    (by rw [inp_eq G hcN]; exact join_ne_left h : inp X A scr val rf c x w0 r0 ≠ U.none) hn
  have inp_wd : ∀ m ∈ wdOf X A scr val rf c, (flow X A scr val rf).dep m x w0 r0 ≠ U.none → False :=
    fun m hm h => (by rw [inp_eq G hcN]; exact join_ne_right (big_ne_of_mem hm h) :
      inp X A scr val rf c x w0 r0 ≠ U.none) hn
  obtain ⟨C, hC, cin, fr, _⟩ := below_cut X hX c c hcN hcN
  have fe := fr (hb_irrefl hX c)
  have inC : ∀ e, inCut X C e → X.hb e c := fun e he => by
    rcases ((cin e he.1).mp he).2 with h | h <;> exact h
  have toC : ∀ e, e < X.N → X.hb e c → inCut X C e := fun e heN h => (cin e heN).mpr ⟨heN, Or.inl h⟩
  have hgC : ∀ e, inCut X C e → Good X A scr val rf e := fun e he => hg e (inC e he)
  have V := cut_valid hX (flow_wf G) _ C rfl hC (fun e he => (hgC e he).1.1)
  have holdT : hold X (flow X A scr val rf) C (X.th c) = Flow.pre X (flow X A scr val rf) c := by
    simp only [hold, Flow.pre, fe]
  have ownT : hold X (flow X A scr val rf) C (X.th c) x X.N 0 ≠ U.none := by rw [holdT]; exact hown
  have fin : ∀ w1, X.hb w1 c →
      ((∃ k' a h', stAt X A scr val w1 = .PC k' a h' ∧ val w1 = h' ∧ a = x) ∨
        (∃ k' h' n', stAt X A scr val w1 = .QX k' h' n' ∧ val w1 = h' ∧ n' = x)) →
      (w1 = X.id (X.th c) ip ∨ mo (X.id (X.th c) ip) w1) → False := fun w1 hw1 hwr hpw =>
    no_rewrite G hcN hx1 hg hipJ hqx hpv hrec (hb_dom hX hw1).1 hw1 hwr hpw
  have qvRd : ∀ r k' h', stAt X A scr val r = .QV k' h' → isRd (stAt X A scr val r) = true :=
    fun r k' h' h => by rw [h]; rfl
  have qvCell : ∀ r k' h', stAt X A scr val r = .QV k' h' → cellAt X A scr val r = some (0, 0) :=
    fun r k' h' h => by unfold cellAt; rw [h]; rfl
  rcases located G hC (fun e he => (hgC e he).1.1) hx1 hxA hnt (w := w0) (r := r0) with
    ⟨t, ht, hh⟩ | ⟨m, hm, ha⟩
  · -- a thread holds it
    by_cases htT : t = X.th c
    · subst htT; rw [holdT] at hh; exact inp_pre hh
    · rcases HI_slot (hold_HI G hC hgC ht) hx1 hxA hh with h1 | ⟨i, k', hi1, hi2, hqv, hvv, hw0, hr0⟩
      · exact sep_hold V ht hT htT h1 ownT
      · have hlen : i < X.len t := by have := hC.le t; omega
        have r1N := hX.id_lt t i ht hlen
        have r1th := hX.th_id t i ht hlen
        have r1ix := hX.ix_id t i ht hlen
        have hrs : stAt X A scr val (X.id t i) = .QV k' x := by unfold stAt; rw [r1th, r1ix]; exact hqv
        obtain ⟨w1, hw1⟩ := qv_src G r1N hrs hvv (by omega)
        have r1c : X.hb (X.id t i) c := inC _ ⟨r1N, by rw [r1th, r1ix]; exact hi1⟩
        have hw1c : X.hb w1 c := Relation.TransGen.trans (src_hb G r1N (qvRd _ _ _ hrs) hw1) r1c
        have hafter : ∀ e, e < X.N → X.th e = X.th (X.id t i) → X.ix (X.id t i) + 3 ≤ X.ix e →
            ¬ X.hb e c := fun e heN he1 he2 hbe => by
          have := (toC e heN hbe).2; rw [he1, r1th] at this; rw [r1ix] at he2; omega
        have := reader_sees G hcN hs hnt hip hqx hpv r1N hrs hvv hw1 (by rw [r1th]; exact htT) hafter
        exact fin w1 hw1c (writer_of G r1N (qvRd _ _ _ hrs) (qvCell _ _ _ hrs) hw1 hvv (by omega)) this
  · -- a message in transit carries it
    unfold active at ha
    split at ha
    · rename_i hact
      obtain ⟨hmsrc, hnw⟩ := hact
      have hmc : X.hb (m / B X) c := inC _ hmsrc
      have hmi : MI X A scr val rf m ((flow X A scr val rf).dep m) := by
        have := (hg _ hmc).2.2 (m % B X) (Nat.mod_lt _ (by unfold B; omega))
        rwa [← msg_eq] at this
      rcases MI_slot hmsrc.1 hX hmi ha with h1 | ⟨hf, hk⟩
      · exact sep_active V hT hm ownT (by unfold active; rw [if_pos ⟨hmsrc, hnw⟩]; exact h1)
      · have hnot : ∀ e, e < X.N → X.hb e c → m ∉ wdOf X A scr val rf e :=
          fun e heN hbe hme => hnw ⟨e, toC e heN hbe, hme⟩
        by_cases htk : taken X A scr val rf m
        · obtain ⟨hlt, ⟨k', h', hqs, hqv⟩, hrf⟩ := htk
          rcases hk with ⟨hN, _, _⟩ | ⟨_, hw0, hr0⟩
          · omega
          · -- a validating load took it: it has not returned it before the free
            have r0N : m % B X < X.N := hlt
            have hl := head_lend G r0N (qvRd _ _ _ hqs) (qvCell _ _ _ hqs) hrf
            have hlx : lendOf (stAt X A scr val (m / B X)) (val (m / B X)) = some x := by
              rcases hf with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact h2
              · omega
            rw [hlx] at hl
            have hvx : val (m % B X) = x := by
              split at hl
              · cases hl; rfl
              · cases hl
            have hhx : h' = x := by rw [← hqv, hvx]
            subst hhx
            have notC : ¬ inCut X C (m % B X) := by
              intro hin
              apply hnw
              refine ⟨m % B X, hin, ?_⟩
              show m ∈ wdOf X A scr val rf (m % B X)
              unfold wdOf; rw [hqs]; simp only [hvx, ite_true, hrf]
              unfold keyM; rw [← msg_eq]; exact List.mem_singleton_self _
            by_cases hth : X.th (m % B X) = X.th c
            · have hlt' : X.ix c < X.ix (m % B X) := by
                have h1 : ¬ X.ix (m % B X) < C (X.th c) := fun h' => notC ⟨r0N, by rw [hth]; exact h'⟩
                rw [fe] at h1
                rcases Nat.lt_or_ge (X.ix c) (X.ix (m % B X)) with h2 | h2
                · exact h2
                · exfalso
                  have : m % B X = c := by
                    rw [← hX.id_th _ r0N, ← hX.id_th c hcN, hth, show X.ix (m % B X) = X.ix c by omega]
                  rw [this, hs] at hqs; cases hqs
              exact fin _ hmc (writer_of G r0N (qvRd _ _ _ hqs) (qvCell _ _ _ hqs) hrf hvx (by omega))
                (self_sees G hcN (by omega) hqx hpv r0N hqs hrf hth hlt')
            · have hafter : ∀ e, e < X.N → X.th e = X.th (m % B X) → X.ix (m % B X) + 3 ≤ X.ix e →
                  ¬ X.hb e c := fun e heN he1 he2 hbe => by
                have := (toC e heN hbe).2
                exact notC ⟨r0N, by rw [← he1]; omega⟩
              exact fin _ hmc (writer_of G r0N (qvRd _ _ _ hqs) (qvCell _ _ _ hqs) hrf hvx (by omega))
                (reader_sees G hcN hs hnt hip hqx hpv r0N hqs hvx hrf hth hafter)
        · exact inp_wd m (collected G hs hm hmc hnot hf htk) ha
    · exact ha rfl


omit G in
/-- A collectable message carries pieces of its node only. -/
theorem frag_only {x m : Nat} (hf : fragOf X A scr val x m)
    (hmi : MI X A scr val rf m ((flow X A scr val rf).dep m)) :
    ∀ b, b ≠ x → ∀ w r, (flow X A scr val rf).dep m b w r = U.none := by
  intro b hb w r
  unfold MI at hmi; simp only at hmi
  rcases hf with ⟨hlt, hl⟩ | ⟨hN, k, ok, hs⟩
  · rw [if_neg (by omega), hl] at hmi
    exact hmi.2.2.2 b w r (fun h => hb h.1)
  · rw [if_pos hN, hs] at hmi
    exact hmi.2.2.2 b w r (fun h => hb h.1)

theorem good_RD {c : Nat} (hcN : c < X.N) {k x : Nat} (hs : stAt X A scr val c = .RD k x)
    (hg : ∀ e, X.hb e c → Good X A scr val rf e) : Good X A scr val rf c := by
  obtain ⟨hpre, hsrc, hval⟩ := ready_of G hcN hg
  have hp := hpre_st G hpre; rw [hs] at hp; simp only [HI] at hp
  obtain ⟨hx1, hxA, honly, hown⟩ := hp
  have hr : isRd (stAt X A scr val c) = true := by rw [hs]; rfl
  obtain ⟨wL, hwL⟩ := rmw_src G hcN hr (by rw [hs]; rfl)
  have hcell : cellAt X A scr val c = some (0, 1) := by unfold cellAt; rw [hs]; rfl
  have hsm : srcMain X rf c = [mainM X wL] := by unfold srcMain; rw [hwL]
  let coll := (List.range (X.N * B X)).filter
    (fun m => decide (collects X A scr val rf c m ∧ m ∉ [mainM X wL]))
  have hwd : wdOf X A scr val rf c = mainM X wL :: coll := by
    unfold wdOf; rw [hs]; simp only; rw [hsm]; rfl
  have hL := L_msg G hcN hr hcell hwL (hsrc _ (by rw [hwd]; exact List.mem_cons_self ..))
  have hJ : inp X A scr val rf c = Charter.join (Flow.pre X (flow X A scr val rf) c)
      (Charter.join ((flow X A scr val rf).dep (mainM X wL)) (big coll (flow X A scr val rf).dep)) := by
    rw [inp_eq G hcN, hwd, big_cons]
  have collx : ∀ b, b ≠ x → ∀ w r, big coll (flow X A scr val rf).dep b w r = U.none := by
    intro b hb w r
    rw [big_slot]
    have : ∀ m ∈ coll, (flow X A scr val rf).dep m b w r = U.none := by
      intro m hm
      have hmc : collects X A scr val rf c m := by
        simp only [coll, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2.1
      obtain ⟨k', x', hs', hf, _⟩ := hmc
      rw [hs] at hs'; cases hs'
      exact frag_only hf (hsrc m (by rw [hwd]; exact List.mem_cons_of_mem _ hm)) b hb w r
    have gen : ∀ l : List Nat, (∀ m ∈ l, (flow X A scr val rf).dep m b w r = U.none) →
        l.foldr (fun i acc => U.join ((flow X A scr val rf).dep i b w r) acc) U.none = U.none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons m l ih =>
        intro h'
        simp only [List.foldr_cons]
        rw [h' m (List.mem_cons_self ..), ih (fun m' hm' => h' m' (List.mem_cons_of_mem _ hm'))]; rfl
    exact gen coll this
  have inp_b : ∀ b, b ≠ x → ∀ w r, inp X A scr val rf c b w r = (flow X A scr val rf).dep (mainM X wL) b w r := by
    intro b hb w r
    rw [hJ, join_apply, join_apply, honly b w r hb, collx b hb w r]
    cases (flow X A scr val rf).dep (mainM X wL) b w r <;> rfl
  -- the node was allocated
  have hbit : (val c).testBit x = true := by
    apply Classical.byContradiction; intro hb
    have hw := (hL x).1 ⟨hx1, hxA, by simpa using hb⟩ X.N 0
    rw [hJ, ← Charter.assoc] at hval
    exact disjoint (valid_part _ _ hval) hown hw
  have hkeep : ∀ b w r, ¬ keep X A scr val rf c b w r := by
    intro b w r; unfold keep; rw [hs]; exact id
  have hl : ∀ b w r, ¬ lend X A scr val rf c b w r := by
    intro b w r h'; have := h'.1; rw [hs] at this; cases this
  refine ⟨good_of G hcN (by rw [hs]; rfl) ?_, ?_, fun j hj => ?_⟩
  · apply perm_atomic G hcN; intro a ha; rw [hs] at ha; cases ha; simp [LA]
  · unfold HInv; rw [ctl_next G hcN, hs, post_eq (by rw [hs]; rfl)]
    simp only [next]
    exact begin_emp (fun b w r => by rw [restrict_apply, if_neg (hkeep _ _ _)]) _
  · by_cases hN : j = X.N
    · subst hN; rw [MI_eq hj, if_pos rfl, hs]
      simp only [wvOf]
      have hd : ∀ b w r, (flow X A scr val rf).dep (c * B X + X.N) b w r = inp X A scr val rf c b w r := by
        intro b w r; rw [dep_main, if_pos ⟨hkeep _ _ _, hl _ _ _⟩]
      intro b
      by_cases hbx : b = x
      · subst hbx
        refine ⟨fun _ w r => by rw [hd]; exact complete G hcN hs hg w r, fun hb => ?_⟩
        exfalso; apply hb; refine ⟨hx1, hxA, ?_⟩
        rw [testBit_flip, hbit]; simp
      · have hbit' : (val c ^^^ 2 ^ x).testBit b = (val c).testBit b := by
          rw [testBit_flip]; simp [Ne.symm hbx]
        refine ⟨fun hb w r => ?_, fun hb w r => ?_⟩
        · rw [hd, inp_b b hbx]; exact (hL b).1 ⟨hb.1, hb.2.1, by rw [← hbit']; exact hb.2.2⟩ w r
        · rw [hd, inp_b b hbx]
          exact (hL b).2 (fun h' => hb ⟨h'.1, h'.2.1, by rw [hbit']; exact h'.2.2⟩) w r
    · have hj' : j < X.N := by unfold B at hj; omega
      rw [MI_eq hj, if_neg hN, hs]; simp only [lendOf]
      intro b w r; rw [dep_key hj', if_neg (fun h' => hl b w r h'.1)]

end Free

/-! ### Every event is justified -/

section Main
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

theorem acc_pos : ∀ e a, e < X.N → X.acc e = some a → 0 < a.size := by
  intro e a he ha
  rw [G.acc e he] at ha
  cases hs : stAt X A scr val e <;> rw [hs] at ha <;> simp [accOf, headA, LA, hpA, nextA] at ha <;>
    subst ha <;> simp

omit G in
theorem init_rec : ∀ k, Lend.rec (big (List.range X.nt) (flow X A scr val rf).init) k = none := by
  intro k
  unfold Lend.rec
  split
  · unfold recv
    rw [dif_neg]
    rintro ⟨v, w, r, h⟩
    have := init_slot (A := A) X.nt k.1 w r
    simp only [flow] at h
    rw [this] at h
    split at h <;> cases h
  · rfl

/-- The plain read of `h.next` returns what its piece of `h` records. -/
theorem qn_value {e : Nat} (he : e < X.N) {k h : Nat} (hs : stAt X A scr val e = .QN k h)
    (hlow : ∀ x, x < X.N → X.rank x < X.rank e → Good X A scr val rf x)
    (hpre : HInv X A scr val rf (X.th e) (X.ix e) (Flow.pre X (flow X A scr val rf) e))
    (hval : Charter.valid (inp X A scr val rf e)) :
    ∀ w r v, (Flow.pre X (flow X A scr val rf) e) h w r = U.one (some v) → val e = v := by
  intro w r v hu
  have hp := hpre_st G hpre
  rw [hs] at hp; simp only [HI] at hp
  obtain ⟨a1, _, ⟨⟨v', hu'⟩, _⟩⟩ := hp
  have vpre : Charter.valid (Flow.pre X (flow X A scr val rf) e) := by
    rw [inp_eq G he] at hval; exact valid_part _ _ hval
  have ha : X.acc e = some (nextA h false) := by rw [G.acc e he, hs]; rfl
  have pe : tperm (Flow.pre X (flow X A scr val rf) e) (nextA h false) :=
    Or.inr ⟨rfl, a1, rfl, rfl, fun h' => absurd h' (by simp [nextA]), fun _ =>
      ⟨_, _, by show Flow.pre X (flow X A scr val rf) e h _ _ ≠ U.none; rw [hu']; simp⟩⟩
  obtain ⟨s_lt, s_w, s_val, s_rank, s_coh⟩ := G.plain e he k h hs
  have hrec : Lend.rec (Flow.pre X (flow X A scr val rf) e) (cellOf (nextA h false)) = some v := by
    show Lend.rec _ (h, 0) = some v
    unfold Lend.rec; simp only [ite_true]
    exact recv_of (vpre h) hu
  exact value_read (P := P) (wv := wvP X A scr val) G.hX (flow_wf G) (fun x y k u hv hx => rec_agree x y k u hv hx)
    (acc_pos G) init_rec val pl he ha rfl (fun x hx hr => (hlow x hx hr).1) pe s_lt s_w s_val s_rank s_coh hrec

/-- Every event is justified, by induction along the rank order. -/
theorem all_good : ∀ n e, X.rank e = n → e < X.N → Good X A scr val rf e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e hr he
  have hlow : ∀ x, x < X.N → X.rank x < X.rank e → Good X A scr val rf x :=
    fun x hx hrx => ih _ (hr ▸ hrx) x rfl hx
  have hX := G.hX
  have hg : ∀ e', X.hb e' e → Good X A scr val rf e' :=
    fun e' h => hlow e' (hb_dom hX h).1 (rank_hb hX h)
  obtain ⟨hpre, hsrc, hval⟩ := ready_of G he hg
  cases hs : stAt X A scr val e with
  | I0 => exact good_simple G he (Or.inl hs) hpre
  | IL => exact good_IL G he hs hpre
  | done => exact good_simple G he (Or.inr (Or.inl hs)) hpre
  | PA k => exact good_PA G he hs hpre hsrc
  | PH k a => exact good_simple G he (Or.inr (Or.inr (Or.inl ⟨k, a, hs⟩))) hpre
  | PW k a h => exact good_PWs G he hs hpre
  | PC k a h =>
    by_cases hv : val e = h
    · exact good_PCok G he hs hv hpre hsrc hval
    · exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, a, h, hs, hv⟩))))))))) hpre
  | QH k => exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hs⟩)))) hpre
  | QC k h => exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h, hs⟩))))) hpre
  | QF k h => exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h, hs⟩)))))) hpre
  | QV k h =>
    by_cases hv : val e = h
    · exact good_QVok G he hs hv hpre hsrc
    · exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h, hs, hv⟩)))))))))) hpre
  | QN k h => exact good_QN G he hs hpre (qn_value G he hs hlow hpre hval)
  | QX k h n =>
    by_cases hv : val e = h
    · exact good_QXok G he hs hv hpre hsrc hval
    · exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h, n, hs, hv⟩)))))))))) hpre
  | QZ k h ok => exact good_QZ G he hs hpre
  | RF k h => exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨k, h, hs⟩))))))) hpre
  | RS k h u => exact good_simple G he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨k, h, u, hs⟩)))))))) hpre
  | RD k h => exact good_RD G he hs hg

end Main

/-! ### The results -/

section Results
variable {X : Exec} {A : Nat} {scr : Nat → Nat → Option Bool} {val : Nat → Nat}
  {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop} {pl : Nat → Nat}
  (G : TG X A scr val rf mo sc pl)
include G

/-- The Stake flow is valid: every event's exchange, record laws and
    access permission hold. -/
theorem treiberHP_ok : (flow X A scr val rf).ok X P :=
  { flow_wf G with
    exch e he := (all_good G _ e rfl he).1.1
    permits e a he ha := (all_good G _ e rfl he).1.2.2 a ha }

/-- No data race: in any execution of any number of threads running any
    push/pop scripts (with node reuse), two conflicting accesses of
    different threads are ordered by happens-before. In particular a
    reader's plain read of `h.next` never races with the plain write of a
    thread that reallocated `h` after a free. -/
theorem treiberHP_drf {e1 e2 : Nat} (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    {a1 a2 : Access} (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2) (hc : conflict a1 a2) :
    X.hb e1 e2 ∨ X.hb e2 e1 := by
  apply Classical.byContradiction; intro h
  exact drf X G.hX P (flow X A scr val rf) (treiberHP_ok G) e1 e2 h1 h2 hth a1 a2 ha1 ha2
    (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')) hc

/-- The head always holds a list: every successful head write `w` of `v`
    sends the pools of a duplicate-free list of allocated nodes starting at
    `v`, each recording the next node. -/
theorem treiberHP_list {w : Nat} (hw : w < X.N) :
    (stAt X A scr val w = .I0 → HeadOK X A 0 ((flow X A scr val rf).dep (mainM X w)) w) ∧
    (∀ k a h, stAt X A scr val w = .PC k a h → val w = h →
      HeadOK X A a ((flow X A scr val rf).dep (mainM X w)) w) ∧
    (∀ k h n, stAt X A scr val w = .QX k h n → val w = h →
      HeadOK X A n ((flow X A scr val rf).dep (mainM X w)) w) := by
  have hm := (all_good G _ w rfl hw).2.2 X.N (NB X)
  rw [MI_eq (NB X), if_pos rfl] at hm
  refine ⟨fun hs => by rw [hs] at hm; exact hm, fun k a h hs hv => ?_, fun k h n hs hv => ?_⟩
  · rw [hs] at hm; simp only [hv, ite_true] at hm; exact hm
  · rw [hs] at hm; simp only [hv, ite_true] at hm; exact hm

/-- No ABA: a successful pop CAS of `h` installs exactly the `next` that
    the list it read records for `h` (and that is not `h`), even when `h`
    was freed and reallocated since the pop's validating load. -/
theorem treiberHP_pop {e : Nat} (he : e < X.N) {k h n : Nat} (hs : stAt X A scr val e = .QX k h n)
    (hv : val e = h) :
    ∃ w, rf e = some w ∧ Vals ((flow X A scr val rf).dep (mainM X w)) h (some n) ∧ n ≠ h := by
  have hX := G.hX
  obtain ⟨r1, r2, r3⟩ := ready_of G he (fun e' h' => all_good G _ e' rfl (hb_dom hX h').1)
  obtain ⟨w, hw, hvals, hne, _⟩ := qx_list G he hs hv r1 r2 r3
  exact ⟨w, hw, hvals, hne⟩

/-- A free holds every piece of the node: no reader still holds one. -/
theorem treiberHP_free {c : Nat} (hc : c < X.N) {k x : Nat} (hs : stAt X A scr val c = .RD k x) :
    Whole (inp X A scr val rf c) x :=
  fun w r => complete G hc hs (fun e' h' => all_good G _ e' rfl (hb_dom G.hX h').1) w r

end Results

end Storage.TreiberHP

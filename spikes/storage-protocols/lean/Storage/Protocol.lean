/-
Linking per-thread proofs to weak-memory Stake flows.

A thread is a state machine over control states `S`. Each state names one
operation; its next state depends on the value the operation reads. A
thread's proof is a function on Stakes: given the value read, the
holding before and what it withdrew (its inbox), it gives the holding after
and what it deposits in the message it writes.

The proof obligations (`Prog.ok`) are thread-local and quantify over EVERY
value a read may return, so they say nothing about which write a read
sees. The only shared knowledge is the message invariant `Msg loc v d`:
whatever a write of value `v` to `loc` deposits. A read that withdraws
gets a deposit satisfying `Msg` for the value it read.

`protocol_ok`: for ANY execution graph with acyclic happens-before that
satisfies the standard facts below (reads see a write's value, a release
write read by an acquire read synchronizes, RMW atomicity), the proofs give
a Stake flow, and so (`protocol_drf`) the program is race-free.

The graph facts are RC11's, and also LLVM's and IMM's:
  * a read's value is the value written by its source (`src`);
  * release write → acquire read along `src` is a synchronizes-with edge;
  * an RMW reads the write immediately before it in modification order,
    and modification order is total on the RMWs at one location.
No SC, no total order of all events, no "no thin air" axiom.
-/
import Storage.GraphUse

namespace Storage.Graph
open Charter

/-- One operation, as far as the protocol and the race checker care. -/
structure Op where
  acc : Option Access       -- the memory access it makes, if any
  loc : Nat                 -- the protocol location
  reads : Bool              -- reads `loc` (and so has a source write)
  writes : Nat → Bool       -- given the value read, whether it writes `loc`
  wval : Nat → Nat          -- the value written, from the value read
  rmw : Bool
  acq : Bool
  rel : Bool

structure Prog (S R : Type) where
  start : Nat → S × R             -- each thread's first control state and holding
  op : S → Op
  next : S → Nat → S              -- next control state, from the value read
  withdraws : S → Nat → Bool      -- whether it takes its source's deposit
  post : S → Nat → R → R → R      -- value read → holding → inbox → holding after
  dep : S → Nat → R → R → R       -- ... → deposit

variable {S R : Type} [Charter R]

/-- The proof obligations: thread-local, for every value read. -/
structure Prog.ok (P : Prog S R) (perm : Perm R) (Inv : S → R → Prop)
    (Msg : Nat → Nat → R → Prop) : Prop where
  start : ∀ t, Inv (P.start t).1 (P.start t).2
  step : ∀ s v x i, Inv s x →
    (P.withdraws s v = true → Msg (P.op s).loc v i) → (P.withdraws s v = false → i = empty) →
    Inv (P.next s v) (P.post s v x i) ∧
    (∀ f, valid (join (join x i) f) → valid (join (join (P.post s v x i) (P.dep s v x i)) f)) ∧
    ((P.op s).writes v = true → Msg (P.op s).loc ((P.op s).wval v) (P.dep s v x i))
  permits : ∀ s x, Inv s x → ∀ a, (P.op s).acc = some a → perm.perm x a
  wd_op : ∀ s v, P.withdraws s v = true →
    (P.op s).reads = true ∧ (P.op s).rmw = true ∧ (P.op s).acq = true ∧ (P.op s).writes v = true
  wd_rel : ∀ s v, P.withdraws s v = true → ∀ s' v', (P.op s').writes v' = true →
    (P.op s').loc = (P.op s).loc → (P.op s').wval v' = v → (P.op s').rel = true

section
variable (P : Prog S R) (X : Exec) (val src : Nat → Nat)

/-- Each thread's control state at each position, from the values read. -/
def ctl (t : Nat) : Nat → S
  | 0 => (P.start t).1
  | j + 1 => P.next (ctl t j) (val (X.id t j))

def opAt (e : Nat) : Op := P.op (ctl P X val (X.th e) (X.ix e))

/-- The holding after each event and its deposit, by recursion along
    happens-before (the guards always hold in a well-formed graph). -/
def st (e : Nat) : R × R :=
  let s := ctl P X val (X.th e) (X.ix e)
  let pre : R :=
    if h : X.ix e ≠ 0 ∧ X.rank (X.id (X.th e) (X.ix e - 1)) < X.rank e then
      (st (X.id (X.th e) (X.ix e - 1))).1
    else (P.start (X.th e)).2
  let i : R :=
    if h : P.withdraws s (val e) = true ∧ X.rank (src e) < X.rank e then (st (src e)).2
    else empty
  (P.post s (val e) pre i, P.dep s (val e) pre i)
termination_by X.rank e
decreasing_by all_goals exact h.2

def flow : Flow R where
  init t := (P.start t).2
  post e := (st P X val src e).1
  dep e := (st P X val src e).2
  wd e := if P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true then [src e] else []

/-- The facts every execution graph of the program satisfies. -/
structure GraphOk (mo : Nat → Nat → Prop) : Prop where
  hX : X.ok
  acc : ∀ e, e < X.N → X.acc e = (opAt P X val e).acc
  src_lt : ∀ e, e < X.N → (opAt P X val e).reads = true → src e < X.N
  src_w : ∀ e, e < X.N → (opAt P X val e).reads = true →
    (opAt P X val (src e)).writes (val (src e)) = true ∧
    (opAt P X val (src e)).loc = (opAt P X val e).loc ∧
    val e = (opAt P X val (src e)).wval (val (src e))
  sw : ∀ e, e < X.N → (opAt P X val e).reads = true → (opAt P X val e).acq = true →
    (opAt P X val (src e)).rel = true → X.sw (src e) e
  mo_total : ∀ e e', e < X.N → e' < X.N →
    (opAt P X val e).rmw = true → (opAt P X val e).writes (val e) = true →
    (opAt P X val e').rmw = true → (opAt P X val e').writes (val e') = true →
    (opAt P X val e).loc = (opAt P X val e').loc → e ≠ e' → mo e e' ∨ mo e' e
  atomic : ∀ e, e < X.N → (opAt P X val e).reads = true → (opAt P X val e).rmw = true →
    (opAt P X val e).writes (val e) = true →
    mo (src e) e ∧ ¬ ∃ w, mo (src e) w ∧ mo w e
end

section Proof
variable {P : Prog S R} {X : Exec} {val src : Nat → Nat} {mo : Nat → Nat → Prop}
  {perm : Perm R} {Inv : S → R → Prop} {Msg : Nat → Nat → R → Prop}

theorem prev_facts (hX : X.ok) {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    let p := X.id (X.th e) (X.ix e - 1)
    p < X.N ∧ X.th p = X.th e ∧ X.ix p = X.ix e - 1 ∧ X.rank p < X.rank e := by
  have ht := hX.th_lt e he
  have hi := hX.ix_lt e he
  have hj : X.ix e - 1 < X.len (X.th e) := by omega
  refine ⟨hX.id_lt _ _ ht hj, hX.th_id _ _ ht hj, hX.ix_id _ _ ht hj, ?_⟩
  apply hX.rank_po _ _ (hX.id_lt _ _ ht hj) he
  exact ⟨hX.th_id _ _ ht hj, by rw [hX.ix_id _ _ ht hj]; omega⟩

theorem ctl_prev (hX : X.ok) {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    ctl P X val (X.th e) (X.ix e) =
      P.next (ctl P X val (X.th (X.id (X.th e) (X.ix e - 1))) (X.ix (X.id (X.th e) (X.ix e - 1))))
        (val (X.id (X.th e) (X.ix e - 1))) := by
  obtain ⟨_, h1, h2, _⟩ := prev_facts hX he h0
  rw [h1, h2]
  obtain ⟨k, hk⟩ : ∃ k, X.ix e = k + 1 := ⟨X.ix e - 1, by omega⟩
  rw [hk]; simp [ctl]

theorem src_rank (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg) {e : Nat} (he : e < X.N)
    (hw : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true) :
    X.rank (src e) < X.rank e := by
  obtain ⟨hr, _, ha, _⟩ := hP.wd_op _ _ hw
  obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
  have hrel := hP.wd_rel _ _ hw _ _ w1 w2 w3.symm
  exact G.hX.rank_sw _ _ (G.sw e he hr ha hrel)

/-- What `st` computes, with the guards discharged. -/
theorem st_eq (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg) {e : Nat} (he : e < X.N) :
    let s := ctl P X val (X.th e) (X.ix e)
    let pre := Flow.pre X (flow P X val src) e
    let i : R := if P.withdraws s (val e) = true then (st P X val src (src e)).2 else empty
    st P X val src e = (P.post s (val e) pre i, P.dep s (val e) pre i) := by
  intro s pre i
  rw [st]
  have hpre : (if h : X.ix e ≠ 0 ∧ X.rank (X.id (X.th e) (X.ix e - 1)) < X.rank e then
      (st P X val src (X.id (X.th e) (X.ix e - 1))).1 else (P.start (X.th e)).2) = pre := by
    simp only [pre, Flow.pre, flow]
    by_cases h0 : X.ix e = 0
    · simp [h0]
    · have := (prev_facts G.hX he h0).2.2.2
      simp [h0, this]
  have hi : (if h : P.withdraws s (val e) = true ∧ X.rank (src e) < X.rank e then
      (st P X val src (src e)).2 else empty) = i := by
    simp only [i]
    by_cases hw : P.withdraws s (val e) = true
    · have := src_rank G hP he hw
      simp [hw, this]
    · simp [hw]
  simp only [s] at hpre hi ⊢
  rw [hpre, hi]

/-- The invariant, by induction along happens-before. -/
theorem inv_all (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg) :
    ∀ n e, X.rank e = n → e < X.N →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) ∧
      ((opAt P X val e).writes (val e) = true →
        Msg (opAt P X val e).loc ((opAt P X val e).wval (val e)) (st P X val src e).2) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e hr he
  -- the inbox of any event of lower rank than... : here, of `e` itself and of its predecessor
  have inbox : ∀ e', e' < X.N → X.rank e' ≤ n →
      P.withdraws (ctl P X val (X.th e') (X.ix e')) (val e') = true →
      Msg (opAt P X val e').loc (val e') (st P X val src (src e')).2 := by
    intro e' he' hle hw
    obtain ⟨hrd, _, _, _⟩ := hP.wd_op _ _ hw
    have hsr := src_rank G hP he' hw
    have hs := G.src_lt e' he' hrd
    obtain ⟨w1, w2, w3⟩ := G.src_w e' he' hrd
    have := (ih (X.rank (src e')) (by omega) (src e') rfl hs).2 w1
    rw [w2, ← w3] at this
    exact this
  have stepAt : ∀ e', e' < X.N → X.rank e' ≤ n →
      Inv (ctl P X val (X.th e') (X.ix e')) (Flow.pre X (flow P X val src) e') →
      Inv (P.next (ctl P X val (X.th e') (X.ix e')) (val e')) (st P X val src e').1 ∧
      ((opAt P X val e').writes (val e') = true →
        Msg (opAt P X val e').loc ((opAt P X val e').wval (val e')) (st P X val src e').2) := by
    intro e' he' hle hinv
    rw [st_eq G hP he']
    have := hP.step (ctl P X val (X.th e') (X.ix e')) (val e') _
      (if P.withdraws (ctl P X val (X.th e') (X.ix e')) (val e') = true then
        (st P X val src (src e')).2 else empty) hinv
      (fun hw => by simp only [hw, ite_true]; exact inbox e' he' hle hw)
      (fun hw => by simp [hw])
    exact ⟨this.1, this.2.2⟩
  have hpre : Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) := by
    by_cases h0 : X.ix e = 0
    · simp only [Flow.pre, flow, h0, ite_true]
      have := hP.start (X.th e)
      simp only [ctl]; exact this
    · obtain ⟨hp, _, _, hpr⟩ := prev_facts G.hX he h0
      have ihp := ih _ (by omega) _ rfl hp
      have := (stepAt _ hp (by omega) ihp.1).1
      rw [ctl_prev G.hX he h0]
      simp only [Flow.pre, flow, h0, ite_false]
      exact this
  exact ⟨hpre, (stepAt e he (by omega) hpre).2⟩

/-- Per-thread proofs give a Stake flow for every execution graph. -/
theorem protocol_ok (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2))) :
    (flow P X val src).ok X perm where
  wd_nodup e := by simp only [flow]; split <;> simp
  wd_hb e w he hw := by
    simp only [flow] at hw
    split at hw
    · rename_i hwd
      simp at hw; subst hw
      obtain ⟨hr, _, ha, _⟩ := hP.wd_op _ _ hwd
      obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
      have hrel := hP.wd_rel _ _ hwd _ _ w1 w2 w3.symm
      exact Relation.TransGen.single ⟨G.src_lt e he hr, he, Or.inr (G.sw e he hr ha hrel)⟩
    · simp at hw
  wd_once e e' w he he' hw hw' := by
    simp only [flow] at hw hw'
    split at hw <;> split at hw' <;> simp at hw hw'
    rename_i h1 h2
    subst hw
    obtain ⟨r1, m1, _, x1⟩ := hP.wd_op _ _ h1
    obtain ⟨r2, m2, _, x2⟩ := hP.wd_op _ _ h2
    by_cases ne : e = e'
    · exact ne
    exfalso
    have l1 := (G.src_w e he r1).2.1
    have l2 := (G.src_w e' he' r2).2.1
    rw [hw'] at l1
    rcases G.mo_total e e' he he' m1 x1 m2 x2 (l1.symm.trans l2) ne with m | m
    · exact (G.atomic e' he' r2 m2 x2).2 ⟨e, by rw [← hw']; exact (G.atomic e he r1 m1 x1).1, m⟩
    · exact (G.atomic e he r1 m1 x1).2 ⟨e', by rw [hw']; exact (G.atomic e' he' r2 m2 x2).1, m⟩
  exch e he f hv := by
    have inv := (inv_all G hP _ e rfl he).1
    have hst := st_eq G hP (Inv := Inv) (Msg := Msg) (perm := perm) he
    simp only [flow] at hv ⊢
    rw [hst]
    by_cases hw : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true
    · simp only [hw, ite_true, big_cons, big_nil, Charter.unit] at hv ⊢
      have hr := (hP.wd_op _ _ hw).1
      have := hP.step _ (val e) _ _ inv (fun _ => by
        obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
        have hsr := src_rank G hP he hw
        have := (inv_all G hP _ (src e) rfl (G.src_lt e he hr)).2 w1
        rw [w2, ← w3] at this; exact this) (fun h => by simp [hw] at h)
      exact this.2.1 f hv
    · have hw' : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = false := by simpa using hw
      simp only [hw', Bool.false_eq_true, ite_false, big_nil] at hv ⊢
      have := hP.step _ (val e) _ _ inv (fun h => by simp [hw'] at h) (fun _ => rfl)
      exact this.2.1 f hv
  init_valid := hinit
  permits e a he ha := by
    have inv := (inv_all G hP _ e rfl he).1
    rw [G.acc e he] at ha
    exact hP.permits _ _ inv a ha

/-- So the program is race-free: any two conflicting accesses by different
    threads are ordered by happens-before. -/
theorem protocol_drf (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2)))
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 := by
  by_cases h12 : X.hb e1 e2
  · exact Or.inl h12
  by_cases h21 : X.hb e2 e1
  · exact Or.inr h21
  exact absurd hc (drf X G.hX perm _ (protocol_ok G hP hinit) e1 e2 h1 h2 hth a1 a2 ha1 ha2 h12 h21)

end Proof
end Storage.Graph

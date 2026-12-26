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
import Storage.Value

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

structure Prog (S R : Type) [Charter R] where
  start : Nat → S × R             -- each thread's first control state and holding
  op : S → Op
  next : S → Nat → S              -- next control state, from the value read
  withdraws : S → Nat → Bool      -- whether it takes its source's deposit
  copies : S → Nat → Bool := fun _ _ => false   -- whether it copies its persistent part
  pers : R → R := fun _ => empty  -- the persistent (duplicable) part of a Stake
  post : S → Nat → R → R → R      -- value read → holding → inbox → holding after
  dep : S → Nat → R → R → R       -- ... → deposit
  pw : S → Nat := fun _ => 0      -- the value a plain write stores
  /-- What a Stake records about cells (none, for protocols that never use
      a plain read's value). -/
  record : R → Nat × Nat → Option Nat := fun _ _ => none

variable {S R : Type} [Charter R]

/-- The record laws of one step, with holding `x` and inbox `i`: a plain
    write of a cell leaves no other value recorded for it; any other step
    creates no record of a cell. -/
def Prog.recOK (P : Prog S R) (s : S) (v : Nat) (x i : R) : Prop :=
  (∀ a, (P.op s).acc = some a → a.write = true → a.atomic = false → ∀ f u,
      valid (join (join (P.post s v x i) (P.dep s v x i)) f) →
      P.record (join (join (P.post s v x i) (P.dep s v x i)) f) (cellOf a) = some u → u = P.pw s) ∧
  (∀ k, (¬ ∃ a, (P.op s).acc = some a ∧ a.write = true ∧ a.atomic = false ∧ cellOf a = k) →
    ∀ f u, valid (join (join x i) f) →
      P.record (join (join (P.post s v x i) (P.dep s v x i)) f) k = some u →
      P.record (join (join x i) f) k = some u)

theorem Prog.recOK_none {P : Prog S R} (h : P.record = fun _ _ => none) (s : S) (v : Nat) (x i : R) :
    P.recOK s v x i :=
  ⟨fun _ _ _ _ _ _ _ hr => (by rw [h] at hr; cases hr), fun _ _ _ _ _ hr => (by rw [h] at hr; cases hr)⟩

/-- A step that writes no cell plainly and whose result is what it consumed
    obeys the record laws. -/
theorem Prog.recOK_same {P : Prog S R} {s : S} {v : Nat} {x i : R}
    (hw : ∀ a, (P.op s).acc = some a → a.write = true → a.atomic = false → False)
    (he : join (P.post s v x i) (P.dep s v x i) = join x i) : P.recOK s v x i :=
  ⟨fun a ha h1 h2 => absurd (hw a ha h1 h2) id, fun _ _ _ _ _ hr => by rw [he] at hr; exact hr⟩

/-- The value premise for plain reads: a plain read of a cell its Stake
    records returns the recorded value. -/
def Prog.vread (P : Prog S R) (s : S) (v : Nat) (x : R) : Prop :=
  ∀ a, (P.op s).acc = some a → a.write = false → a.atomic = false → (P.op s).reads = false →
    ∀ u, P.record x (cellOf a) = some u → v = u

/-- The proof obligations: thread-local, for every value read. -/
structure Prog.ok (P : Prog S R) (perm : Perm R) (Inv : S → R → Prop)
    (Msg : Nat → Nat → R → Prop) (VR : S → Nat → R → Prop) : Prop where
  start : ∀ t, Inv (P.start t).1 (P.start t).2
  /-- `VR s v x` is what the step may assume about the value read beyond
      its type: `True` for protocols that hold for every value, `P.vread`
      for those that use a plain read's value. -/
  step : ∀ s v x i, P.copies s v = false → Inv s x → VR s v x → valid (join x i) →
    (P.withdraws s v = true → Msg (P.op s).loc v i) → (P.withdraws s v = false → i = empty) →
    Inv (P.next s v) (P.post s v x i) ∧
    (∀ f, valid (join (join x i) f) → valid (join (join (P.post s v x i) (P.dep s v x i)) f)) ∧
    ((P.op s).writes v = true → Msg (P.op s).loc ((P.op s).wval v) (P.dep s v x i))
  /-- A copying read (a plain acquire load) gets the persistent part of a
      deposit satisfying `Msg`; any number of readers may copy one message. -/
  copy_step : ∀ s v x d, P.copies s v = true → Inv s x → VR s v x → valid (join x (P.pers d)) →
    Msg (P.op s).loc v d →
    Inv (P.next s v) (P.post s v x (P.pers d)) ∧
    (∀ f, valid (join (join x (P.pers d)) f) →
      valid (join (join (P.post s v x (P.pers d)) (P.dep s v x (P.pers d))) f)) ∧
    ((P.op s).writes v = true → Msg (P.op s).loc ((P.op s).wval v) (P.dep s v x (P.pers d)))
  rec_step : ∀ s v x i, P.copies s v = false → Inv s x → VR s v x → valid (join x i) →
    (P.withdraws s v = true → Msg (P.op s).loc v i) → (P.withdraws s v = false → i = empty) →
    P.recOK s v x i
  rec_copy : ∀ s v x d, P.copies s v = true → Inv s x → VR s v x → valid (join x (P.pers d)) →
    Msg (P.op s).loc v d →
    P.recOK s v x (P.pers d)
  copy_op : ∀ s v, P.copies s v = true →
    (P.op s).reads = true ∧ (P.op s).acq = true ∧ P.withdraws s v = false
  copy_rel : ∀ s v, P.copies s v = true → ∀ s' v', (P.op s').writes v' = true →
    (P.op s').loc = (P.op s).loc → (P.op s').wval v' = v → (P.op s').rel = true
  pers_idem : ∀ a, join (P.pers a) (P.pers a) = P.pers a
  pers_core : ∀ a, join (P.pers a) a = a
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

/-- The value each event's plain write stores. -/
def pwAt (e : Nat) : Nat := P.pw (ctl P X val (X.th e) (X.ix e))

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
    else if h : P.copies s (val e) = true ∧ X.rank (src e) < X.rank e then P.pers (st (src e)).2
    else empty
  (P.post s (val e) pre i, P.dep s (val e) pre i)
termination_by X.rank e
decreasing_by all_goals exact h.2

def flow : Flow R where
  init t := (P.start t).2
  post e := (st P X val src e).1
  M := X.N
  dep e := (st P X val src e).2
  wd e := if P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true then [src e] else []
  cp e := if P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true then [src e] else []
  pers := P.pers

/-- The inbox of an event: what it withdraws or copies from its source. -/
def inbox (e : Nat) : R :=
  let s := ctl P X val (X.th e) (X.ix e)
  if P.withdraws s (val e) = true then (st P X val src (src e)).2
  else if P.copies s (val e) = true then P.pers (st P X val src (src e)).2
  else empty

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
  {VR : S → Nat → R → Prop}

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

theorem src_sw (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR) {e : Nat} (he : e < X.N)
    (hw : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true ∨
      P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true) :
    src e < X.N ∧ X.sw (src e) e := by
  rcases hw with hw | hw
  · obtain ⟨hr, _, ha, _⟩ := hP.wd_op _ _ hw
    obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
    have hrel := hP.wd_rel _ _ hw _ _ w1 w2 w3.symm
    exact ⟨G.src_lt e he hr, G.sw e he hr ha hrel⟩
  · obtain ⟨hr, ha, _⟩ := hP.copy_op _ _ hw
    obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
    have hrel := hP.copy_rel _ _ hw _ _ w1 w2 w3.symm
    exact ⟨G.src_lt e he hr, G.sw e he hr ha hrel⟩

theorem src_rank (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR) {e : Nat} (he : e < X.N)
    (hw : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true ∨
      P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true) :
    X.rank (src e) < X.rank e :=
  G.hX.rank_sw _ _ (src_sw G hP he hw).2

/-- A read that takes from its source: the source's deposit satisfies `Msg`
    at the value read. -/
theorem src_msg (G : GraphOk P X val src mo) {e : Nat} (he : e < X.N)
    (hr : (opAt P X val e).reads = true)
    (hsrc : (opAt P X val (src e)).writes (val (src e)) = true →
      Msg (opAt P X val (src e)).loc ((opAt P X val (src e)).wval (val (src e))) (st P X val src (src e)).2) :
    Msg (opAt P X val e).loc (val e) (st P X val src (src e)).2 := by
  obtain ⟨w1, w2, w3⟩ := G.src_w e he hr
  have := hsrc w1
  rw [w2, ← w3] at this; exact this

/-- What `st` computes, with the guards discharged. -/
theorem st_eq (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR) {e : Nat} (he : e < X.N) :
    let s := ctl P X val (X.th e) (X.ix e)
    let pre := Flow.pre X (flow P X val src) e
    st P X val src e = (P.post s (val e) pre (inbox P X val src e),
      P.dep s (val e) pre (inbox P X val src e)) := by
  intro s pre
  rw [st]
  have hpre : (if h : X.ix e ≠ 0 ∧ X.rank (X.id (X.th e) (X.ix e - 1)) < X.rank e then
      (st P X val src (X.id (X.th e) (X.ix e - 1))).1 else (P.start (X.th e)).2) = pre := by
    simp only [pre, Flow.pre, flow]
    by_cases h0 : X.ix e = 0
    · simp [h0]
    · have := (prev_facts G.hX he h0).2.2.2
      simp [h0, this]
  have hi : (if h : P.withdraws s (val e) = true ∧ X.rank (src e) < X.rank e then
      (st P X val src (src e)).2
      else if h : P.copies s (val e) = true ∧ X.rank (src e) < X.rank e then
        P.pers (st P X val src (src e)).2 else empty) = inbox P X val src e := by
    simp only [inbox]
    by_cases hw : P.withdraws s (val e) = true
    · have := src_rank G hP he (Or.inl hw)
      simp [s, hw, this]
    · by_cases hc : P.copies s (val e) = true
      · have := src_rank G hP he (Or.inr hc)
        simp [s, hw, hc, this]
      · simp [s, hw, hc]
  simp only [s] at hpre hi ⊢
  rw [hpre, hi]

/-- One event's step, with the holding before it and its inbox. -/
theorem step_at (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR) {e : Nat} (he : e < X.N)
    (hinv : Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e))
    (hvr : VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e))
    (hval : valid (join (Flow.pre X (flow P X val src) e) (inbox P X val src e)))
    (hsrc : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true ∨
        P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true →
      Msg (opAt P X val e).loc (val e) (st P X val src (src e)).2) :
    let s := ctl P X val (X.th e) (X.ix e)
    let pre := Flow.pre X (flow P X val src) e
    let i := inbox P X val src e
    Inv (P.next s (val e)) (P.post s (val e) pre i) ∧
    (∀ f, valid (join (join pre i) f) →
      valid (join (join (P.post s (val e) pre i) (P.dep s (val e) pre i)) f)) ∧
    ((P.op s).writes (val e) = true → Msg (P.op s).loc ((P.op s).wval (val e)) (P.dep s (val e) pre i)) ∧
    P.recOK s (val e) pre i := by
  intro s pre i
  by_cases hc : P.copies s (val e) = true
  · have hw : P.withdraws s (val e) = false := (hP.copy_op _ _ hc).2.2
    have hi : i = P.pers (st P X val src (src e)).2 := by simp [i, inbox, s, hw, hc]
    have hm := hsrc (Or.inr hc)
    have hv' : valid (join pre (P.pers (st P X val src (src e)).2)) := by rw [← hi]; exact hval
    have := hP.copy_step s (val e) pre _ hc hinv hvr hv' hm
    rw [hi]
    exact ⟨this.1, this.2.1, this.2.2, hP.rec_copy s (val e) pre _ hc hinv hvr hv' hm⟩
  · have hc' : P.copies s (val e) = false := by simpa using hc
    have pw : P.withdraws s (val e) = true → Msg (P.op s).loc (val e) i := fun hw => by
      simp only [i, inbox, s] at hw ⊢; simp only [hw, ite_true]; exact hsrc (Or.inl hw)
    have pnw : P.withdraws s (val e) = false → i = empty := fun hw => by
      simp only [i, inbox, s] at hw hc' ⊢; simp [hw, hc']
    have := hP.step s (val e) pre i hc' hinv hvr hval pw pnw
    exact ⟨this.1, this.2.1, this.2.2, hP.rec_step s (val e) pre i hc' hinv hvr hval pw pnw⟩

/-- What an event consumes, in the flow: its holding plus its inbox. -/
theorem inS_eq (hP : P.ok perm Inv Msg VR) (e : Nat) :
    Flow.inS X (flow P X val src) e = join (Flow.pre X (flow P X val src) e) (inbox P X val src e) := by
  unfold Flow.inS
  simp only [flow]
  by_cases hc : P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true
  · have hw := (hP.copy_op _ _ hc).2.2
    simp [hw, hc, inbox, big_cons, big_nil, Charter.unit]
  · by_cases hw : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true
    · simp [hw, hc, inbox, big_cons, big_nil, Charter.unit]
    · simp [hw, hc, inbox, big_nil, Charter.unit]

/-- An event whose holding satisfies the invariant, whose value premise
    holds and whose source satisfies the message invariant is justified. -/
theorem good_at (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR) {e : Nat} (he : e < X.N)
    (hinv : Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e))
    (hvr : VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e))
    (hval : valid (join (Flow.pre X (flow P X val src) e) (inbox P X val src e)))
    (hsrc : P.withdraws (ctl P X val (X.th e) (X.ix e)) (val e) = true ∨
        P.copies (ctl P X val (X.th e) (X.ix e)) (val e) = true →
      Msg (opAt P X val e).loc (val e) (st P X val src (src e)).2) :
    (flow P X val src).good X perm P.record (fun e => pwAt P X val e) e := by
  obtain ⟨_, hex, _, hrec⟩ := step_at G hP he hinv hvr hval hsrc
  have hout : Flow.outS (flow P X val src) e =
      join (P.post (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e)
        (inbox P X val src e))
        (P.dep (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e)
        (inbox P X val src e)) := by
    simp only [Flow.outS]
    rw [Flow.out_id rfl (show e < (flow P X val src).M from he)]
    simp only [flow]; rw [st_eq G hP he]; rfl
  have hin := inS_eq (X := X) (val := val) (src := src) hP e
  have pwr : ∀ k, plainWrite X e k ↔ ∃ a, (opAt P X val e).acc = some a ∧ a.write = true ∧
      a.atomic = false ∧ cellOf a = k := by
    intro k; simp only [plainWrite, G.acc e he]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show ∀ f, valid (join (Flow.inS X _ e) f) → valid (join (Flow.outS _ e) f)
    rw [hin, hout]; exact hex
  · intro k hk f u hv hr
    obtain ⟨a, ha, hw, hpl, hka⟩ := (pwr k).mp hk
    subst hka
    rw [hout] at hv hr
    exact hrec.1 a ha hw hpl f u hv hr
  · intro k hk f u hv hr
    rw [hin] at hv ⊢; rw [hout] at hr
    exact hrec.2 k (fun h => hk ((pwr k).mpr h)) f u hv hr
  · intro a ha
    rw [G.acc e he] at ha
    exact hP.permits _ _ hinv a ha

/-- The flow's bookkeeping holds in every execution graph. -/
theorem protocol_wf (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2))) :
    (flow P X val src).wf X where
  wd_nodup e := by simp only [flow]; split <;> simp
  wd_hb e w he hw := by
    simp only [flow] at hw
    split at hw
    · rename_i hwd
      simp at hw; subst hw
      obtain ⟨hs, hsw⟩ := src_sw G hP he (Or.inl hwd)
      exact Relation.TransGen.single ⟨hs, he, Or.inr hsw⟩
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
  pers_idem := hP.pers_idem
  pers_core := hP.pers_core
  wd_lt e w he hw := by
    simp only [flow] at hw ⊢
    split at hw
    · rename_i hwd
      simp at hw; subst hw
      exact G.src_lt e he (hP.wd_op _ _ hwd).1
    · simp at hw
  cp_lt e w he hw := by
    simp only [flow] at hw ⊢
    split at hw
    · rename_i hc
      simp at hw; subst hw
      exact G.src_lt e he (hP.copy_op _ _ hc).1
    · simp at hw
  cp_hb e w he hw := by
    simp only [flow] at hw
    split at hw
    · rename_i hc
      simp at hw; subst hw
      obtain ⟨hs, hsw⟩ := src_sw G hP he (Or.inr hc)
      exact Relation.TransGen.single ⟨hs, he, Or.inr hsw⟩
    · simp at hw
  init_valid := hinit

/-- The invariant, the value premise and the message invariant, by
    induction along the rank order. `hVR` establishes the value premise of
    an event from the justification of everything ranked below it. -/
theorem inv_all (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2)))
    (hVR : ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e)) :
    ∀ n e, X.rank e = n → e < X.N →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) ∧
      VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e) ∧
      ((opAt P X val e).writes (val e) = true →
        Msg (opAt P X val e).loc ((opAt P X val e).wval (val e)) (st P X val src e).2) ∧
      (flow P X val src).good X perm P.record (fun e => pwAt P X val e) e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e hr he
  -- the source of a taking read already satisfies the message invariant
  have srcMsg : ∀ e', e' < X.N → X.rank e' ≤ n →
      (P.withdraws (ctl P X val (X.th e') (X.ix e')) (val e') = true ∨
        P.copies (ctl P X val (X.th e') (X.ix e')) (val e') = true) →
      Msg (opAt P X val e').loc (val e') (st P X val src (src e')).2 := by
    intro e' he' hle hw
    have hrd : (opAt P X val e').reads = true := by
      rcases hw with hw | hw
      · exact (hP.wd_op _ _ hw).1
      · exact (hP.copy_op _ _ hw).1
    have hsr := src_rank G hP he' hw
    have hs := (src_sw G hP he' hw).1
    exact src_msg G he' hrd (ih (X.rank (src e')) (by omega) (src e') rfl hs).2.2.1
  have goodBelow : ∀ x, x < X.N → X.rank x < n →
      (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x :=
    fun x hx hlt => (ih _ hlt x rfl hx).2.2.2
  -- what an event consumes is valid
  have valAt : ∀ x, x < X.N → X.rank x ≤ n →
      valid (join (Flow.pre X (flow P X val src) x) (inbox P X val src x)) := by
    intro x hx hle
    rw [← inS_eq hP x]
    exact inS_valid G.hX (protocol_wf G hP hinit) hx
      (fun y hy hb => (goodBelow y hy (Nat.lt_of_lt_of_le (rank_hb G.hX hb) hle)).1)
  have hpre : Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) := by
    by_cases h0 : X.ix e = 0
    · simp only [Flow.pre, flow, h0, ite_true]
      have := hP.start (X.th e)
      simp only [ctl]; exact this
    · obtain ⟨hp, _, _, hpr⟩ := prev_facts G.hX he h0
      have ihp := ih _ (by omega) _ rfl hp
      have := (step_at G hP hp ihp.1 ihp.2.1 (valAt _ hp (by omega)) (srcMsg _ hp (by omega))).1
      rw [ctl_prev G.hX he h0]
      simp only [Flow.pre, flow, h0, ite_false]
      rw [st_eq G hP hp]
      exact this
  have hvr := hVR e he (fun x hx hlt => goodBelow x hx (by omega)) hpre
  have hval := valAt e he (by omega)
  refine ⟨hpre, hvr, fun hw => ?_, good_at G hP he hpre hvr hval (srcMsg e he (by omega))⟩
  have := (step_at G hP he hpre hvr hval (srcMsg e he (by omega))).2.2.1 hw
  rw [st_eq G hP he]
  exact this

/-- Every event is justified. -/
theorem protocol_good (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2)))
    (hVR : ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e))
    (e : Nat) (he : e < X.N) :
    (flow P X val src).good X perm P.record (fun e => pwAt P X val e) e :=
  (inv_all G hP hinit hVR _ e rfl he).2.2.2

/-- Per-thread proofs give a Stake flow for every execution graph. -/
theorem protocol_ok (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR)
    (hVR : ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e))
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2))) :
    (flow P X val src).ok X perm :=
  ⟨protocol_wf G hP hinit, fun e he => (protocol_good G hP hinit hVR e he).1,
    fun e a he ha => (protocol_good G hP hinit hVR e he).2.2 a ha⟩

/-- So the program is race-free: any two conflicting accesses by different
    threads are ordered by happens-before. -/
theorem protocol_drf (G : GraphOk P X val src mo) (hP : P.ok perm Inv Msg VR)
    (hVR : ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      VR (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e))
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2)))
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 := by
  by_cases h12 : X.hb e1 e2
  · exact Or.inl h12
  by_cases h21 : X.hb e2 e1
  · exact Or.inr h21
  exact absurd hc (drf X G.hX perm _ (protocol_ok G hP hVR hinit) e1 e2 h1 h2 hth a1 a2 ha1 ha2 h12 h21)

/-- For protocols that hold for every value read, the value premise is
    trivial. -/
theorem vr_true : ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      (fun (_ : S) (_ : Nat) (_ : R) => True) (ctl P X val (X.th e) (X.ix e)) (val e)
        (Flow.pre X (flow P X val src) e) :=
  fun _ _ _ _ => trivial

/-- The facts about plain reads that every execution of a program whose
    cells are accessed at one size and one mode satisfies (RC11): a plain
    read reads a plain write of its cell and returns its value; the source
    is earlier in the rank order (no load buffering); no write to the cell
    happens between the source and the read (coherence). -/
structure PlainGraph (P : Prog S R) (X : Exec) (val src : Nat → Nat) : Prop where
  plain_src : ∀ e a, e < X.N → X.acc e = some a → a.write = false → a.atomic = false →
    (opAt P X val e).reads = false →
    src e < X.N ∧ plainWrite X (src e) (cellOf a) ∧ val e = pwAt P X val (src e) ∧
    X.rank (src e) < X.rank e ∧
    ∀ w, plainWrite X w (cellOf a) → ¬ (X.hb (src e) w ∧ X.hb w e)

/-- For protocols that use a plain read's value, the value premise holds
    in every execution: records agree, the threads start recording
    nothing, and the plain-read facts hold. -/
theorem vread_ok (G : GraphOk P X val src mo) (PG : PlainGraph P X val src)
    (hpos : ∀ s a, (P.op s).acc = some a → 0 < a.size)
    (agree : ∀ x y k u, valid (join x y) → P.record x k = some u → P.record (join x y) k = some u)
    (init_rec : ∀ k, P.record (big (List.range X.nt) (fun t => (P.start t).2)) k = none)
    (hP : P.ok perm Inv Msg P.vread)
    (hinit : valid (big (List.range X.nt) (fun t => (P.start t).2))) :
    ∀ e, e < X.N →
      (∀ x, x < X.N → X.rank x < X.rank e →
        (flow P X val src).good X perm P.record (fun e => pwAt P X val e) x) →
      Inv (ctl P X val (X.th e) (X.ix e)) (Flow.pre X (flow P X val src) e) →
      P.vread (ctl P X val (X.th e) (X.ix e)) (val e) (Flow.pre X (flow P X val src) e) := by
  intro e he hg hinv a ha hw hpl hrd u hu
  have hacc : X.acc e = some a := by rw [G.acc e he]; exact ha
  obtain ⟨s_lt, s_w, s_val, s_rank, s_coh⟩ := PG.plain_src e a he hacc hw hpl hrd
  have pe := hP.permits _ _ hinv a ha
  have hW := protocol_wf G hP hinit
  have pos : ∀ e a, e < X.N → X.acc e = some a → 0 < a.size := fun e a he h =>
    hpos _ a (by rw [G.acc e he] at h; exact h)
  exact value_read G.hX hW agree pos init_rec val src he hacc hpl hg pe s_lt s_w s_val s_rank s_coh hu

end Proof
end Storage.Graph

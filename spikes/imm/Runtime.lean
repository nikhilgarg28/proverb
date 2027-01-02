import Heap
namespace Runtime
open IMM Corp

inductive Kind where
  | thread (agent : Nat)
  | task
  deriving DecidableEq, Repr

def fits : Kind → Nat → Prop | .thread t, u => t = u | .task, _ => True

structure Slot where
  parent : Nat
  kind : Kind
  signal : Event
  continuation : Nat
  deriving DecidableEq, Repr

structure State where
  jobs : Book Slot
  heap : Heap.Bank

def Running (s : State) (j t : Nat) := ∃ slot, s.jobs j = some (.cpu t,slot)
def idle (s : State) (t : Nat) := ∀ j, ¬Running s j t

-- The carrier of one job is unique by construction. The converse must
-- also be proved: one carrier cannot run two distinct jobs.
def unique (s : State) := ∀ i j t, Running s i t → Running s j t → i = j
def pinned (s : State) := ∀ j t slot, s.jobs j = some (.cpu t,slot) → fits slot.kind t
def held (s : State) := ∀ k j c, s.heap k = some (.job j,c) →
  ∃ owner slot, s.jobs j = some (owner,slot) ∧ owner ≠ .retired

structure Inv (g : Graph) (s : State) : Prop where
  ordered : Heap.safe g s.heap
  exclusive : unique s
  affinity : pinned s
  custody : held s

def all : Nat → Bool := fun _ => true
def spawn (s : State) (j child : Nat) (kind : Kind) (send : Event) (pc : Nat)
    (pick : Heap.Region) : State :=
  ⟨change s.jobs child (some (.queued,⟨j,kind,send,pc⟩)),
   move s.heap (.job j) (.job child) pick⟩
def poll (s : State) (j t : Nat) (slot : Slot) (recv : Event) : State :=
  ⟨change s.jobs j (some (.cpu t,{slot with signal := recv})),s.heap⟩
def park (s : State) (j : Nat) (slot : Slot) (send : Event) (pc : Nat) (done : Bool) : State :=
  ⟨change s.jobs j (some (if done then .finished else .queued,
    {slot with signal := send, continuation := pc})),s.heap⟩
def joinJob (s : State) (j : Nat) (slot : Slot) : State :=
  ⟨change s.jobs j (some (.retired,slot)),move s.heap (.job j) (.job slot.parent) all⟩

-- Thread creation, task submission, resumption and completion use the same
-- publication protocol. The originating write, not its numeric value, is named.
structure Send (g : Graph) (t : Nat) (e : Event) : Prop where
  live : g.E e
  carrier : e.tid = t
  writes : g.W e
  rel : g.RelOrd e

structure Receive (g : Graph) (t : Nat) (e r : Event) : Prop where
  carrier : r.tid = t
  source : g.rf e r
  acquire : g.Acq r

def Publish (g : Graph) (s : State) (j : Nat) (pick : Heap.Region) (e : Event) :=
  ∀ k c, s.heap k = some (.job j,c) → pick k → Heap.After g c.log e

inductive Step (g : Graph) : State → State → Prop where
  | spawnJob {s j t child kind send pc pick} :
      Running s j t → s.jobs child = none → Send g t send → Publish g s j pick send →
      Step g s (spawn s j child kind send pc pick)
  | dispatch {s j t slot recv} :
      s.jobs j = some (.queued,slot) → idle s t → fits slot.kind t →
      Receive g t slot.signal recv → Step g s (poll s j t slot recv)
  | suspend {s j t slot send pc} :
      s.jobs j = some (.cpu t,slot) → slot.kind = .task →
      Send g t send → g.sb slot.signal send → Publish g s j all send →
      Step g s (park s j slot send pc false)
  | finish {s j t slot send result} :
      s.jobs j = some (.cpu t,slot) → Send g t send → g.sb slot.signal send →
      Publish g s j all send → Step g s (park s j slot send result true)
  | collect {s j t slot recv} :
      s.jobs j = some (.finished,slot) → Running s slot.parent t →
      Receive g t slot.signal recv → Step g s (joinJob s j slot)
  | alloc {s j t p} : Running s j t → Heap.Fresh s.heap p →
      Step g s {s with heap := Heap.allocate s.heap j p}
  | access {s j t k c a e} : Running s j t → e.tid = t → e.real →
      Heap.Access g s.heap j k c a e →
      Step g s {s with heap := Heap.step s.heap j k c a e}
  | free {s j t p} : Running s j t → Heap.Partial s.heap j p (fun _ => none) →
      Step g s {s with heap := Heap.free s.heap j p}

variable {g : Graph} {s s' : State} {j t : Nat} {slot : Slot}

theorem oneCarrier (a : Running s j t) {u} (b : Running s j u) : t = u := by
  obtain ⟨_,a⟩ := a; obtain ⟨_,b⟩ := b; grind

theorem runningNoPoll (run : Running s j t) (q : Slot) : s.jobs j ≠ some (.queued,q) := by
  obtain ⟨_,a⟩ := run; grind

-- Moving a portfolio along a publication carries the clock of its last access.
theorem transferOrder {u k c send recv next pick} (ok : g.Legal)
    (pub : Publish g s j pick send) (sent : Send g t send) (got : Receive g u send recv)
    (h : s.heap k = some (.job j,c)) (sel : pick k) (later : g.sb recv next) :
    Heap.After g c.log next := by
  intro x xs hx
  exact Path.more (pub k c h sel x xs hx)
    (.more (Graph.direct ok.toWF sent.rel got.source got.acquire) (Graph.sbHB later))

-- Updating one job record preserves carrier exclusivity if a new CPU is idle.
def setJob (s : State) (j : Nat) (h : Holder) (q : Slot) : State :=
  ⟨change s.jobs j (some (h,q)),s.heap⟩
theorem control (ok : Inv g s) {h : Holder} {q : Slot}
    (cpu : ∀ u, h = .cpu u → idle s u ∧ fits q.kind u) :
    unique (setJob s j h q) ∧ pinned (setJob s j h q) := by
  constructor
  · rintro i k u ⟨p,hp⟩ ⟨r,hr⟩
    by_cases a : i = j <;> by_cases b : k = j <;> simp [setJob,change,a,b] at hp hr
    · exact a.trans b.symm
    · exact ((cpu u hp.1).1 k ⟨r,hr⟩).elim
    · exact ((cpu u hr.1).1 i ⟨p,hp⟩).elim
    exact ok.exclusive i k u ⟨_,hp⟩ ⟨_,hr⟩
  intro i u p hp
  by_cases a : i = j <;> simp [setJob,change,a] at hp
  · rw [← hp.2]; exact (cpu u hp.1).2
  exact ok.affinity i u p hp

theorem keepHeld (ok : Inv g s) {h : Holder} {q : Slot} (alive : h ≠ .retired) :
    held (setJob s j h q) := by
  intro k i c own
  by_cases e : i = j
  · subst i; exact ⟨h,q,changed ..,alive⟩
  obtain ⟨w,l,hw,ne⟩ := ok.custody k i c own
  exact ⟨w,l,by simp [setJob,change,e,hw],ne⟩

theorem moveHeld (ok : Inv g s) {src dst : Nat} {pick : Heap.Region}
    (out : Book Slot)
    (dest : ∃ w q, out dst = some (w,q) ∧ w ≠ .retired)
    (pres : ∀ i k, i ≠ dst → ¬(i = src ∧ pick k) → out i = s.jobs i) :
    held ⟨out,move s.heap (.job src) (.job dst) pick⟩ := by
  intro k i c own
  change move _ _ _ _ _ = _ at own
  cases a : s.heap k with
  | none => simp [move,a] at own
  | some pair =>
    obtain ⟨u,v⟩ := pair
    simp [move,a] at own
    by_cases e : i = dst
    · subst i; exact dest
    have old : u = .job i ∧ ¬(i = src ∧ pick k) := by
      split at own <;> grind
    have live := ok.custody k i v (by rw [a,old.1])
    change ∃ w q, out i = some (w,q) ∧ _
    rw [pres i k e old.2]; exact live

theorem preserve (ok : Inv g s) (st : Step g s s') : Inv g s' := by
  cases st with
  | @spawnJob i _ child kind send pc pick _ _ _ _ =>
    have h := @control g s child ok .queued ⟨i,kind,send,pc⟩ (by simp)
    refine ⟨Heap.safeMove ok.ordered _ _ _,h.1,h.2,?_⟩
    apply moveHeld ok
    · exact ⟨.queued,_,changed ..,by decide⟩
    exact fun _ _ ne _ => frame _ ne _
  | @dispatch i u q r _ free fit _ =>
    have h := @control g s i ok (.cpu u) {q with signal := r} (by simp [free,fit])
    exact ⟨ok.ordered,h.1,h.2,keepHeld ok (by simp)⟩
  | @suspend i _ q w pc _ _ _ _ _ =>
    have h := @control g s i ok .queued {q with signal := w,continuation := pc} (by simp)
    exact ⟨ok.ordered,h.1,h.2,keepHeld ok (by simp)⟩
  | @finish i _ q w v _ _ _ _ =>
    have h := @control g s i ok .finished {q with signal := w,continuation := v} (by simp)
    exact ⟨ok.ordered,h.1,h.2,keepHeld ok (by simp)⟩
  | @collect i u q r done parent _ =>
    have h := @control g s i ok .retired q (by simp)
    refine ⟨Heap.safeMove ok.ordered _ _ _,h.1,h.2,?_⟩
    obtain ⟨l,run⟩ := parent
    have diff : q.parent ≠ i := by grind
    apply moveHeld ok
    · exact ⟨.cpu u,l,by simp [change,diff,run],by simp⟩
    intro a k _ other
    have n : a ≠ i := fun e => other ⟨e,rfl⟩
    exact frame _ n _
  | @alloc i u p run _ =>
    refine ⟨Heap.safeAlloc ok.ordered _ _,ok.exclusive,ok.affinity,?_⟩
    intro k m c own
    change Heap.allocate _ _ _ _ = _ at own
    unfold Heap.allocate at own
    split at own
    · simp at own; obtain ⟨q,e⟩ := run
      exact ⟨.cpu u,q,by rw [← own.1]; exact e,by simp⟩
    exact ok.custody k m c own
  | @access i u key z a e run _ _ op =>
    refine ⟨Heap.preserve op ok.ordered,ok.exclusive,ok.affinity,?_⟩
    intro k m c own
    change Heap.step _ _ _ _ _ _ _ = _ at own
    by_cases diff : k = key
    · simp [Heap.step,diff] at own; obtain ⟨q,f⟩ := run
      exact ⟨.cpu u,q,by rw [← own.1]; exact f,by simp⟩
    simp [Heap.step,change,diff] at own
    exact ok.custody k m c own
  | @free i _ p _ _ =>
    refine ⟨Heap.safeMove ok.ordered _ _ _,ok.exclusive,ok.affinity,?_⟩
    intro k m c own
    change Heap.free _ _ _ _ = _ at own
    cases a : s.heap k with
    | none => simp [Heap.free,move,a] at own
    | some pair =>
      obtain ⟨h,v⟩ := pair
      simp [Heap.free,move,a] at own
      have eq : h = .job m := by split at own <;> grind
      exact ok.custody k m v (by rw [a,eq])

inductive Steps (g : Graph) : State → State → Prop where
  | nil (s : State) : Steps g s s
  | cons {a b c} : Step g a b → Steps g b c → Steps g a c

theorem invariant (ok : Inv g s) (run : Steps g s s') : Inv g s' := by
  induction run with
  | nil => exact ok
  | cons h _ ih => exact ih (preserve ok h)

-- A collected handle is a tombstone even across an arbitrary execution suffix.
theorem retired (h : s.jobs j = some (.retired,slot)) (st : Step g s s') :
    s'.jobs j = some (.retired,slot) := by
  cases st <;> simp [spawn,poll,park,joinJob,change,h] <;> grind

theorem joinedOnce {endState : State} (st : Steps g (joinJob s j slot) endState)
    (q : Slot) : endState.jobs j ≠ some (.finished,q) := by
  suffices keep : ∀ {u v}, Steps g u v → u.jobs j = some (.retired,slot) →
      v.jobs j = some (.retired,slot) by
    have h := keep st (changed ..)
    simp [h]
  intro u v p h
  induction p with
  | nil => exact h
  | cons a _ ih => exact ih (retired h a)
end Runtime

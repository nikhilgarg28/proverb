import Corp
namespace Heap
open Corp IMM

-- One word per key. A block's shape is a set of nonoverlapping keys. Scope
-- and lifetime are logical. Retired keys retain history and cannot be reissued.
structure Cell where
  log : List Event
  value : Option Event

abbrev Bank := Book Cell
def vacant : Cell := ⟨[],none⟩
def Region := Nat → Bool

def Fresh (b : Bank) (p : Region) := ∀ k, p k → b k = none
def allocate (b : Bank) (j : Nat) (p : Region) : Bank :=
  fun k => if p k then some (.job j,vacant) else b k
def Partial (b : Bank) (j : Nat) (p : Region) (mask : Nat → Option Event) :=
  ∀ k, p k → ∃ c, b k = some (.job j,c) ∧ c.value = mask k
def finish (b : Bank) (j : Nat) (p : Region) :=
  ∀ k, p k → ∃ c w, b k = some (.job j,c) ∧ c.value = some w
def free (b : Bank) (j : Nat) (p : Region) := move b (.job j) .retired p

def units (p : Region) : Stake := ⟨fun k => (p k).toNat⟩
theorem mint {b p} (h : Fresh b p) (j) : Exchange b (allocate b j p) empty (units p) := by
  intro f ok k
  have old := ok k
  simp only [merge,empty,Nat.zero_add] at old
  simp only [merge,units,allocate,old]
  cases e : p k <;> simp
  rw [h k e]

theorem start (b j p) : Partial (allocate b j p) j p (fun _ => none) :=
  fun _ h => ⟨vacant,by simp [allocate,h],rfl⟩

theorem freeOnce {b j p} (h : Partial b j p (fun _ => none)) {k} (inP : p k) :
    ∃ c, free b j p k = some (.retired,c) := by
  obtain ⟨c,e,_⟩ := h _ inP
  exact ⟨c,transferred e _ inP⟩

theorem splitPartial {b j p m} (h : Partial b j p m) (q : Region) :
    Partial b j (fun k => p k && q k) m ∧ Partial b j (fun k => p k && !q k) m :=
  ⟨fun k e => h k (by simp_all),fun k e => h k (by simp_all)⟩

theorem combine {b j p q m} (l : Partial b j p m) (r : Partial b j q m) :
    Partial b j (fun k => p k || q k) m := by
  intro k e
  simp at e; exact e.elim (l k) (r k)

theorem pack {b j p m} (h : Partial b j p m) (all : ∀ k, p k → (m k).isSome) :
    finish b j p := by
  intro k hp
  obtain ⟨c,e,v⟩ := h k hp
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (all k hp)
  exact ⟨c,w,e,v.trans hw⟩

theorem cannotPack {b j p m k} (h : Partial b j p m) (hp : p k) (hole : m k = none) :
    ¬finish b j p := by
  obtain ⟨c,e,v⟩ := h k hp
  intro bad
  obtain ⟨c',w,e',v'⟩ := bad k hp
  grind

inductive Kind where | init | load | store | take
  deriving DecidableEq, Repr

def applyOp (c : Cell) (a : Kind) (e : Event) : Cell :=
  ⟨e :: c.log, match a with | .take => none | .load => c.value | _ => some e⟩

def step (b : Bank) (j k : Nat) (c : Cell) (a : Kind) (e : Event) :=
  change b k (some (.job j,applyOp c a e))

-- Local checks. Every access must be later than the previous use, including
-- across a change of agent. Handoffs below derive that fact via release/acquire.
def After (g : Graph) (log : List Event) (e : Event) :=
  ∀ x xs, log = x::xs → g.hb x e

structure Access (g : Graph) (b : Bank) (j k : Nat) (c : Cell) (a : Kind) (e : Event) : Prop where
  own : b k = some (.job j,c)
  issued : g.E e
  loc : (g.lab e).loc = some k
  kind : match a with | .init | .store => g.W e | _ => g.R e
  state : match a with | .init => c.value = none | _ => c.value.isSome = true
  order : After g c.log e

def safe (g : Graph) (b : Bank) :=
  ∀ k h c, b k = some (h,c) → c.log.Pairwise (fun x y => g.hb y x)

variable {g : Graph} {b : Bank} {j k : Nat} {c : Cell} {a : Kind} {e : Event}

theorem stepFrame (h : Access g b j k c a e) (s : Stake) :
    Exchange b (step b j k c a e) s s := by
  apply exchange; intro i
  by_cases eq : i = k
  · subst i; simp [step,h.own]
  simp [step,change,eq]

theorem stepMask {p m} (h : Partial b j p m) (_op : Access g b j k c a e) :
    Partial (step b j k c a e) j p (fun i => if i = k then (applyOp c a e).value else m i) := by
  intro i hi
  by_cases eq : i = k
  · subst i; exact ⟨_,changed ..,by simp⟩
  obtain ⟨d,f,v⟩ := h i hi
  exact ⟨d,by simp [step,change,eq,f],by simp [v,eq]⟩

theorem preserve (op : Access g b j k c a e) (ok : safe g b) :
    safe g (step b j k c a e) := by
  intro i h v atI
  by_cases n : i = k
  · subst i
    simp [step] at atI
    rw [← atI.2]
    have old := ok k _ _ op.own
    apply List.pairwise_cons.mpr
    refine ⟨?_,old⟩
    intro y hy
    cases l : c.log with
    | nil => simp [l] at hy
    | cons x xs =>
      have edge := op.order x xs l
      rw [l] at old hy
      rcases List.mem_cons.mp hy with rfl|tail
      · exact edge
      exact Path.more ((List.pairwise_cons.mp old).1 _ tail) edge
  simp [step,change,n] at atI
  exact ok i h v atI

theorem safeMove (ok : safe g b) (u v pick) : safe g (move b u v pick) := by
  intro i h c' eq
  unfold move at eq
  cases q : b i with
  | none => simp [q] at eq
  | some pair =>
    obtain ⟨owner,d⟩ := pair
    simp [q] at eq
    rw [← eq.2]; exact ok _ _ _ q

theorem safeAlloc (ok : safe g b) (u p) : safe g (allocate b u p) := by
  intro i h d eq
  unfold allocate at eq
  split at eq
  · simp at eq; rw [← eq.2]; exact List.Pairwise.nil
  exact ok _ _ _ eq

-- Closed executions account for every real write on the key. Any newer
-- modification than the chosen write has to occur in the future of this read.
theorem readValue (ok : g.Legal) {r w : Event} {future between past : List Event}
    (wr : g.W w) (ew : g.E w) (real : w.real)
    (rd : g.R r) (er : g.E r) (same : g.same w r)
    (chain : (future ++ r :: (between ++ w :: past)).Pairwise (fun x y => g.hb y x))
    (quiet : ∀ v ∈ between, ¬g.W v)
    (covered : ∀ v, g.E v → g.W v → g.same w v → v.real →
      v ∈ future ++ r :: (between ++ w :: past)) :
    g.rf w r ∧ (g.lab w).val = (g.lab r).val := by
  obtain ⟨_,tail,outer⟩ := List.pairwise_append.mp chain
  obtain ⟨seen,older⟩ := List.pairwise_cons.mp tail
  apply Graph.latest ok ew wr er rd same (seen w (by simp))
  intro v co
  have ev := (ok.coE co).2
  have vw := (ok.coD co).2
  have impossible : g.hb v w → False := fun h =>
    ok.coherence v ⟨w,h,.inr (.inl ⟨v,co,.inl rfl⟩)⟩
  have vr : v.real := by
    cases v with
    | step => trivial
    | init => exact (impossible (Graph.sbHB ⟨ev,ew,by cases w <;> first | trivial | contradiction⟩)).elim
  have mem := covered v ev vw (ok.coLoc co) vr
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with later | rfl | gap | rfl | prior
  · exact outer v later r (by simp)
  · have bad : ∀ l : Label, l.reads → ¬l.writes := by intro l; cases l <;> simp [Label.reads,Label.writes]
    exact (bad _ rd vw).elim
  · exact (quiet _ gap vw).elim
  · exact (ok.coIrr _ co).elim
  exact (impossible ((List.pairwise_cons.mp (List.pairwise_append.mp older).2.1).1 _ prior)).elim
end Heap

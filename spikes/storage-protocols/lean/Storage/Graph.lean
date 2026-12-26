/-
Weak memory: Stakes rule out data races in ANY execution graph.

An execution is a finite set of events (thread, position), program order,
and a synchronizes-with relation `sw` (release writes or fences to acquire
reads or fences, through release sequences: whatever the memory model
says). Happens-before is `(po ∪ sw)⁺`. We assume only that `hb` is
acyclic (given as a numbering `rank` that increases along po and sw).

We do NOT assume sequential consistency, a total order of memory events,
anything about which write a read reads from, or that `po ∪ rf` is
acyclic (no "no thin air" axiom). So the result covers RC11, LLVM's model
and IMM, including load buffering and Codex's dependency counterexample.

A Stake flow annotates each event with what its thread holds before and
after it, the messages it deposits, and which messages it withdraws. An
event may deposit several messages (`msrc m` is the event that deposits
message `m`), each withdrawn by at most one event: so one write read by
many loads can hand each of them its own piece (addressed messages). The rules: each event's change is frame-preserving (the
`Exchange` rule), a message can be withdrawn only by an event it
happens-before, and only once. A Corp proves that its protocol admits
such a flow (`Lock` below does, from RMW atomicity).

Theorem `drf`: if every memory access is permitted by its thread's
holding, and the Charter keeps conflicting accesses apart (`separate`),
then every two conflicting accesses are ordered by happens-before: the
program has no data race. Conflict is Rust/C++20's: overlapping bytes, at
least one write, unless both are atomic with the SAME range (mixed-size
atomics conflict). Atomic/plain mode switches and per-byte atomic memcpy
need no extra rule: they are just accesses.

Theorem `reads_latest` (Coherence section): in a race-free execution a
plain read reads the happens-before-latest write, so sequential reasoning
about plain memory (Heap's Init values) holds under weak memory.
-/
import Storage.Charter

namespace Storage.Graph
open Charter Classical

structure Access where
  blk : Nat
  off : Nat
  size : Nat
  write : Bool
  atomic : Bool

/-- Two accesses overlap when some byte lies in both ranges (a zero-size access touches nothing). -/
def overlap (a b : Access) : Prop :=
  a.blk = b.blk ∧ ∃ k, a.off ≤ k ∧ k < a.off + a.size ∧ b.off ≤ k ∧ k < b.off + b.size
def sameRange (a b : Access) : Prop := a.blk = b.blk ∧ a.off = b.off ∧ a.size = b.size
def conflict (a b : Access) : Prop :=
  overlap a b ∧ (a.write = true ∨ b.write = true) ∧ ¬ (a.atomic = true ∧ b.atomic = true ∧ sameRange a b)

/-- Events are numbered 0..N-1; `id t j` is thread t's j-th event. -/
structure Exec where
  nt : Nat
  len : Nat → Nat
  N : Nat
  th : Nat → Nat
  ix : Nat → Nat
  id : Nat → Nat → Nat
  acc : Nat → Option Access
  sw : Nat → Nat → Prop
  rank : Nat → Nat

namespace Exec
variable (X : Exec)

def po (e e' : Nat) : Prop := X.th e = X.th e' ∧ X.ix e < X.ix e'
def step (e e' : Nat) : Prop := e < X.N ∧ e' < X.N ∧ (X.po e e' ∨ X.sw e e')
def hb : Nat → Nat → Prop := Relation.TransGen X.step

structure ok : Prop where
  th_lt : ∀ e, e < X.N → X.th e < X.nt
  ix_lt : ∀ e, e < X.N → X.ix e < X.len (X.th e)
  id_lt : ∀ t j, t < X.nt → j < X.len t → X.id t j < X.N
  th_id : ∀ t j, t < X.nt → j < X.len t → X.th (X.id t j) = t
  ix_id : ∀ t j, t < X.nt → j < X.len t → X.ix (X.id t j) = j
  id_th : ∀ e, e < X.N → X.id (X.th e) (X.ix e) = e
  rank_po : ∀ e e', e < X.N → e' < X.N → X.po e e' → X.rank e < X.rank e'
  rank_sw : ∀ e e', X.sw e e' → X.rank e < X.rank e'
end Exec

structure Flow (R : Type) [Charter R] where
  init : Nat → R      -- each thread's holding before its first event
  post : Nat → R      -- the holding after each event
  M    : Nat          -- messages are numbered 0..M-1
  msrc : Nat → Nat := id   -- the event that deposits each message
  dep  : Nat → R      -- what each message carries
  wd   : Nat → List Nat   -- the messages each event withdraws (each at most once)
  cp   : Nat → List Nat := fun _ => []   -- messages whose persistent part it copies
  pers : R → R := fun _ => empty         -- the persistent (duplicable) part of a Stake

/-- The messages an event deposits, and their sum. -/
def Flow.msgs {R : Type} [Charter R] (Φ : Flow R) (e : Nat) : List Nat :=
  (List.range Φ.M).filter (fun m => decide (Φ.msrc m = e))
def Flow.out {R : Type} [Charter R] (Φ : Flow R) (e : Nat) : R := big (Φ.msgs e) Φ.dep

def Flow.pre {R : Type} [Charter R] (X : Exec) (Φ : Flow R) (e : Nat) : R :=
  if X.ix e = 0 then Φ.init (X.th e) else Φ.post (X.id (X.th e) (X.ix e - 1))

/-- When each event deposits one message, numbered by the event. -/
theorem Flow.out_id {R : Type} [Charter R] {Φ : Flow R} (h : Φ.msrc = id) {e : Nat} (he : e < Φ.M) :
    Φ.out e = Φ.dep e := by
  unfold Flow.out Flow.msgs
  rw [← big_filter]
  have : (fun m => if decide (Φ.msrc m = e) = true then Φ.dep m else (empty : R)) =
      (fun m => if m = e then Φ.dep e else empty) := by
    funext m; rw [h]; by_cases hm : m = e
    · subst hm; simp
    · simp [hm]
  rw [this]; exact big_single _ e _ (List.mem_range.mpr he) List.nodup_range

/-- What a Stake permits, and the one law that rules out races. -/
structure Perm (R : Type) [Charter R] where
  perm : R → Access → Prop
  separate : ∀ x y a b, valid (join x y) → perm x a → perm y b → ¬ conflict a b

/-- One event's exchange: what it held before, plus the messages it
    withdraws and the persistent parts it copies, become what it holds
    after plus what it deposits, against every frame. -/
def Flow.exchAt {R : Type} [Charter R] (X : Exec) (Φ : Flow R) (e : Nat) : Prop :=
  ∀ f, valid (join (join (join (Φ.pre X e) (big (Φ.wd e) Φ.dep)) (big (Φ.cp e) (fun w => Φ.pers (Φ.dep w)))) f) →
    valid (join (join (Φ.post e) (Φ.out e)) f)

/-- The bookkeeping facts of a flow, apart from each event's exchange. -/
structure Flow.wf {R : Type} [Charter R] (X : Exec) (Φ : Flow R) : Prop where
  wd_nodup : ∀ e, (Φ.wd e).Nodup
  wd_lt : ∀ e w, e < X.N → w ∈ Φ.wd e → w < Φ.M
  wd_hb : ∀ e w, e < X.N → w ∈ Φ.wd e → X.hb (Φ.msrc w) e
  wd_once : ∀ e e' w, e < X.N → e' < X.N → w ∈ Φ.wd e → w ∈ Φ.wd e' → e = e'
  pers_idem : ∀ a, join (Φ.pers a) (Φ.pers a) = Φ.pers a
  pers_core : ∀ a, join (Φ.pers a) a = a
  cp_lt : ∀ e w, e < X.N → w ∈ Φ.cp e → w < Φ.M
  cp_hb : ∀ e w, e < X.N → w ∈ Φ.cp e → X.hb (Φ.msrc w) e
  init_valid : valid (big (List.range X.nt) Φ.init)

structure Flow.ok {R : Type} [Charter R] (X : Exec) (P : Perm R) (Φ : Flow R) : Prop
    extends Flow.wf X Φ where
  exch : ∀ e, e < X.N → Φ.exchAt X e
  permits : ∀ e a, e < X.N → X.acc e = some a → P.perm (Φ.pre X e) a

/-! ### Happens-before facts -/

theorem tg_head {α : Type} {r : α → α → Prop} {a b c : α} (h : r a b) (h' : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h' with
  | single h2 => exact Relation.TransGen.tail (Relation.TransGen.single h) h2
  | tail _ h2 ih => exact Relation.TransGen.tail ih h2

section
variable {X : Exec} (hX : X.ok)
include hX

theorem rank_step {e e' : Nat} (h : X.step e e') : X.rank e < X.rank e' := by
  obtain ⟨d, d', h⟩ := h
  rcases h with h | h
  · exact hX.rank_po e e' d d' h
  · exact hX.rank_sw e e' h

theorem rank_hb {e e' : Nat} (h : X.hb e e') : X.rank e < X.rank e' := by
  induction h with
  | single h => exact rank_step hX h
  | tail _ h ih => exact Nat.lt_trans ih (rank_step hX h)

theorem hb_irrefl (e : Nat) : ¬ X.hb e e := fun h => Nat.lt_irrefl _ (rank_hb hX h)

theorem hb_dom {e e' : Nat} (h : X.hb e e') : e < X.N ∧ e' < X.N := by
  induction h with
  | single h => exact ⟨h.1, h.2.1⟩
  | tail _ h ih => exact ⟨ih.1, h.2.1⟩

theorem po_of_lt {t i j : Nat} (ht : t < X.nt) (hj : j < X.len t) (hij : i < j) :
    X.step (X.id t i) (X.id t j) := by
  have hi : i < X.len t := Nat.lt_trans hij hj
  refine ⟨hX.id_lt t i ht hi, hX.id_lt t j ht hj, Or.inl ⟨?_, ?_⟩⟩
  · rw [hX.th_id t i ht hi, hX.th_id t j ht hj]
  · rw [hX.ix_id t i ht hi, hX.ix_id t j ht hj]; exact hij
end

/-! ### Cuts: downward-closed prefixes of every thread -/

section Cuts
variable {R : Type} [Charter R] (X : Exec) (Φ : Flow R)

def inCut (c : Nat → Nat) (e : Nat) : Prop := e < X.N ∧ X.ix e < c (X.th e)

structure Closed (c : Nat → Nat) : Prop where
  le : ∀ t, c t ≤ X.len t
  out : ∀ t, X.nt ≤ t → c t = 0
  down : ∀ e e', X.step e' e → inCut X c e → inCut X c e'

noncomputable def hold (c : Nat → Nat) (t : Nat) : R :=
  if c t = 0 then Φ.init t else Φ.post (X.id t (c t - 1))

noncomputable def active (c : Nat → Nat) (w : Nat) : R :=
  if inCut X c (Φ.msrc w) ∧ ¬ (∃ e, inCut X c e ∧ w ∈ Φ.wd e) then Φ.dep w else empty

/-- The persistent part of every message sent inside the cut: once sent,
    it stays in the books, whoever withdrew the message. -/
noncomputable def sent (c : Nat → Nat) (w : Nat) : R :=
  if inCut X c (Φ.msrc w) then Φ.pers (Φ.dep w) else empty

noncomputable def total (c : Nat → Nat) : R :=
  join (join (big (List.range X.nt) (hold X Φ c)) (big (List.range Φ.M) (active X Φ c)))
    (big (List.range Φ.M) (sent X Φ c))

def csize (c : Nat → Nat) : Nat := ((List.range X.nt).map c).sum

theorem down_hb {c : Nat → Nat} (hc : Closed X c) {e' e : Nat} (h : X.hb e' e) (he : inCut X c e) :
    inCut X c e' := by
  induction h with
  | single h => exact hc.down _ _ h he
  | tail _ h ih => exact ih (hc.down _ _ h he)

theorem sum_zero {l : List Nat} {c : Nat → Nat} (h : (l.map c).sum = 0) : ∀ t ∈ l, c t = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    intro t ht
    rcases List.mem_cons.mp ht with e | e
    · subst e; omega
    · exact ih (by omega) t e

theorem sum_zero_of_all {l : List Nat} {c : Nat → Nat} (h : ∀ t ∈ l, c t = 0) : (l.map c).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun t ht => h t (by simp [ht]))]

theorem sum_lt {l : List Nat} {c c' : Nat → Nat} {t : Nat} (ht : t ∈ l) (nd : l.Nodup)
    (hlt : c' t < c t) (heq : ∀ u ∈ l, u ≠ t → c' u = c u) : (l.map c').sum < (l.map c).sum := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have nal := (List.nodup_cons.mp nd).1
    by_cases e : a = t
    · subst e
      have : (l.map c').sum = (l.map c).sum := by
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (by simp [hu]) (fun x => nal (x ▸ hu))
      omega
    · have h1 := heq a (by simp) e
      have h2 := ih (by rcases List.mem_cons.mp ht with x | x; exact absurd x.symm e; exact x)
        (List.nodup_cons.mp nd).2 (fun u hu => heq u (by simp [hu]))
      omega

theorem exists_max (l : List Nat) (key : Nat → Nat) (hne : l ≠ []) :
    ∃ t ∈ l, ∀ u ∈ l, key u ≤ key t := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl; exact ⟨a, by simp, fun u hu => by simp at hu; subst hu; exact Nat.le_refl _⟩
    · obtain ⟨t, ht, hm⟩ := ih hl
      by_cases hk : key a ≤ key t
      · exact ⟨t, by simp [ht], fun u hu => by
          rcases List.mem_cons.mp hu with e | e
          · subst e; exact hk
          · exact hm u e⟩
      · exact ⟨a, by simp, fun u hu => by
          rcases List.mem_cons.mp hu with e | e
          · subst e; exact Nat.le_refl _
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hm u e) (Nat.lt_of_not_le hk))⟩

variable {X} {Φ} (hX : X.ok) (hΦ : Φ.wf X)
include hX hΦ

/-- The empty cut's total is the threads' initial holdings. -/
theorem total_empty (c : Nat → Nat) (hc : Closed X c) (hn : csize X c = 0) :
    total X Φ c = big (List.range X.nt) Φ.init := by
    have z := sum_zero hn
    have hz' : ∀ t, c t = 0 := fun t => by
      by_cases ht : t < X.nt
      · exact z t (List.mem_range.mpr ht)
      · exact hc.out t (Nat.le_of_not_lt ht)
    have h1 : big (List.range X.nt) (hold X Φ c) = big (List.range X.nt) Φ.init :=
      big_congr _ _ _ (fun t _ => by simp [hold, hz' t])
    have h2 : big (List.range Φ.M) (active X Φ c) = big (List.range Φ.M) (fun _ => (empty : R)) :=
      big_congr _ _ _ (fun w _ => by simp [active, inCut, hz'])
    have h3 : big (List.range Φ.M) (sent X Φ c) = big (List.range Φ.M) (fun _ => (empty : R)) :=
      big_congr _ _ _ (fun w _ => by simp [sent, inCut, hz'])
    unfold total; rw [h1, h2, h3, big_empty, unit, unit]

/-- A non-empty cut is a smaller cut plus its frontier event of greatest
    rank `e`, and the two totals differ exactly by `e`'s exchange: the
    smaller one is what `e` consumes plus a remainder `G`, this one is
    what `e` produces plus the same `G`. -/
theorem cut_step (c : Nat → Nat) (hc : Closed X c) (hz : csize X c ≠ 0) :
    ∃ e c' G, inCut X c e ∧ (∀ x, inCut X c' x ↔ inCut X c x ∧ x ≠ e) ∧ Closed X c' ∧
      csize X c' < csize X c ∧ (∀ x, inCut X c x → ¬ X.hb e x) ∧
      total X Φ c' = join (join (join (Φ.pre X e) (big (Φ.wd e) Φ.dep))
        (big (Φ.cp e) (fun w => Φ.pers (Φ.dep w)))) G ∧
      total X Φ c = join (join (Φ.post e) (Φ.out e)) G := by
    have hne : ((List.range X.nt).filter (fun t => decide (0 < c t))) ≠ [] := by
      intro h
      apply hz
      unfold csize
      have : ∀ t ∈ List.range X.nt, c t = 0 := by
        intro t ht
        have := List.filter_eq_nil_iff.mp h t ht
        simp at this; omega
      exact sum_zero_of_all this
    obtain ⟨t, htm, hmax⟩ := exists_max _ (fun u => X.rank (X.id u (c u - 1))) hne
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at htm
    obtain ⟨htn, hct⟩ := htm
    have hlen : c t - 1 < X.len t := by have := hc.le t; omega
    let e := X.id t (c t - 1)
    have heN : e < X.N := hX.id_lt t _ htn hlen
    have hthe : X.th e = t := hX.th_id t _ htn hlen
    have hixe : X.ix e = c t - 1 := hX.ix_id t _ htn hlen
    -- everything in the cut has rank at most e's
    have allLe : ∀ x, inCut X c x → X.rank x ≤ X.rank e := by
      intro x ⟨hxN, hxc⟩
      have hun : X.th x < X.nt := hX.th_lt x hxN
      have hfl : c (X.th x) - 1 < X.len (X.th x) := by have := hc.le (X.th x); omega
      have hf : X.rank x ≤ X.rank (X.id (X.th x) (c (X.th x) - 1)) := by
        by_cases ex : X.ix x = c (X.th x) - 1
        · have : X.id (X.th x) (c (X.th x) - 1) = x := by rw [← ex]; exact hX.id_th x hxN
          rw [this]; exact Nat.le_refl _
        · have := po_of_lt hX hun hfl (show X.ix x < c (X.th x) - 1 by omega)
          rw [hX.id_th x hxN] at this
          exact Nat.le_of_lt (rank_step hX this)
      exact Nat.le_trans hf (hmax (X.th x) (by simp [hun]; omega))
    have noAfter : ∀ x, inCut X c x → ¬ X.hb e x := fun x hx h =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (rank_hb hX h) (allLe x hx))
    have eIn : inCut X c e := ⟨heN, by rw [hthe, hixe]; omega⟩
    let c' : Nat → Nat := fun u => if u = t then c t - 1 else c u
    have inCut' : ∀ x, inCut X c' x ↔ inCut X c x ∧ x ≠ e := by
      intro x
      constructor
      · rintro ⟨hxN, hx⟩
        by_cases hxt : X.th x = t
        · simp only [c', hxt, ite_true] at hx
          refine ⟨⟨hxN, by rw [hxt]; omega⟩, fun h => ?_⟩
          rw [h, hixe] at hx; omega
        · simp only [c', hxt, ite_false] at hx
          refine ⟨⟨hxN, hx⟩, fun h => hxt (h ▸ hthe)⟩
      · rintro ⟨⟨hxN, hx⟩, hne⟩
        refine ⟨hxN, ?_⟩
        by_cases hxt : X.th x = t
        · simp only [c', hxt, ite_true]
          rw [hxt] at hx
          have : X.ix x ≠ c t - 1 := fun h => hne (by
            rw [← hX.id_th x hxN, hxt, h])
          omega
        · simp only [c', hxt, ite_false]; exact hx
    have hc' : Closed X c' := by
      refine ⟨fun u => ?_, fun u hu => ?_, fun x x' hs hx => ?_⟩
      · show (if u = t then c t - 1 else c u) ≤ X.len u
        by_cases hu : u = t
        · subst hu; simp only [ite_true]; have := hc.le u; omega
        · simp only [hu, ite_false]; exact hc.le u
      · show (if u = t then c t - 1 else c u) = 0
        by_cases h : u = t
        · subst h; omega
        · simp only [h, ite_false]; exact hc.out u hu
      · obtain ⟨hx1, _⟩ := (inCut' x).mp hx
        refine (inCut' x').mpr ⟨hc.down x x' hs hx1, fun h => ?_⟩
        subst h
        exact noAfter x hx1 (Relation.TransGen.single hs)
    have hlt : csize X c' < csize X c :=
      sum_lt (List.mem_range.mpr htn) (List.nodup_range) (by simp [c']; omega)
        (fun u _ hu => by simp [c', hu])
    -- the threads' part
    have pre_e : Φ.pre X e = hold X Φ c' t := by
      simp only [Flow.pre, hold, c', ite_true, hthe, hixe]
    have post_e : hold X Φ c t = Φ.post e := by
      simp only [hold]; rw [if_neg (by omega)]
    let R1 := big ((List.range X.nt).erase t) (hold X Φ c)
    have th' : big (List.range X.nt) (hold X Φ c') = join (Φ.pre X e) R1 := by
      rw [pre_e, ← big_update _ (hold X Φ c) t _ (List.mem_range.mpr htn) List.nodup_range]
      apply big_congr; intro u _
      by_cases hu : u = t
      · subst hu; simp
      · simp [hold, c', hu]
    have th : big (List.range X.nt) (hold X Φ c) = join (Φ.post e) R1 := by
      rw [← post_e, ← big_update _ (hold X Φ c) t _ (List.mem_range.mpr htn) List.nodup_range]
      apply big_congr; intro u _
      by_cases hu : u = t
      · subst hu; simp
      · simp [hu]
    -- the messages' part
    have wdIn : ∀ w ∈ Φ.wd e, inCut X c (Φ.msrc w) ∧ Φ.msrc w ≠ e := by
      intro w hw
      have h := hΦ.wd_hb e w heN hw
      refine ⟨down_hb X hc h eIn, fun x => ?_⟩
      rw [x] at h; exact hb_irrefl hX _ h
    let B : Nat → R := fun w => if w ∈ Φ.wd e ∨ Φ.msrc w = e then empty else active X Φ c w
    have act' : ∀ w, active X Φ c' w = join (if w ∈ Φ.wd e then Φ.dep w else empty) (B w) := by
      intro w
      by_cases hw : w ∈ Φ.wd e
      · obtain ⟨hwc, hwe⟩ := wdIn w hw
        simp only [hw, ite_true, true_or, B]
        rw [unit]
        simp only [active]
        rw [if_pos]
        refine ⟨(inCut' _).mpr ⟨hwc, hwe⟩, ?_⟩
        rintro ⟨x, hx, hwx⟩
        have := hΦ.wd_once x e w ((inCut' x).mp hx).1.1 heN hwx hw
        exact ((inCut' x).mp hx).2 this
      · by_cases hwe : Φ.msrc w = e
        · simp only [hw, ite_false, hwe, or_true, ite_true, B]
          rw [unit]
          simp only [active]
          rw [if_neg]
          rintro ⟨h, _⟩
          rw [hwe] at h
          exact ((inCut' _).mp h).2 rfl
        · simp only [hw, hwe, ite_false, or_false, B]
          rw [unit_left]
          simp only [active]
          have i1 : inCut X c' (Φ.msrc w) ↔ inCut X c (Φ.msrc w) := by
            rw [inCut']; exact ⟨fun h => h.1, fun h => ⟨h, hwe⟩⟩
          have i2 : (∃ x, inCut X c' x ∧ w ∈ Φ.wd x) ↔ (∃ x, inCut X c x ∧ w ∈ Φ.wd x) := by
            constructor
            · rintro ⟨x, hx, h⟩; exact ⟨x, ((inCut' x).mp hx).1, h⟩
            · rintro ⟨x, hx, h⟩
              refine ⟨x, (inCut' x).mpr ⟨hx, fun hxe => ?_⟩, h⟩
              subst hxe; exact hw h
          simp only [i1, i2]
    have act : ∀ w, active X Φ c w =
        join (if decide (Φ.msrc w = e) = true then Φ.dep w else empty) (B w) := by
      intro w
      by_cases hw : w ∈ Φ.wd e
      · have hwe : Φ.msrc w ≠ e := (wdIn w hw).2
        simp only [hwe, decide_false, Bool.false_eq_true, ite_false, hw, true_or, ite_true, B]
        rw [unit]
        simp only [active]
        rw [if_neg]
        rintro ⟨_, h⟩
        exact h ⟨e, eIn, hw⟩
      · by_cases hwe : Φ.msrc w = e
        · simp only [hwe, decide_true, ite_true, hw, or_true, B]
          rw [unit]
          simp only [active]
          rw [if_pos]
          refine ⟨by rw [hwe]; exact eIn, ?_⟩
          rintro ⟨x, hx, hwx⟩
          have := hΦ.wd_hb x _ hx.1 hwx
          rw [hwe] at this
          exact noAfter x hx this
        · simp only [hwe, decide_false, Bool.false_eq_true, ite_false, hw, or_false, B]
          rw [unit_left]
    have ev' : big (List.range Φ.M) (active X Φ c') =
        join (big (Φ.wd e) Φ.dep) (big (List.range Φ.M) B) := by
      rw [big_congr _ _ _ (fun w _ => act' w), big_join]
      congr 1
      apply big_indicator _ _ _ List.nodup_range (hΦ.wd_nodup e)
      intro w hw
      exact List.mem_range.mpr (hΦ.wd_lt e w heN hw)
    have ev : big (List.range Φ.M) (active X Φ c) = join (Φ.out e) (big (List.range Φ.M) B) := by
      rw [big_congr _ _ _ (fun w _ => act w), big_join, big_filter]
      rfl
    -- the persistent parts: the cut gains e's
    have sentE : ∀ w, sent X Φ c w =
        join (if decide (Φ.msrc w = e) = true then Φ.pers (Φ.dep w) else empty) (sent X Φ c' w) := by
      intro w
      by_cases hwe : Φ.msrc w = e
      · have : ¬ inCut X c' (Φ.msrc w) := fun h => ((inCut' _).mp h).2 hwe
        have hin : inCut X c (Φ.msrc w) := by rw [hwe]; exact eIn
        simp only [sent]; rw [if_pos hin, if_neg this, decide_eq_true hwe, if_pos rfl, unit]
      · simp only [hwe, decide_false, Bool.false_eq_true, ite_false]; rw [unit_left]
        simp only [sent]
        have : inCut X c' (Φ.msrc w) ↔ inCut X c (Φ.msrc w) := by
          rw [inCut']; exact ⟨fun h => h.1, fun h => ⟨h, hwe⟩⟩
        simp only [this]
    have Ssum : big (List.range Φ.M) (sent X Φ c) =
        join (big (Φ.msgs e) (fun w => Φ.pers (Φ.dep w))) (big (List.range Φ.M) (sent X Φ c')) := by
      rw [big_congr _ _ _ (fun w _ => sentE w), big_join, big_filter]
      rfl
    -- copies come from messages already in the smaller cut, so they are absorbed
    have absorb : join (big (Φ.cp e) (fun w => Φ.pers (Φ.dep w))) (big (List.range Φ.M) (sent X Φ c')) =
        big (List.range Φ.M) (sent X Φ c') := by
      have eqc : big (Φ.cp e) (fun w => Φ.pers (Φ.dep w)) = big (Φ.cp e) (sent X Φ c') := by
        apply big_congr; intro w hw
        have hb := hΦ.cp_hb e w heN hw
        have : inCut X c' (Φ.msrc w) := (inCut' _).mpr ⟨down_hb X hc hb eIn, fun h => by
          rw [h] at hb; exact hb_irrefl hX _ hb⟩
        simp [sent, this]
      rw [eqc]
      apply big_absorb _ _ _ List.nodup_range
      · intro w hw
        exact List.mem_range.mpr (hΦ.cp_lt e w heN hw)
      · intro w _
        simp only [sent]; split
        · exact hΦ.pers_idem _
        · exact unit _
    -- a message's persistent part is already in it
    have core : join (big (Φ.msgs e) (fun w => Φ.pers (Φ.dep w))) (Φ.out e) = Φ.out e := by
      unfold Flow.out
      rw [← big_join]
      exact big_congr _ _ _ (fun w _ => hΦ.pers_core _)
    let F := join R1 (big (List.range Φ.M) B)
    let S' := big (List.range Φ.M) (sent X Φ c')
    refine ⟨e, c', join F S', eIn, inCut', hc', hlt, noAfter, ?_, ?_⟩
    · unfold total
      rw [th', ev']
      conv => lhs; rw [← absorb]
      simp only [F, S']; ac_rfl
    · unfold total
      rw [th, ev, Ssum]
      have e1 : join (join (join (Φ.post e) R1) (join (Φ.out e) (big (List.range Φ.M) B)))
          (join (big (Φ.msgs e) (fun w => Φ.pers (Φ.dep w))) S') =
          join (join (Φ.post e) (join (big (Φ.msgs e) (fun w => Φ.pers (Φ.dep w))) (Φ.out e))) (join F S') := by
        simp only [F]; ac_rfl
      rw [e1, core]

/-- Every downward-closed cut whose events all make valid exchanges is
    valid: the Stakes held at its frontier plus the deposits not yet
    withdrawn always combine validly. -/
theorem cut_valid : ∀ n c, csize X c = n → Closed X c →
    (∀ e, inCut X c e → Φ.exchAt X e) → valid (total X Φ c) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn hc hgood
  by_cases hz : n = 0
  · subst hz; rw [total_empty hX hΦ c hc hn]; exact hΦ.init_valid
  · obtain ⟨e, c', G, eIn, inCut', hc', hlt, _, h', h⟩ := cut_step hX hΦ c hc (by omega)
    have IH := ih _ (by omega) c' rfl hc' (fun x hx => hgood x ((inCut' x).mp hx).1)
    rw [h'] at IH
    rw [h]; exact hgood e eIn _ IH

end Cuts

/-! ### No data races -/

theorem prefix_count (L : Nat) (p : Nat → Bool)
    (down : ∀ i j, i < j → j < L → p j = true → p i = true) :
    ∀ j, j < L → (p j = true ↔ j < (List.range L).countP p) := by
  induction L with
  | zero => intro j h; omega
  | succ L ih =>
    have ih' := ih (fun i j hij hj hq => down i j hij (by omega) hq)
    intro j hj
    rw [List.range_succ, List.countP_append]
    by_cases hQ : p L = true
    · have all : ∀ k ∈ List.range L, p k = true := by
        intro k hk
        exact down k L (List.mem_range.mp hk) (by omega) hQ
      rw [List.countP_eq_length.mpr all]
      simp only [List.length_range, List.countP_cons, List.countP_nil, hQ, ite_true]
      constructor
      · intro _; omega
      · intro _
        by_cases e : j = L
        · subst e; exact hQ
        · exact down j L (by omega) (by omega) hQ
    · have hle := @List.countP_le_length _ p (List.range L)
      simp only [List.length_range] at hle
      simp only [List.countP_cons, List.countP_nil, hQ]
      by_cases e : j = L
      · subst e
        constructor
        · intro h; exact absurd h hQ
        · intro h; simp at h; omega
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih' j (by omega)

/-- The cut of everything that happens before `e1` or `e2`; each of
    them sits on its frontier unless it happens before the other. -/
theorem below_cut (X : Exec) (hX : X.ok) (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) :
    ∃ c, Closed X c ∧ (∀ x, x < X.N → (inCut X c x ↔ (x < X.N ∧ (X.hb x e1 ∨ X.hb x e2)))) ∧
      (¬ X.hb e1 e2 → c (X.th e1) = X.ix e1) ∧ (¬ X.hb e2 e1 → c (X.th e2) = X.ix e2) := by
  -- the cut: everything that happens before e1 or e2
  let Q : Nat → Prop := fun x => x < X.N ∧ (X.hb x e1 ∨ X.hb x e2)
  let c : Nat → Nat := fun t =>
    if t < X.nt then (List.range (X.len t)).countP (fun j => decide (Q (X.id t j))) else 0
  have qdown : ∀ t, t < X.nt → ∀ i j, i < j → j < X.len t → Q (X.id t j) → Q (X.id t i) := by
    intro t ht i j hij hj ⟨_, hq⟩
    have s := po_of_lt hX ht hj hij
    refine ⟨s.1, ?_⟩
    rcases hq with h | h
    · exact Or.inl (tg_head s h)
    · exact Or.inr (tg_head s h)
  have pfx : ∀ t, t < X.nt → ∀ j, j < X.len t → (Q (X.id t j) ↔ j < c t) := by
    intro t ht j hj
    simp only [c, ht, ite_true]
    have := prefix_count (X.len t) (fun j => decide (Q (X.id t j)))
      (fun i j hij hj hq => by
        simp only [decide_eq_true_eq] at hq ⊢; exact qdown t ht i j hij hj hq) j hj
    simp only [decide_eq_true_eq] at this
    exact this
  have cutQ : ∀ x, x < X.N → (inCut X c x ↔ Q x) := by
    intro x hx
    have ht := hX.th_lt x hx
    have hi := hX.ix_lt x hx
    have := pfx (X.th x) ht (X.ix x) hi
    rw [hX.id_th x hx] at this
    simp only [inCut, hx, true_and]
    exact this.symm
  have hc : Closed X c := by
    refine ⟨fun t => ?_, fun t ht => ?_, fun x x' hs hx => ?_⟩
    · simp only [c]; split
      · have := @List.countP_le_length _ (fun j => decide (Q (X.id t j))) (List.range (X.len t))
        simpa using this
      · exact Nat.zero_le _
    · simp [c, Nat.not_lt.mpr ht]
    · have hq := (cutQ x hx.1).mp hx
      refine (cutQ x' hs.1).mpr ⟨hs.1, ?_⟩
      rcases hq.2 with h | h
      · exact Or.inl (tg_head hs h)
      · exact Or.inr (tg_head hs h)
  -- e1 and e2 sit exactly on the cut's frontier
  have frontier : ∀ e, e < X.N → (e = e1 ∨ e = e2) → ¬ X.hb e e1 → ¬ X.hb e e2 →
      c (X.th e) = X.ix e := by
    intro e he hor n1 n2
    have ht := hX.th_lt e he
    have hi := hX.ix_lt e he
    have chr : ∀ j, j < X.len (X.th e) → (Q (X.id (X.th e) j) ↔ j < X.ix e) := by
      intro j hj
      constructor
      · rintro ⟨_, hq⟩
        apply Nat.lt_of_not_le
        intro hle
        by_cases eq : j = X.ix e
        · subst eq; rw [hX.id_th e he] at hq
          rcases hq with h | h
          · exact n1 h
          · exact n2 h
        · have s := po_of_lt hX ht hj (show X.ix e < j by omega)
          rw [hX.id_th e he] at s
          rcases hq with h | h
          · exact n1 (tg_head s h)
          · exact n2 (tg_head s h)
      · intro hlt
        have s := po_of_lt hX ht hi hlt
        rw [hX.id_th e he] at s
        refine ⟨s.1, ?_⟩
        rcases hor with h | h
        · subst h; exact Or.inl (Relation.TransGen.single s)
        · subst h; exact Or.inr (Relation.TransGen.single s)
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt; intro hlt
      have := (pfx _ ht (X.ix e) hi).mpr hlt
      rw [hX.id_th e he] at this
      have h2 := (chr _ hi).mp (by rw [hX.id_th e he]; exact this)
      exact Nat.lt_irrefl _ h2
    · apply Nat.le_of_not_lt; intro hlt
      have hcl : c (X.th e) < X.len (X.th e) := by omega
      have := (chr _ hcl).mpr hlt
      exact Nat.lt_irrefl _ ((pfx _ ht _ hcl).mp this)
  exact ⟨c, hc, fun x hx => (cutQ x hx), fun n12 => frontier e1 h1 (Or.inl rfl) (hb_irrefl hX e1) n12,
    fun n21 => frontier e2 h2 (Or.inr rfl) n21 (hb_irrefl hX e2)⟩

/-- Data-race freedom from Stakes, in any execution graph whose
    happens-before is acyclic. Only the events that happen before the
    pair need valid exchanges, and only the pair's own accesses need
    to be permitted: this is what lets a proof by induction along
    happens-before use race freedom for the part already justified. -/
theorem drf_on {R : Type} [Charter R] (X : Exec) (hX : X.ok) (P : Perm R) (Φ : Flow R) (hΦ : Φ.wf X)
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (hgood : ∀ e, e < X.N → (X.hb e e1 ∨ X.hb e e2) → Φ.exchAt X e)
    (a1 a2 : Access) (p1 : P.perm (Φ.pre X e1) a1) (p2 : P.perm (Φ.pre X e2) a2)
    (n12 : ¬ X.hb e1 e2) (n21 : ¬ X.hb e2 e1) : ¬ conflict a1 a2 := by
  obtain ⟨c, hc, cutQ, fr1, fr2⟩ := below_cut X hX e1 e2 h1 h2
  have f1 := fr1 n12
  have f2 := fr2 n21
  have hold1 : hold X Φ c (X.th e1) = Φ.pre X e1 := by simp only [hold, Flow.pre, f1]
  have hold2 : hold X Φ c (X.th e2) = Φ.pre X e2 := by simp only [hold, Flow.pre, f2]
  -- the cut's total contains both threads' holdings, so they are compatible
  have V := cut_valid hX hΦ _ c rfl hc (fun x hx => hgood x hx.1 ((cutQ x hx.1).mp hx).2)
  unfold total at V
  have VT := valid_part _ _ (valid_part _ _ V)
  have m1 : X.th e1 ∈ List.range X.nt := List.mem_range.mpr (hX.th_lt e1 h1)
  have m2 : X.th e2 ∈ (List.range X.nt).erase (X.th e1) :=
    (List.mem_erase_of_ne hth.symm).mpr (List.mem_range.mpr (hX.th_lt e2 h2))
  rw [big_erase _ _ _ m1 List.nodup_range,
      big_erase _ _ _ m2 (List.nodup_range.erase _), hold1, hold2, ← assoc] at VT
  exact P.separate _ _ a1 a2 (valid_part _ _ VT) p1 p2

/-- Data-race freedom from Stakes, in any execution graph whose
    happens-before is acyclic. -/
theorem drf {R : Type} [Charter R] (X : Exec) (hX : X.ok) (P : Perm R) (Φ : Flow R) (hΦ : Φ.ok X P)
    (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (n12 : ¬ X.hb e1 e2) (n21 : ¬ X.hb e2 e1) : ¬ conflict a1 a2 :=
  drf_on X hX P Φ hΦ.towf e1 e2 h1 h2 hth (fun e he _ => hΦ.exch e he) a1 a2
    (hΦ.permits e1 a1 h1 ha1) (hΦ.permits e2 a2 h2 ha2) n12 n21

end Storage.Graph

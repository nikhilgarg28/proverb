/-
Races between threads (`mach.thread`, `mach.race`, `corp.apart`,
`mach.atomic.step`): stakes that fit together leave no two conflicting
accesses unordered, whatever the threads do and whatever orders their atomic
steps have, as long as the stakes move as the rule for atomic steps says.

An execution is a list of nodes, in some order in which nobody reads from a
later node, with *happens before* as C++20 defines it. The nodes of one thread
need not be next to each other. A step of the language is up to three nodes:
one that sets aside what is sent (a release), the step, and one that begins to
use what was taken (an acquire). So a `fence` needs nothing of its own: it is
the first or the last of these, apart from the step.

What a thread holds goes from node to node in *parcels*. What it leaves with a
value is the *deposit* of the write.

The proof looks at two nodes that are not ordered, `e1` before `e2`. It runs
the execution again without `e1` and all that happens after it (`Early`), and
shows that the stakes fit together all the way. At the end both `e1` and `e2`
have not yet used what they hold, so the two fit together and their accesses do
not conflict. The difficulty is a deposit made of what a left-out node sent
(`¬ Clean`). A step that reads it without an acquire is not left out, so what
it takes has to be possible without that deposit (`Flow.free`).
-/
import Proverb.Machine.Charter

namespace Proverb.Machine.Race
open Charter Classical

/-! ### Joins over lists, some members of which change -/

section
variable {R : Type _} [Charter R] {α : Type _}

/-- The join of the members of `l` that satisfy `p`. -/
noncomputable def among (l : List α) (p : α → Prop) (g : α → R) : R :=
  big l (fun a => if p a then g a else empty)

theorem among_congr {l : List α} {p q : α → Prop} {g : α → R} (h : ∀ a ∈ l, p a ↔ q a) :
    among l p g = among l q g :=
  big_congr _ _ _ fun a ha => by simp only [h a ha]

theorem among_none {l : List α} {p : α → Prop} {g : α → R} (h : ∀ a ∈ l, ¬ p a) :
    among l p g = empty := by
  unfold among
  rw [big_congr _ _ (fun _ => empty) fun a ha => by simp only [h a ha, ite_false], big_empty]

/-- Members of two kinds. -/
theorem among_or {l : List α} {p q : α → Prop} {g : α → R} (h : ∀ a ∈ l, p a → ¬ q a) :
    among l (fun a => p a ∨ q a) g = join (among l p g) (among l q g) := by
  unfold among
  rw [← big_join]
  refine big_congr _ _ _ fun a ha => ?_
  by_cases hp : p a
  · simp [hp, h a ha hp, unit]
  · by_cases hq : q a <;> simp [hp, hq, unit_left, unit]

/-- Members of a kind, and the rest. -/
theorem among_split {l : List α} {p : α → Prop} (q : α → Prop) {g : α → R} (h : ∀ a ∈ l, q a → p a) :
    among l p g = join (among l q g) (among l (fun a => p a ∧ ¬ q a) g) := by
  rw [← among_or fun a _ hq h => h.2 hq]
  refine among_congr fun a ha => ⟨fun hp => ?_, fun hp => ?_⟩
  · by_cases hq : q a
    · exact .inl hq
    · exact .inr ⟨hp, hq⟩
  · exact hp.elim (h a ha) (·.1)

theorem among_one [DecidableEq α] {l : List α} (nd : l.Nodup) {a : α} (ha : a ∈ l) (g : α → R) :
    among l (fun b => b = a) g = g a := by
  unfold among
  rw [big_erase l _ a ha nd]
  simp only [ite_true]
  rw [big_congr _ _ (fun _ => empty), big_empty, unit]
  intro b hb
  have : b ≠ a := fun e => List.Nodup.not_mem_erase nd (e ▸ hb)
  simp [this]

/-- One member more. -/
theorem among_add [DecidableEq α] {l : List α} (nd : l.Nodup) {a : α} (ha : a ∈ l) {p p' : α → Prop} {g : α → R}
    (np : ¬ p a) (h : ∀ b ∈ l, p' b ↔ b = a ∨ p b) : among l p' g = join (g a) (among l p g) := by
  rw [among_congr h, among_or (p := (· = a)) (q := p) fun b _ (e : b = a) hp => np (by rw [← e]; exact hp),
    among_one nd ha]

theorem among_val {l : List α} {p : α → Prop} {g g' : α → R} (h : ∀ a ∈ l, p a → g a = g' a) :
    among l p g = among l p g' :=
  big_congr _ _ _ fun a ha => by by_cases hp : p a <;> simp [hp, h a ha]
end

/-! ### Executions -/

/-- The nodes of an execution, in an order in which `hb` only goes forward. -/
structure Exec (A : Type _) where
  N : Nat
  thread : Nat → Nat
  /-- Happens before. -/
  hb : Nat → Nat → Prop
  /-- The accesses of a node. -/
  acc : Nat → A → Prop
  hb_lt : ∀ {a b}, hb a b → a < b
  hb_trans : ∀ {a b c}, hb a b → hb b c → hb a c
  /-- The nodes of one thread happen one after another. -/
  po : ∀ {a b}, a < b → b < N → thread a = thread b → hb a b

/-- Two nodes of different threads with accesses that conflict. -/
def Exec.Conflict {A : Type _} (X : Exec A) (clash : A → A → Prop) (e e' : Nat) : Prop :=
  X.thread e ≠ X.thread e' ∧ ∃ a b, X.acc e a ∧ X.acc e' b ∧ clash a b

/-- What stakes allow, and which may be out together. `ok` is weaker than the
books and stronger than `valid`: some state of the books has them. -/
structure Rights (R : Type _) [Charter R] (A : Type _) where
  ok : R → Prop
  part : ∀ a b, ok (join a b) → ok a
  clash : A → A → Prop
  allows : R → A → Prop
  /-- `corp.apart`. -/
  apart : ∀ x y a b, ok (join x y) → allows x a → allows y b → ¬ clash a b

/-- What may be exchanged for what, whatever else is out. -/
def Rights.Exch {R A : Type _} [Charter R] (P : Rights R A) (a b : R) : Prop :=
  ∀ f, P.ok (join a f) → P.ok (join b f)

/-- How stakes move in an execution. -/
structure Flow (R : Type _) [Charter R] (L : Type _) where
  /-- Parcels: the stakes that go from one node to a later one. -/
  M : Nat
  val : Nat → R
  /-- The node that makes a parcel. None: it is there from the start. -/
  src : Nat → Option Nat
  /-- The node that uses it up. -/
  dst : Nat → Option Nat
  /-- It was set aside by a release, for the step that uses it up to send. -/
  sent : Nat → Prop
  /-- It was taken by a step, and waits for an acquire. -/
  pending : Nat → Prop
  /-- Somebody stores a value that holds it, and somebody else takes the value out. That the one happens before
  the other is not known beforehand: it follows from their accesses. -/
  stored : Nat → Prop
  /-- Nodes that use a place where deposits lie. -/
  step : Nat → Prop
  /-- Such a node with a plain access: only one who may write the place plainly. -/
  plain : Nat → Prop
  place : Nat → L
  /-- The write whose value it sees. -/
  sees : Nat → Option Nat
  /-- It takes the deposit of that write. -/
  takes : Nat → Prop
  /-- It writes, and leaves a deposit. -/
  leaves : Nat → Prop
  /-- The release that covers what a step sends: the step itself, or an earlier fence. -/
  rel : Nat → Nat
  dep : Nat → R
  /-- The part of the deposit that can be copied. -/
  core : Nat → R
  brings : L → R → Prop
  /-- Somebody may write the place with a `store`. -/
  stores : L → Prop

namespace Flow
variable {R A L : Type _} [Charter R] (F : Flow R L)

noncomputable def over (p : Nat → Prop) : R := among (List.range F.M) p F.val

/-- What a node uses up, apart from what it sends. -/
noncomputable def own (e : Nat) : R := F.over fun m => F.dst m = some e ∧ ¬ F.sent m
noncomputable def sends (e : Nat) : R := F.over fun m => F.dst m = some e ∧ F.sent m
/-- What it has afterwards, apart from what waits for an acquire. -/
noncomputable def out (e : Nat) : R := F.over fun m => F.src m = some e ∧ ¬ F.pending m
noncomputable def waits (e : Nat) : R := F.over fun m => F.src m = some e ∧ F.pending m
/-- What allows its accesses: nothing that a fence has set aside before, and nothing that only its accesses bring. -/
def usable (e m : Nat) : Prop := F.dst m = some e ∧ ¬ F.stored m ∧ (F.sent m → F.rel e = e)

/-- The deposit that it sees. -/
def found (e : Nat) : R := match F.sees e with | some w => F.dep w | none => empty

def Sends (e : Nat) : Prop := ∃ m < F.M, F.dst m = some e ∧ F.sent m

/-- `w` is `c`, or got its deposit from that of `c` by steps that read and write in one. -/
inductive Chain (c : Nat) : Nat → Prop
  | refl : Chain c c
  | next {w e} : Chain c w → F.takes e → F.sees e = some w → Chain c e

/-- The same along steps that are not plain: a release sequence. -/
inductive Sequence (c : Nat) : Nat → Prop
  | refl : Sequence c c
  | next {w e} : Sequence c w → F.takes e → ¬ F.plain e → F.sees e = some w → Sequence c e

/-- `q` writes over what `w` left: a step that reads `w` and writes in one, or a plain use of the place later on. -/
def Over (X : Exec A) (q w : Nat) : Prop :=
  F.plain q ∧ X.hb w q ∧ F.place q = F.place w ∨ ¬ F.plain q ∧ F.takes q ∧ F.sees q = some w

/-- What C++20 says of the execution, and that the nodes are as described. -/
structure Fits (X : Exec A) (P : Rights R A) : Prop where
  src_lt : ∀ m s, m < F.M → F.src m = some s → s < X.N
  dst_lt : ∀ m e, m < F.M → F.dst m = some e → e < X.N
  order : ∀ m s e, m < F.M → F.src m = some s → F.dst m = some e → s < e
  moves : ∀ m s e, m < F.M → F.src m = some s → F.dst m = some e → ¬ F.stored m → X.hb s e
  stored_conflict : ∀ m s e, m < F.M → F.src m = some s → F.dst m = some e → F.stored m →
    X.hb s e ∨ X.Conflict P.clash s e
  not_both : ∀ m, F.pending m → ¬ F.sent m
  sent_step : ∀ m e, m < F.M → F.dst m = some e → F.sent m → F.step e ∧ ¬ F.plain e
  sent_rel : ∀ m s e, m < F.M → F.src m = some s → F.dst m = some e → F.sent m →
    s = F.rel e ∨ X.hb s (F.rel e)
  pending_step : ∀ m s, m < F.M → F.src m = some s → F.pending m → F.step s ∧ ¬ F.plain s
  pending_src : ∀ m, m < F.M → F.pending m → ∃ s, F.src m = some s
  pending_moves : ∀ m, m < F.M → F.pending m → ¬ F.stored m
  rel_le : ∀ e, F.rel e = e ∨ X.hb (F.rel e) e
  plain_step : ∀ e, F.plain e → F.step e
  only_step : ∀ e, F.leaves e ∨ F.takes e → F.step e
  sees_lt : ∀ e w, F.sees e = some w → w < e
  sees_at : ∀ e w, F.sees e = some w → F.leaves w ∧ F.step w ∧ F.place w = F.place e
  /-- A release happens before the acquire that begins to use what came along a release sequence from it. -/
  sync : ∀ c w e m a, F.Sequence c w → F.Sends c → F.sees e = some w → m < F.M → F.src m = some e →
    F.pending m → F.dst m = some a → X.hb (F.rel c) a
  /-- No two steps that read and write in one read from one write. -/
  once : ∀ e e' w, F.sees e = some w → F.sees e' = some w → F.takes e → F.takes e' → ¬ F.plain e → ¬ F.plain e' →
    e = e'
  /-- Who knows that a write is written over does not see it. -/
  coherent : ∀ q e w, F.Over X q w → X.hb q e → F.sees e ≠ some w
  /-- A plain access of a place conflicts with every other use of it that is not by the same thread. -/
  plain_conflict : ∀ p e, p < X.N → e < X.N → F.plain p → F.step e → F.place p = F.place e → p < e →
    X.hb p e ∨ X.Conflict P.clash p e
  conflict_plain : ∀ p e, p < X.N → e < X.N → F.plain p → F.step e → F.leaves e → F.place p = F.place e → e < p →
    X.hb e p ∨ X.Conflict P.clash e p

/-- What the proofs of the steps show: each is an exchange that the Corps allow. -/
structure Exchanges (X : Exec A) (P : Rights R A) : Prop where
  start : P.ok (F.over fun m => F.src m = none)
  accesses : ∀ e a, e < X.N → X.acc e a → P.allows (F.over (F.usable e)) a
  /-- What a claim to a step says of the place: it was made, with a plain write, and is not ended. No C++ rule gives
  this. It comes from the Corp, whose books have the place. -/
  base : ∀ e, e < X.N → F.step e → ¬ F.plain e → ∃ b, b < e ∧ F.plain b ∧ F.leaves b ∧ F.place b = F.place e ∧
    ∀ p, p < e → F.plain p → F.place p = F.place e → p ≤ b
  local_ : ∀ e, e < X.N → ¬ F.step e → P.Exch (F.own e) (F.out e)
  brought : ∀ e, e < X.N → F.leaves e → F.brings (F.place e) (F.dep e)
  copy : ∀ e, e < X.N → F.leaves e → join (F.dep e) (F.core e) = F.dep e ∧ join (F.core e) (F.core e) = F.core e
  plain_ : ∀ e, e < X.N → F.plain e → (F.takes e ↔ ∃ w, F.sees e = some w) ∧
    P.Exch (join (F.own e) (F.found e))
      (join (F.out e) (if F.leaves e then F.dep e else empty))
  /-- A `store`: its deposit is made of what is sent alone. -/
  store : ∀ e, e < X.N → F.step e → ¬ F.plain e → F.sees e = none →
    F.leaves e ∧ ¬ F.takes e ∧ F.stores (F.place e) ∧ F.out e = F.own e ∧ F.waits e = empty ∧
    P.Exch (F.sends e) (F.dep e)
  /-- A load: a copy of a part that can be copied. -/
  load : ∀ e w, e < X.N → F.step e → ¬ F.plain e → F.sees e = some w → ¬ F.takes e →
    ¬ F.leaves e ∧ ¬ F.Sends e ∧
    ∃ k, F.out e = join (F.own e) k ∧ join (F.core w) (join k (F.waits e)) = F.core w
  /-- A step that reads and writes in one. -/
  rmw : ∀ e w, e < X.N → F.step e → ¬ F.plain e → F.sees e = some w → F.takes e →
    F.leaves e ∧ ∃ k, F.out e = join (F.own e) k ∧
      P.Exch (join (F.sends e) (F.dep w)) (join (join k (F.waits e)) (F.dep e))

structure Justified (X : Exec A) (P : Rights R A) : Prop extends F.Exchanges X P where
  /-- What a step takes without an acquire: whatever deposit lay there, it could have been taken, and some deposit
  could lie there afterwards. At a place that is also written with a `store`, the same one. -/
  free : ∀ e w, e < X.N → F.step e → ¬ F.plain e → F.sees e = some w → ∀ d f, F.brings (F.place e) d →
    P.ok (join (join (join (F.own e) (F.sends e)) d) f) →
    ∃ d', F.brings (F.place e) d' ∧ (F.stores (F.place e) → d' = d) ∧ P.ok (join (join (F.out e) d') f)

/-- The rule for a step without an acquire, as chapter 134 says it (RFC 0160): whatever deposit lies there, the Corp
allows an exchange that takes the same and leaves a deposit. -/
theorem free_of_exchange {P : Rights R A} {e : Nat}
    (h : ∀ d, F.brings (F.place e) d → P.ok (join (join (F.own e) (F.sends e)) d) →
      ∃ d', F.brings (F.place e) d' ∧ (F.stores (F.place e) → d' = d) ∧
        P.Exch (join (join (F.own e) (F.sends e)) d) (join (F.out e) d')) (d f : R)
    (hd : F.brings (F.place e) d) (ok : P.ok (join (join (join (F.own e) (F.sends e)) d) f)) :
    ∃ d', F.brings (F.place e) d' ∧ (F.stores (F.place e) → d' = d) ∧ P.ok (join (join (F.out e) d') f) :=
  let ⟨d', b, s, x⟩ := h d hd (P.part _ _ ok)
  ⟨d', b, s, x f ok⟩
end Flow

/-! ### The execution without one node and all that happens after it -/

section Run
variable {R A L : Type _} [Charter R] {F : Flow R L} {X : Exec A} {P : Rights R A}
variable (F X) (e1 : Nat)

def Early (e : Nat) : Prop := ¬ (e = e1 ∨ X.hb e1 e)

/-- The step is made in the run: what it sends was set aside early. -/
def Made (e : Nat) : Prop := if F.plain e then Early X e1 e else F.Sends e → Early X e1 (F.rel e)

/-- The deposit of `w` is made only of what was set aside early. -/
inductive Clean : Nat → Prop
  | mk {w} : Made F X e1 w → (∀ u, F.takes w → F.sees w = some u → Clean u) → Clean w

/-- A step whose deposit is not known in the run. -/
def Lost (e : Nat) : Prop := ∃ w, F.sees e = some w ∧ ¬ Clean F X e1 w

def Used (n m : Nat) : Prop := ∃ e, F.dst m = some e ∧ e < n ∧ if F.sent m then Made F X e1 e else Early X e1 e

/-- The parcels that are there before node `n`. -/
def Here (n m : Nat) : Prop :=
  (∀ s, F.src m = some s → s < n ∧ Early X e1 s ∧ (F.pending m → ¬ Lost F X e1 s)) ∧ ¬ Used F X e1 n m

def Taken (n w : Nat) : Prop := ∃ c, c < n ∧ F.takes c ∧ F.sees c = some w ∧ Made F X e1 c
/-- Nobody in the run will take it any more, since the one who does is left out. -/
def Stale (n w : Nat) : Prop := ∃ c, c < n ∧ F.takes c ∧ F.sees c = some w ∧ ¬ Made F X e1 c

def Known (n w : Nat) : Prop := w < n ∧ F.leaves w ∧ Clean F X e1 w
def Lies (n w : Nat) : Prop := Known F X e1 n w ∧ ¬ Taken F X e1 n w

/-- All that is out before node `n`. `now` gives the deposits: a stale one may have been replaced. -/
noncomputable def total (n : Nat) (now : Nat → R) : R :=
  join (F.over (Here F X e1 n))
    (join (among (List.range X.N) (Lies F X e1 n) now) (among (List.range X.N) (Known F X e1 n) F.core))

structure Good (P : Rights R A) (n : Nat) (now : Nat → R) : Prop where
  fits : P.ok (total F X e1 n now)
  same : ∀ w, ¬ Stale F X e1 n w → now w = F.dep w
  brings : ∀ w, Lies F X e1 n w → F.brings (F.place w) (now w)
end Run

section Proof
variable {R A L : Type _} [Charter R] {F : Flow R L} {X : Exec A} {P : Rights R A}

theorem Rights.right (P : Rights R A) {a b : R} (h : P.ok (join a b)) : P.ok b :=
  P.part b a (by rwa [comm])

section
variable {e1 : Nat}

theorem Early.down {a b : Nat} (h : Early X e1 b) (s : X.hb a b) : Early X e1 a := fun c =>
  h (.inr (c.elim (fun e => e ▸ s) fun t => X.hb_trans t s))

theorem before (s : X.hb a e1) : Early X e1 a := fun c =>
  c.elim (fun e => Nat.lt_irrefl _ (e ▸ X.hb_lt s)) fun t => Nat.lt_irrefl _ (Nat.lt_trans (X.hb_lt t) (X.hb_lt s))

theorem Flow.Chain.trans {a b c : Nat} (h : F.Chain a b) (g : F.Chain b c) : F.Chain a c := by
  induction g with
  | refl => exact h
  | next _ t s ih => exact .next ih t s

theorem Flow.Chain.at (fx : F.Fits X P) {c w : Nat} (h : F.Chain c w) (lw : F.leaves w) :
    c ≤ w ∧ F.leaves c ∧ F.step c ∧ F.place c = F.place w := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, lw, fx.only_step _ (.inl lw), rfl⟩
  | next _ _ s ih =>
    obtain ⟨l, _, p⟩ := fx.sees_at _ _ s
    obtain ⟨h1, h2, h3, h4⟩ := ih l
    exact ⟨Nat.le_trans h1 (Nat.le_of_lt (fx.sees_lt _ _ s)), h2, h3, h4.trans p⟩

/-- A deposit is known if all steps that went into it are made. -/
theorem clean_of (fx : F.Fits X P) (w : Nat) (h : ∀ c, F.Chain c w → Made F X e1 c) : Clean F X e1 w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    exact .mk (h w .refl) fun u t s => ih u (fx.sees_lt _ _ s) fun c hc => h c (.next hc t s)

theorem Early.rel (fx : F.Fits X P) {e : Nat} (h : Early X e1 e) : Early X e1 (F.rel e) :=
  (fx.rel_le e).elim (fun r => by rw [r]; exact h) h.down

theorem Early.made (fx : F.Fits X P) {e : Nat} (h : Early X e1 e) : Made F X e1 e := by
  unfold Made; split
  · exact h
  · exact fun _ => h.rel fx

variable {e2 : Nat} (ih : ∀ a b, a < b → b < e2 → X.Conflict P.clash a b → X.hb a b)
include ih

omit ih in
/-- A chain is a release sequence, or goes through a plain access. -/
theorem Flow.Chain.sequence (fx : F.Fits X P) {c w : Nat} (h : F.Chain c w) (lw : F.leaves w) :
    F.Sequence c w ∨ ∃ q, c < q ∧ q ≤ w ∧ F.plain q ∧ F.step q ∧ F.place q = F.place w := by
  induction h with
  | refl => exact .inl .refl
  | @next u e h t s ih =>
    obtain ⟨lu, _, pu⟩ := fx.sees_at _ _ s
    have ue := fx.sees_lt _ _ s
    by_cases pl : F.plain e
    · exact .inr ⟨e, Nat.lt_of_le_of_lt (h.at fx lu).1 ue, Nat.le_refl _, pl, fx.plain_step _ pl, rfl⟩
    · rcases ih lu with q | ⟨q, a, b, c, d, f⟩
      · exact .inl (.next q t pl s)
      · exact .inr ⟨q, a, by omega, c, d, f.trans pu⟩

/-- The same for a plain access after a write of its place. -/
theorem hb_plain (fx : F.Fits X P) (hN : e2 ≤ X.N) {c q : Nat} (lt : q < e2) (pl : F.plain q) (lc : F.leaves c)
    (pc : F.place c = F.place q) (cq : c < q) : X.hb c q :=
  (fx.conflict_plain q c (by omega) (by omega) pl (fx.only_step _ (.inl lc)) lc pc.symm cq).elim id (ih _ _ cq lt)

theorem plain_hb (fx : F.Fits X P) (hN : e2 ≤ X.N) {p e : Nat} (lt : e < e2) (pl : F.plain p) (st : F.step e)
    (pe : F.place p = F.place e) (h : p < e) : X.hb p e :=
  (fx.plain_conflict p e (by omega) (by omega) pl st pe h).elim id (ih _ _ h lt)

/-- Nobody sees a write from before a plain one. -/
theorem plain_sees (fx : F.Fits X P) (hN : e2 ≤ X.N) {p e w : Nat} (lt : e < e2) (pl : F.plain p) (st : F.step e)
    (pe : F.place p = F.place e) (h : p < e) (s : F.sees e = some w) : p ≤ w := by
  refine Nat.le_of_not_lt fun wp => ?_
  obtain ⟨lw, _, pw⟩ := fx.sees_at _ _ s
  have := pw.trans pe.symm
  exact fx.coherent p e w (.inl ⟨pl, hb_plain ih fx hN (by omega) pl lw this wp, this.symm⟩)
    (plain_hb ih fx hN lt pl st pe h) s

/-- One deposit is taken once. -/
theorem taken_once (fx : F.Fits X P) (jx : F.Justified X P) (hN : e2 ≤ X.N) {a b w : Nat} (ab : a < b)
    (lb : b < e2) (sa : F.sees a = some w) (sb : F.sees b = some w) (ta : F.takes a) (tb : F.takes b) : False := by
  have pab : F.place a = F.place b := (fx.sees_at _ _ sa).2.2.symm.trans (fx.sees_at _ _ sb).2.2
  by_cases pa : F.plain a
  · have := plain_sees ih fx hN lb pa (fx.only_step _ (.inr tb)) pab ab sb
    have := fx.sees_lt _ _ sa
    omega
  · by_cases pb : F.plain b
    · have lv := (jx.rmw a w (by omega) (fx.only_step _ (.inr ta)) pa sa ta).1
      exact fx.coherent a b w (.inr ⟨pa, ta, sa⟩) (hb_plain ih fx hN lb pb lv pab ab) sb
    · exact Nat.ne_of_lt ab (fx.once _ _ _ sa sb ta tb pa pb)

/-- What waits for an acquire that is not left out came with a deposit that is known. -/
theorem not_lost (fx : F.Fits X P) (hN : e2 ≤ X.N) {m s a : Nat} (hm : m < F.M) (pm : F.pending m)
    (hs : F.src m = some s) (ha : F.dst m = some a) (le : a ≤ e2) (past : ∀ x, X.hb x a → Early X e1 x) :
    ¬ Lost F X e1 s := by
  rintro ⟨w, hw, nc⟩
  refine nc (clean_of fx w fun c hc => ?_)
  have sa := fx.moves _ _ _ hm hs ha (fx.pending_moves _ hm pm)
  have sl : s < e2 := Nat.lt_of_lt_of_le (X.hb_lt sa) le
  obtain ⟨lw, _, pw⟩ := fx.sees_at _ _ hw
  obtain ⟨cw, _, sc, pc⟩ := hc.at fx lw
  have cs := Nat.lt_of_le_of_lt cw (fx.sees_lt _ _ hw)
  unfold Made; split
  · rename_i pl
    have : X.hb c s := by
      rcases fx.plain_conflict c s (by omega) (by omega) pl (fx.pending_step _ _ hm hs pm).1 (pc.trans pw) cs with h | h
      · exact h
      · exact ih _ _ cs sl h
    exact past _ (X.hb_trans this sa)
  · intro hS
    rcases hc.sequence fx lw with sq | ⟨q, cq, qw, pq, _, pp⟩
    · exact past _ (fx.sync _ _ _ _ _ sq hS hw hm hs pm ha)
    · have ws := fx.sees_lt _ _ hw
      have h1 := hb_plain ih fx hN (by omega) pq (hc.at fx lw).2.1 (pc.trans pp.symm) cq
      have h2 := plain_hb ih fx hN sl pq (fx.pending_step _ _ hm hs pm).1 (pp.trans pw) (by omega)
      exact (past _ (X.hb_trans h1 (X.hb_trans h2 sa))).rel fx

/-- Who writes a place plainly knows the deposit there. -/
theorem plain_clean (fx : F.Fits X P) (hN : e2 ≤ X.N) {p w : Nat} (lt : p < e2) (pl : F.plain p)
    (hp : Early X e1 p) (hw : F.sees p = some w) : Clean F X e1 w := by
  refine clean_of fx w fun c hc => ?_
  obtain ⟨lw, _, pw⟩ := fx.sees_at _ _ hw
  obtain ⟨cw, lc, sc, pc⟩ := hc.at fx lw
  have cp := Nat.lt_of_le_of_lt cw (fx.sees_lt _ _ hw)
  have : X.hb c p := by
    rcases fx.conflict_plain p c (by omega) (by omega) pl sc lc (pc.trans pw).symm cp with h | h
    · exact h
    · exact ih _ _ cp lt h
  exact (hp.down this).made fx

/-- A step that sees a deposit which is not known: there is a known one at the place that nobody else in the run
takes. Where nobody uses `store`, nobody will. -/
theorem known_at (fx : F.Fits X P) (jx : F.Justified X P) (hN : e2 ≤ X.N) {n w : Nat} (lt : n < e2)
    (hn : Early X e1 n) (st : F.step n) (np : ¬ F.plain n) (hw : F.sees n = some w) (nc : ¬ Clean F X e1 w) :
    ∃ u, Lies F X e1 n u ∧ F.place u = F.place n ∧ (¬ F.stores (F.place n) → Stale F X e1 n u) := by
  obtain ⟨b, bn, pb, lb, plb, top⟩ := jx.base n (by omega) st np
  have hb : X.hb b n := by
    rcases fx.plain_conflict b n (by omega) (by omega) pb st plb bn with h | h
    · exact h
    · exact ih _ _ bn lt h
  have eb := hn.down hb
  have cb : Clean F X e1 b := .mk (eb.made fx) fun u _ s => plain_clean ih fx hN (by omega) pb eb s
  -- a write of the place after `b` is a step that reads and writes in one, or a `store`
  have later : ∀ x, x < n → F.leaves x → F.place x = F.place n → b < x → ¬ F.plain x := fun x xn _ px bx pl =>
    absurd (top x xn pl px) (by omega)
  by_cases stp : F.stores (F.place n)
  · have up : ∀ k x, n - x = k → x < n → F.leaves x → F.place x = F.place n → b ≤ x → Clean F X e1 x →
        ∃ u, Lies F X e1 n u ∧ F.place u = F.place n := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro x hk xn lx px bx cx
        by_cases tk : Taken F X e1 n x
        · obtain ⟨c, cn, tc, sc, mc⟩ := tk
          have xc := fx.sees_lt _ _ sc
          have pc : F.place c = F.place n := (fx.sees_at _ _ sc).2.2.symm.trans px
          have ncp : ¬ F.plain c := fun pl => absurd (top c cn pl pc) (by omega)
          have lc := (jx.rmw c x (by omega) (fx.only_step _ (.inr tc)) ncp sc tc).1
          exact ihk (n - c) (by omega) c rfl cn lc pc (by omega)
            (.mk mc fun u _ s => by rw [sc] at s; cases s; exact cx)
        · exact ⟨x, ⟨⟨xn, lx, cx⟩, tk⟩, px⟩
    obtain ⟨u, h1, h2⟩ := up _ b rfl bn lb plb (Nat.le_refl _) cb
    exact ⟨u, h1, h2, fun h => absurd stp h⟩
  · have down : ∀ x, x < n → F.leaves x → F.place x = F.place n → b ≤ x → ¬ Clean F X e1 x →
        ∃ u, Lies F X e1 n u ∧ F.place u = F.place n ∧ Stale F X e1 n u := by
      intro x
      induction x using Nat.strongRecOn with
      | ind x ihx =>
        intro xn lx px bx ncx
        have bx' : b < x := Nat.lt_of_le_of_ne bx fun e => ncx (e ▸ cb)
        have npx := later x xn lx px bx'
        have sx := fx.only_step _ (.inl lx)
        cases hs : F.sees x with
        | none => exact absurd (px ▸ (jx.store x (by omega) sx npx hs).2.2.1) stp
        | some u =>
          have tx : F.takes x := Classical.byContradiction fun nt => (jx.load x u (by omega) sx npx hs nt).1 lx
          obtain ⟨lu, _, pu⟩ := fx.sees_at _ _ hs
          have ux := fx.sees_lt _ _ hs
          have bu := plain_sees ih fx hN (by omega) pb sx (plb.trans px.symm) bx' hs
          by_cases cu : Clean F X e1 u
          · have nm : ¬ Made F X e1 x := fun m => ncx (.mk m fun u' _ s => by rw [hs] at s; cases s; exact cu)
            refine ⟨u, ⟨⟨by omega, lu, cu⟩, ?_⟩, pu.trans px, x, xn, tx, hs, nm⟩
            rintro ⟨c, _, tc, sc, mc⟩
            rcases Nat.lt_trichotomy c x with h | h | h
            · exact taken_once ih fx jx hN h (by omega) sc hs tc tx
            · exact nm (h ▸ mc)
            · exact taken_once ih fx jx hN h (by omega) hs sc tx tc
          · exact ihx u ux (by omega) lu (pu.trans px) bu cu
    obtain ⟨lw, _, pw⟩ := fx.sees_at _ _ hw
    obtain ⟨u, h1, h2, h3⟩ := down w (fx.sees_lt _ _ hw) lw pw
      (plain_sees ih fx hN lt pb st plb bn hw) nc
    exact ⟨u, h1, h2, fun _ => h3⟩

/-! ### One node of the run -/

omit ih in
theorem Rights.re (P : Rights R A) {a b : R} (h : P.ok a) (e : a = b) : P.ok b := e ▸ h

variable (F X) in
def Goes (e1 n m : Nat) : Prop := F.dst m = some n ∧ if F.sent m then Made F X e1 n else Early X e1 n
variable (F X) in
def Comes (e1 n m : Nat) : Prop := F.src m = some n ∧ Early X e1 n ∧ (F.pending m → ¬ Lost F X e1 n)
variable (F X) in
def Stays (e1 n m : Nat) : Prop := Here F X e1 n m ∧ ¬ Goes F X e1 n m

theorem here_goes (fx : F.Fits X P) (hN : e2 ≤ X.N) {n m : Nat} (lt : n < e2) (hm : m < F.M)
    (g : Goes F X e1 n m) : Here F X e1 n m := by
  obtain ⟨hd, g⟩ := g
  refine ⟨fun s hs => ⟨fx.order _ _ _ hm hs hd, ?_, fun pm => ?_⟩, fun ⟨e, he, lt', _⟩ => ?_⟩
  · by_cases st : F.sent m
    · simp only [st, ite_true] at g
      unfold Made at g
      rw [ite_eq_right (fx.sent_step _ _ hm hd st).2] at g
      have := g ⟨m, hm, hd, st⟩
      exact (fx.sent_rel _ _ _ hm hs hd st).elim (fun e => e ▸ this) this.down
    · simp only [st, ite_false] at g
      refine g.down ?_
      by_cases sm : F.stored m
      · exact (fx.stored_conflict _ _ _ hm hs hd sm).elim id (ih _ _ (fx.order _ _ _ hm hs hd) lt)
      · exact fx.moves _ _ _ hm hs hd sm
  · simp only [fx.not_both _ pm, ite_false] at g
    exact not_lost ih fx hN hm pm hs hd (Nat.le_of_lt lt) fun x => g.down
  · rw [hd] at he; cases he; exact Nat.lt_irrefl _ lt'

theorem over_here (fx : F.Fits X P) (hN : e2 ≤ X.N) {n : Nat} (lt : n < e2) :
    F.over (Here F X e1 n) = join (F.over (Goes F X e1 n)) (F.over (Stays F X e1 n)) :=
  among_split _ fun _ hm g => here_goes ih fx hN lt (List.mem_range.mp hm) g

omit ih in
theorem over_next (fx : F.Fits X P) {n : Nat} :
    F.over (Here F X e1 (n + 1)) = join (F.over (Comes F X e1 n)) (F.over (Stays F X e1 n)) := by
  refine Eq.trans (among_congr fun m hm => ?_) (among_or fun m _ c s => Nat.lt_irrefl _ (s.1.1 n c.1).1)
  have hm := List.mem_range.mp hm
  constructor
  · rintro ⟨h, nu⟩
    by_cases hs : F.src m = some n
    · exact .inl ⟨hs, (h n hs).2⟩
    · refine .inr ⟨⟨fun s e => ⟨?_, (h s e).2⟩, fun ⟨e, he, lt, u⟩ => nu ⟨e, he, by omega, u⟩⟩, fun g =>
        nu ⟨n, g.1, by omega, g.2⟩⟩
      have := (h s e).1
      have : s ≠ n := fun c => hs (c ▸ e)
      omega
  · rintro (⟨hs, c⟩ | ⟨⟨h, nu⟩, ng⟩)
    · refine ⟨fun s e => ?_, fun ⟨e, he, lt, _⟩ => ?_⟩
      · rw [hs] at e; cases e; exact ⟨by omega, c⟩
      · have := fx.order _ _ _ hm hs he; omega
    · refine ⟨fun s e => ⟨by have := (h s e).1; omega, (h s e).2⟩, fun ⟨e, he, lt, u⟩ => ?_⟩
      by_cases en : e = n
      · subst en; exact ng ⟨he, u⟩
      · exact nu ⟨e, he, by omega, u⟩

omit ih in
theorem goes_early (fx : F.Fits X P) {n : Nat} (h : Early X e1 n) :
    F.over (Goes F X e1 n) = join (F.own n) (F.sends n) := by
  refine Eq.trans (among_congr fun m _ => ?_) (among_or fun m _ a b => a.2 b.2)
  have := h.made fx
  by_cases st : F.sent m <;> simp [Goes, st, h, this]

omit ih in
theorem goes_made {n : Nat} (h : ¬ Early X e1 n) (md : Made F X e1 n) : F.over (Goes F X e1 n) = F.sends n := by
  refine among_congr fun m _ => ?_
  by_cases st : F.sent m <;> simp [Goes, st, h, md]

omit ih in
theorem goes_not (fx : F.Fits X P) {n : Nat} (h : ¬ Made F X e1 n) : F.over (Goes F X e1 n) = empty := by
  refine among_none fun m _ => ?_
  have : ¬ Early X e1 n := fun c => h (c.made fx)
  by_cases st : F.sent m <;> simp [Goes, st, h, this]

omit ih in
theorem comes_late {n : Nat} (h : ¬ Early X e1 n) : F.over (Comes F X e1 n) = empty :=
  among_none fun _ _ c => h c.2.1

omit ih in
theorem comes_lost {n : Nat} (h : Early X e1 n) (l : Lost F X e1 n) : F.over (Comes F X e1 n) = F.out n :=
  among_congr fun m _ => by simp [Comes, h, l]

omit ih in
theorem comes_known {n : Nat} (h : Early X e1 n) (l : ¬ Lost F X e1 n) :
    F.over (Comes F X e1 n) = join (F.out n) (F.waits n) := by
  refine Eq.trans (among_congr fun m _ => ?_) (among_or fun m _ a b => a.2 b.2)
  by_cases pm : F.pending m <;> simp [Comes, h, l, pm]

omit ih in
theorem known_next {n w : Nat} : Known F X e1 (n + 1) w ↔
    (w = n ∧ F.leaves n ∧ Clean F X e1 n) ∨ Known F X e1 n w := by
  constructor
  · rintro ⟨h, l, c⟩
    by_cases e : w = n
    · subst e; exact .inl ⟨rfl, l, c⟩
    · exact .inr ⟨by omega, l, c⟩
  · rintro (⟨rfl, l, c⟩ | ⟨h, l, c⟩)
    · exact ⟨by omega, l, c⟩
    · exact ⟨by omega, l, c⟩

omit ih in
theorem lies_next (fx : F.Fits X P) {n w : Nat} : Lies F X e1 (n + 1) w ↔
    (w = n ∧ F.leaves n ∧ Clean F X e1 n) ∨
      (Lies F X e1 n w ∧ ¬ (F.takes n ∧ F.sees n = some w ∧ Made F X e1 n)) := by
  constructor
  · rintro ⟨k, nt⟩
    rcases known_next.mp k with h | h
    · exact .inl h
    · exact .inr ⟨⟨h, fun ⟨c, lt, r⟩ => nt ⟨c, by omega, r⟩⟩, fun r => nt ⟨n, by omega, r⟩⟩
  · rintro (⟨rfl, l, c⟩ | ⟨⟨k, nt⟩, nn⟩)
    · refine ⟨known_next.mpr (.inl ⟨rfl, l, c⟩), fun ⟨c, lt, _, s, _⟩ => ?_⟩
      have := fx.sees_lt _ _ s; omega
    · refine ⟨known_next.mpr (.inr k), fun ⟨c, lt, r⟩ => ?_⟩
      by_cases e : c = n
      · subst e; exact nn r
      · exact nt ⟨c, by omega, r⟩

omit ih in
theorem fresh (fx : F.Fits X P) {n : Nat} : ¬ Stale F X e1 n n := fun ⟨_, lt, _, s, _⟩ => by
  have := fx.sees_lt _ _ s; omega

omit ih in
/-- The rest of `Good`, where no deposit is replaced. -/
theorem Good.next (fx : F.Fits X P) (jx : F.Justified X P) {n : Nat} (hn : n < X.N) {now : Nat → R}
    (g : Good F X e1 P n now) (h : P.ok (total F X e1 (n + 1) now)) : Good F X e1 P (n + 1) now where
  fits := h
  same w ns := g.same w fun ⟨c, lt, r⟩ => ns ⟨c, by omega, r⟩
  brings w l := by
    rcases (lies_next fx).mp l with ⟨rfl, lv, _⟩ | ⟨l, _⟩
    · rw [g.same _ (fresh fx)]; exact jx.brought _ hn lv
    · exact g.brings w l

variable (F X) in
noncomputable def deposits (e1 n : Nat) (now : Nat → R) : R := among (List.range X.N) (Lies F X e1 n) now
variable (F X) in
noncomputable def copies (e1 n : Nat) : R := among (List.range X.N) (Known F X e1 n) F.core
variable (F X) in
/-- The deposits without that of `u`. -/
noncomputable def besides (e1 n u : Nat) (now : Nat → R) : R :=
  among (List.range X.N) (fun w => Lies F X e1 n w ∧ w ≠ u) now

omit ih in
theorem deposits_of {n u : Nat} (hu : u < X.N) (l : Lies F X e1 n u) (now : Nat → R) :
    deposits F X e1 n now = join (now u) (besides F X e1 n u now) :=
  among_add List.nodup_range (List.mem_range.mpr hu) (fun h => h.2 rfl) fun w _ => by
    by_cases e : w = u
    · subst e; simp [l]
    · simp [e]

omit ih in
theorem deposits_same (fx : F.Fits X P) {n : Nat} (now : Nat → R) (h1 : ¬ (F.leaves n ∧ Clean F X e1 n))
    (h2 : ∀ w, F.takes n → F.sees n = some w → Made F X e1 n → ¬ Clean F X e1 w) :
    deposits F X e1 (n + 1) now = deposits F X e1 n now :=
  among_congr fun w _ => by
    rw [lies_next fx]
    exact ⟨fun h => h.elim (fun c => absurd c.2 h1) (·.1), fun h => .inr ⟨h, fun ⟨a, b, c⟩ => h2 w a b c h.1.2.2⟩⟩

omit ih in
theorem copies_same {n : Nat} (h1 : ¬ (F.leaves n ∧ Clean F X e1 n)) : copies F X e1 (n + 1) = copies F X e1 n :=
  among_congr fun w _ => by
    rw [known_next]; exact ⟨fun h => h.elim (fun c => absurd c.2 h1) id, .inr⟩

omit ih in
theorem copies_add {n : Nat} (hn : n < X.N) (h1 : F.leaves n) (h2 : Clean F X e1 n) :
    copies F X e1 (n + 1) = join (F.core n) (copies F X e1 n) :=
  among_add List.nodup_range (List.mem_range.mpr hn) (fun h => Nat.lt_irrefl _ h.1) fun w _ => by
    rw [known_next]; simp [h1, h2]

omit ih in
/-- A deposit comes, none goes. -/
theorem deposits_add (fx : F.Fits X P) {n : Nat} (hn : n < X.N) (now : Nat → R) (h1 : F.leaves n)
    (h2 : Clean F X e1 n) (h3 : ¬ F.takes n) :
    deposits F X e1 (n + 1) now = join (now n) (deposits F X e1 n now) :=
  among_add List.nodup_range (List.mem_range.mpr hn) (fun h => Nat.lt_irrefl _ h.1.1) fun w _ => by
    rw [lies_next fx]; simp [h1, h2, h3]

omit ih in
/-- One deposit goes, another comes. -/
theorem deposits_swap (fx : F.Fits X P) {n u : Nat} (hn : n < X.N) (now : Nat → R) (h1 : F.leaves n)
    (h2 : Clean F X e1 n) (h3 : F.takes n) (hu : F.sees n = some u) (md : Made F X e1 n) :
    deposits F X e1 (n + 1) now = join (now n) (besides F X e1 n u now) :=
  among_add List.nodup_range (List.mem_range.mpr hn) (fun h => Nat.lt_irrefl _ h.1.1.1) fun w _ => by
    rw [lies_next fx]
    have : (some u = some w) ↔ ¬ (w ≠ u) := by simp [eq_comm]
    simp [h1, h2, h3, hu, md, this, -ne_eq]

omit ih in
/-- One deposit goes. -/
theorem deposits_drop (fx : F.Fits X P) {n u : Nat} (now : Nat → R) (h1 : ¬ F.leaves n)
    (h3 : F.takes n) (hu : F.sees n = some u) (md : Made F X e1 n) :
    deposits F X e1 (n + 1) now = besides F X e1 n u now :=
  among_congr fun w _ => by
    rw [lies_next fx]
    have : (some u = some w) ↔ ¬ (w ≠ u) := by simp [eq_comm]
    simp [h1, h3, hu, md, this, -ne_eq]

omit ih in
/-- The copies hold any part of the core of a known deposit once more. -/
theorem copies_give {n w : Nat} (hw : w < X.N) (k : Known F X e1 n w) {c : R}
    (h : join (F.core w) c = F.core w) : join (copies F X e1 n) c = copies F X e1 n := by
  have : copies F X e1 n = join (F.core w)
      (among (List.range X.N) (fun u => Known F X e1 n u ∧ u ≠ w) F.core) :=
    among_add List.nodup_range (List.mem_range.mpr hw) (fun h => h.2 rfl) fun u _ => by
      by_cases e : u = w
      · subst e; simp [k]
      · simp [e]
  rw [this]
  generalize among (R := R) (List.range X.N) _ _ = r
  calc join (join (F.core w) r) c = join (join (F.core w) c) r := by ac_rfl
    _ = _ := by rw [h]

omit ih in
theorem total_eq (n : Nat) (now : Nat → R) : total F X e1 n now =
    join (F.over (Here F X e1 n)) (join (deposits F X e1 n now) (copies F X e1 n)) := rfl

/-- The step takes the deposit it sees. -/
theorem lies_seen (fx : F.Fits X P) (jx : F.Justified X P) (hN : e2 ≤ X.N) {n u : Nat} (ln : n < e2) (h3 : F.takes n) (hu : F.sees n = some u) (c : Clean F X e1 u) :
    Lies F X e1 n u ∧ ¬ Stale F X e1 n u := by
  refine ⟨⟨⟨fx.sees_lt _ _ hu, (fx.sees_at _ _ hu).1, c⟩, fun ⟨d, lt, td, sd, _⟩ => ?_⟩, fun ⟨d, lt, td, sd, _⟩ => ?_⟩ <;>
    exact taken_once ih fx jx hN lt ln sd hu td h3

/-- **One node.** The stakes that are out in the run still fit together after it. -/
theorem Good.step (fx : F.Fits X P) (jx : F.Justified X P) (hN : e2 ≤ X.N) {n : Nat} (lt : n < e2)
    {now : Nat → R} (g : Good F X e1 P n now) : ∃ now', Good F X e1 P (n + 1) now' := by
  have hn : n < X.N := by omega
  have h0 := g.fits
  rw [total_eq, over_here ih fx hN lt] at h0
  -- it is enough to show that what is out fits together, where no deposit is replaced
  have stay : P.ok (join (join (F.over (Comes F X e1 n)) (F.over (Stays F X e1 n)))
      (join (deposits F X e1 (n + 1) now) (copies F X e1 (n + 1)))) → ∃ now', Good F X e1 P (n + 1) now' :=
    fun h => ⟨now, g.next fx jx hn (by rw [total_eq, over_next fx]; exact h)⟩
  have now_n : now n = F.dep n := g.same _ (fresh fx)
  generalize hS : F.over (Stays F X e1 n) = S at h0 stay
  -- a node that leaves nothing in the run, and takes no deposit
  have nothing : ¬ Early X e1 n → ¬ (F.leaves n ∧ Clean F X e1 n) →
      (∀ w, F.takes n → F.sees n = some w → Made F X e1 n → ¬ Clean F X e1 w) →
      ∃ now', Good F X e1 P (n + 1) now' := fun ne h1 h2 => stay (by
    rw [comes_late ne, unit_left, deposits_same fx now h1 h2, copies_same h1]
    exact P.right (P.re h0 (assoc _ _ _)))
  by_cases st : F.step n
  case neg =>
    -- no deposits are used
    have nl : ¬ F.leaves n := fun h => st (fx.only_step _ (.inl h))
    have nt : ¬ F.takes n := fun h => st (fx.only_step _ (.inr h))
    by_cases he : Early X e1 n
    · have h1 : F.sends n = empty := among_none fun m hm c => st (fx.sent_step _ _ (List.mem_range.mp hm) c.1 c.2).1
      have h2 : F.waits n = empty := among_none fun m hm c => st (fx.pending_step _ _ (List.mem_range.mp hm) c.1 c.2).1
      have h3 : F.over (Comes F X e1 n) = F.out n := by
        by_cases l : Lost F X e1 n
        · exact comes_lost he l
        · rw [comes_known he l, h2, unit]
      apply stay
      rw [h3, deposits_same fx now (fun c => nl c.1) (fun w c => absurd c nt), copies_same fun c => nl c.1, assoc]
      rw [goes_early fx he, h1, unit, assoc] at h0
      exact jx.local_ n hn st _ h0
    · exact nothing he (fun c => nl c.1) fun w c => absurd c nt
  by_cases pl : F.plain n
  · -- a plain access
    obtain ⟨tk, ex⟩ := jx.plain_ n hn pl
    by_cases he : Early X e1 n
    · have md := he.made (F := F) fx
      have h1 : F.sends n = empty := among_none fun m hm c => (fx.sent_step _ _ (List.mem_range.mp hm) c.1 c.2).2 pl
      have h2 : F.waits n = empty := among_none fun m hm c => (fx.pending_step _ _ (List.mem_range.mp hm) c.1 c.2).2 pl
      have h3 : F.over (Comes F X e1 n) = F.out n := by
        by_cases l : Lost F X e1 n
        · exact comes_lost he l
        · rw [comes_known he l, h2, unit]
      have cs : ∀ w, F.sees n = some w → Clean F X e1 w := fun w => plain_clean ih fx hN lt pl he
      have cn : Clean F X e1 n := .mk md fun u _ => cs u
      apply stay
      rw [goes_early fx he, h1, unit] at h0
      rw [h3]
      -- what the deposits become
      have dep : ∃ D, deposits F X e1 n now = join (F.found n) D ∧
          deposits F X e1 (n + 1) now = join (if F.leaves n then F.dep n else empty) D := by
        cases hs : F.sees n with
        | none =>
          have nt : ¬ F.takes n := fun c => by obtain ⟨w, hw⟩ := tk.mp c; rw [hs] at hw; cases hw
          refine ⟨deposits F X e1 n now, by simp [Flow.found, hs, unit_left], ?_⟩
          by_cases lv : F.leaves n
          · rw [deposits_add fx hn now lv cn nt, now_n, ite_eq_left lv]
          · rw [deposits_same fx now (fun c => lv c.1) (fun w c => absurd c nt), ite_eq_right lv, unit_left]
        | some w =>
          have tn := tk.mpr ⟨w, hs⟩
          obtain ⟨l, ns⟩ := lies_seen ih fx jx hN lt tn hs (cs w hs)
          refine ⟨besides F X e1 n w now, ?_, ?_⟩
          · rw [deposits_of (by have := fx.sees_lt _ _ hs; omega) l, g.same _ ns]
            simp [Flow.found, hs]
          · by_cases lv : F.leaves n
            · rw [deposits_swap fx hn now lv cn tn hs md, now_n, ite_eq_left lv]
            · rw [deposits_drop fx now lv tn hs md, ite_eq_right lv, unit_left]
      obtain ⟨D, d1, d2⟩ := dep
      rw [d1] at h0
      rw [d2]
      have h := ex _ (P.re h0 (show _ = join (join (F.own n) (F.found n))
        (join S (join D (copies F X e1 n))) by ac_rfl))
      by_cases lv : F.leaves n
      · rw [copies_add hn lv cn]
        simp only [ite_eq_left lv] at h ⊢
        have cp := (jx.copy n hn lv).1
        refine P.re h ?_
        calc _ = join (join (F.out n) (join (F.dep n) (F.core n))) (join S (join D (copies F X e1 n))) := by rw [cp]
          _ = _ := by ac_rfl
      · rw [copies_same fun c => lv c.1]
        exact P.re h (by ac_rfl)
    · have nm : ¬ Made F X e1 n := by unfold Made; rw [ite_eq_left pl]; exact he
      exact nothing he (fun c => nm (by cases c.2; assumption)) fun _ _ _ c => absurd c nm
  cases hs : F.sees n with
  | none =>
    -- a `store`
    obtain ⟨lv, nt, _, ho, hw, ex⟩ := jx.store n hn st pl hs
    by_cases md : Made F X e1 n
    · have cn : Clean F X e1 n := .mk md fun _ t => absurd t nt
      have cp := (jx.copy n hn lv).1
      have fin : ∀ E, P.ok (join (join (join E (F.sends n)) S) (join (deposits F X e1 n now) (copies F X e1 n))) →
          P.ok (join (join E S) (join (deposits F X e1 (n + 1) now) (copies F X e1 (n + 1)))) := by
        intro E h
        have := ex _ (P.re h (show _ = join (F.sends n)
          (join (join E S) (join (deposits F X e1 n now) (copies F X e1 n))) by ac_rfl))
        rw [deposits_add fx hn now lv cn nt, copies_add hn lv cn, now_n]
        refine P.re this ?_
        calc _ = join (join (F.dep n) (F.core n)) (join (join E S) (join (deposits F X e1 n now) (copies F X e1 n))) := by rw [cp]
          _ = _ := by ac_rfl
      apply stay
      by_cases he : Early X e1 n
      · have nlost : ¬ Lost F X e1 n := fun ⟨w, h, _⟩ => by rw [hs] at h; cases h
        rw [comes_known he nlost, hw, unit, ho]
        rw [goes_early fx he] at h0
        exact fin _ h0
      · rw [comes_late he]
        rw [goes_made he md] at h0
        exact fin _ (by rw [unit_left]; exact h0)
    · exact nothing (fun c => md (c.made fx)) (fun c => md (by cases c.2; assumption)) fun _ _ _ c => absurd c md
  | some w =>
    have wn := fx.sees_lt _ _ hs
    have ls : ¬ Clean F X e1 w → Lost F X e1 n := fun c => ⟨w, hs, c⟩
    have nls : Clean F X e1 w → ¬ Lost F X e1 n := fun c ⟨u, h, nc⟩ => by rw [hs] at h; cases h; exact nc c
    -- a step that sees a deposit which is not known in the run
    have unknown : Early X e1 n → ¬ Clean F X e1 w → ¬ (F.leaves n ∧ Clean F X e1 n) →
        ∃ now', Good F X e1 P (n + 1) now' := by
      intro he nc h1
      obtain ⟨u, lu, pu, su⟩ := known_at ih fx jx hN lt he st pl hs nc
      have hu : u < X.N := by have := lu.1.1; omega
      rw [goes_early fx he, deposits_of hu lu] at h0
      obtain ⟨d', b', sd, h⟩ := jx.free n w hn st pl hs (now u) _ (pu ▸ g.brings u lu)
        (P.re h0 (show _ = join _ (join S (join (besides F X e1 n u now) (copies F X e1 n))) by ac_rfl))
      have h2 : ∀ v, F.takes n → F.sees n = some v → Made F X e1 n → ¬ Clean F X e1 v := fun v _ h _ => by
        rw [hs] at h; cases h; exact nc
      let now' : Nat → R := fun v => if v = u then d' else now v
      have lu' : Lies F X e1 (n + 1) u := (lies_next fx).mpr (.inr ⟨lu, fun ⟨a, b, c⟩ => h2 u a b c lu.1.2.2⟩)
      refine ⟨now', ?_, fun v ns => ?_, fun v l => ?_⟩
      · rw [total_eq, over_next fx, comes_lost he (ls nc), deposits_same fx now' h1 h2, copies_same h1,
          deposits_of hu lu]
        have e1' : now' u = d' := ite_eq_left rfl
        have e2' : besides F X e1 n u now' = besides F X e1 n u now := among_val fun v _ h => ite_eq_right h.2
        rw [e1', e2', hS]
        exact P.re h (by ac_rfl)
      · have old : ¬ Stale F X e1 n v := fun ⟨c, l, r⟩ => ns ⟨c, by omega, r⟩
        by_cases e : v = u
        · subst e
          by_cases sp : F.stores (F.place n)
          · show (if v = v then d' else now v) = _
            rw [ite_eq_left rfl, sd sp]; exact g.same _ old
          · exact absurd (su sp) old
        · show (if v = u then d' else now v) = _
          rw [ite_eq_right e]; exact g.same _ old
      · show F.brings _ (if v = u then d' else now v)
        by_cases e : v = u
        · subst e; rw [ite_eq_left rfl, pu]; exact b'
        · rw [ite_eq_right e]
          rcases (lies_next fx).mp l with ⟨rfl, c⟩ | ⟨l, _⟩
          · exact absurd c h1
          · exact g.brings v l
    by_cases tn : F.takes n
    · -- it reads and writes in one
      obtain ⟨lv, k, ho, ex⟩ := jx.rmw n w hn st pl hs tn
      by_cases cw : Clean F X e1 w
      · by_cases md : Made F X e1 n
        · have cn : Clean F X e1 n := .mk md fun u _ h => by rw [hs] at h; cases h; exact cw
          have cp := (jx.copy n hn lv).1
          obtain ⟨l, ns⟩ := lies_seen ih fx jx hN lt tn hs cw
          rw [deposits_of (by omega) l, g.same _ ns] at h0
          have fin : ∀ E, P.ok (join (join (join E (F.sends n)) S)
                (join (join (F.dep w) (besides F X e1 n w now)) (copies F X e1 n))) →
              P.ok (join (join (join (join E k) (F.waits n)) S)
                (join (deposits F X e1 (n + 1) now) (copies F X e1 (n + 1)))) := by
            intro E h
            have := ex _ (P.re h (show _ = join (join (F.sends n) (F.dep w))
              (join (join E S) (join (besides F X e1 n w now) (copies F X e1 n))) by ac_rfl))
            rw [deposits_swap fx hn now lv cn tn hs md, copies_add hn lv cn, now_n]
            refine P.re this ?_
            calc _ = join (join (join k (F.waits n)) (join (F.dep n) (F.core n)))
                    (join (join E S) (join (besides F X e1 n w now) (copies F X e1 n))) := by rw [cp]
              _ = _ := by ac_rfl
          apply stay
          by_cases he : Early X e1 n
          · rw [comes_known he (nls cw), ho]
            rw [goes_early fx he] at h0
            exact fin _ h0
          · rw [comes_late he]
            rw [goes_made he md] at h0
            have := fin empty (by rw [unit_left]; exact h0)
            refine P.right (a := join k (F.waits n)) (P.re this ?_)
            rw [unit_left, unit_left]; ac_rfl
        · exact nothing (fun c => md (c.made fx)) (fun c => md (by cases c.2; assumption)) fun _ _ _ c => absurd c md
      · have ncn : ¬ (F.leaves n ∧ Clean F X e1 n) := fun ⟨_, c⟩ => by
          cases c with | mk _ h => exact cw (h w tn hs)
        by_cases he : Early X e1 n
        · exact unknown he cw ncn
        · exact nothing he ncn fun v _ h _ => by rw [hs] at h; cases h; exact cw
    · -- it only loads
      obtain ⟨nl, ns, k, ho, hc⟩ := jx.load n w hn st pl hs tn
      have h1 : ¬ (F.leaves n ∧ Clean F X e1 n) := fun c => nl c.1
      by_cases he : Early X e1 n
      · by_cases cw : Clean F X e1 w
        · have hse : F.sends n = empty := among_none fun m hm c => ns ⟨m, List.mem_range.mp hm, c⟩
          apply stay
          rw [comes_known he (nls cw), ho, deposits_same fx now h1 (fun _ t => absurd t tn), copies_same h1]
          rw [goes_early fx he, hse, unit,
            ← copies_give (by omega) ⟨wn, (fx.sees_at _ _ hs).1, cw⟩ hc] at h0
          exact P.re h0 (by ac_rfl)
        · exact unknown he cw h1
      · exact nothing he h1 fun _ t => absurd t tn
end

/-- The run up to a node, as long as all conflicts before it are ordered. -/
theorem good_upto (fx : F.Fits X P) (jx : F.Justified X P) (e1 : Nat) {e2 : Nat} (hN : e2 ≤ X.N)
    (ih : ∀ a b, a < b → b < e2 → X.Conflict P.clash a b → X.hb a b) (n : Nat) (hn : n ≤ e2) :
    ∃ now, Good F X e1 P n now := by
  induction n with
  | succ n h =>
    obtain ⟨now, g⟩ := h (by omega)
    exact g.step ih fx jx hN (by omega)
  | zero =>
    refine ⟨F.dep, ?_, fun _ _ => rfl, fun w l => absurd l.1.1 (Nat.not_lt_zero _)⟩
    have h1 : F.over (Here F X e1 0) = F.over fun m => F.src m = none := among_congr fun m _ => by
      constructor
      · intro h
        cases hs : F.src m with
        | none => rfl
        | some s => exact absurd (h.1 s hs).1 (Nat.not_lt_zero _)
      · exact fun h => ⟨fun s hs => (by rw [h] at hs; cases hs), fun ⟨_, _, lt, _⟩ => Nat.not_lt_zero _ lt⟩
    rw [total, h1, among_none fun w _ h => Nat.not_lt_zero _ h.1.1, among_none fun w _ h => Nat.not_lt_zero _ h.1,
      unit, unit]
    exact jx.start

/-- **No race.** Two accesses that conflict are ordered by happens-before, in every execution whose steps are
exchanges that the Corps allow. -/
theorem no_race (fx : F.Fits X P) (jx : F.Justified X P) :
    ∀ e2 e1, e1 < e2 → e2 < X.N → X.Conflict P.clash e1 e2 → X.hb e1 e2 := by
  intro e2
  induction e2 using Nat.strongRecOn with
  | ind e2 ihe =>
    intro e1 lt hN cf
    refine Classical.byContradiction fun nh => ?_
    have ih : ∀ a b, a < b → b < e2 → X.Conflict P.clash a b → X.hb a b := fun a b h1 h2 =>
      ihe b h2 a h1 (Nat.lt_trans h2 hN)
    obtain ⟨now, g⟩ := good_upto fx jx e1 (Nat.le_of_lt hN) ih e2 (Nat.le_refl _)
    -- what allows the two accesses is out at once
    have one : ∀ e, (e = e1 ∨ e = e2) → ∀ m ∈ List.range F.M, F.usable e m → Here F X e1 e2 m := by
      intro e he m hm ⟨hd, ns, hr⟩
      have hm := List.mem_range.mp hm
      have le : e ≤ e2 := by omega
      have past : ∀ x, X.hb x e → Early X e1 x := fun x hx => by
        rcases he with rfl | rfl
        · exact before hx
        · exact fun c => nh (c.elim (fun c => c ▸ hx) fun c => X.hb_trans c hx)
      refine ⟨fun s hs => ?_, fun ⟨e', he', lt', u⟩ => ?_⟩
      · have mv := fx.moves _ _ _ hm hs hd ns
        exact ⟨Nat.lt_of_lt_of_le (X.hb_lt mv) le, past _ mv, fun pm =>
          not_lost ih fx (Nat.le_of_lt hN) hm pm hs hd le past⟩
      · rw [hd] at he'; cases he'
        rcases he with rfl | rfl
        · by_cases st : F.sent m
          · simp only [st, ite_true] at u
            unfold Made at u
            rw [ite_eq_right (fx.sent_step _ _ hm hd st).2] at u
            exact u ⟨m, hm, hd, st⟩ (.inl (hr st))
          · simp only [st, ite_false] at u
            exact u (.inl rfl)
        · exact Nat.lt_irrefl _ lt'
    have ok := g.fits
    rw [total_eq, Flow.over, among_split (fun m => F.usable e1 m ∨ F.usable e2 m)
        fun m hm h => h.elim (one e1 (.inl rfl) m hm) (one e2 (.inr rfl) m hm),
      among_or fun m _ a b => by
        have := a.1.symm.trans b.1; cases this; exact Nat.lt_irrefl _ lt, assoc] at ok
    have ok := P.part _ _ ok
    obtain ⟨_, a, b, ha, hb, cl⟩ := cf
    exact P.apart _ _ _ _ ok (jx.accesses e1 a (Nat.lt_trans lt hN) ha) (jx.accesses e2 b hN hb) cl
end Proof
end Proverb.Machine.Race

/-
Several threads on the memory of the machine model (RFC 0134).

The race theorem (`Race.lean`) speaks of stakes only. Here the steps of all
threads act on one memory. Since no two accesses race, the steps can be taken
one after another, in any order that agrees with happens-before, and a plain
read sees what the last write in that order left (`visible_last`). Then every
Corp's books hold after each step, with all that is out: what the threads
have, what lies at atomic places, and what stored values hold. So no step
faults (`threads_safe`).

A block that will be born is in the memory from the start, and its `born`
stake waits for the step that is its birth. Nobody reaches the block before
that (`not_before_birth`).
-/
import Proverb.Machine.Apart

namespace Proverb.Machine
open Charter Race

namespace Race
variable {R A L : Type _} [Charter R] {F : Flow R L} {X : Exec A} {P : Rights R A}

/-- What node `n` uses up and what it leaves instead, deposits included. A load changes nothing that is out: it
gets a copy of what stays there. -/
noncomputable def Flow.before (F : Flow R L) (n : Nat) : R := by
  classical exact
    if ¬ F.step n then F.own n
    else if F.plain n then join (F.own n) (F.found n)
    else if F.sees n = none then join (F.own n) (F.sends n)
    else join (join (F.own n) (F.sends n)) (F.found n)

noncomputable def Flow.after (F : Flow R L) (n : Nat) : R := by
  classical exact
    if ¬ F.step n then F.out n
    else if F.plain n then join (F.out n) (if F.leaves n then F.dep n else empty)
    else join (join (F.out n) (F.waits n)) (F.dep n)

/-- All that is out before node `n`, when no node is left out. -/
noncomputable def Flow.all (F : Flow R L) (X : Exec A) (n : Nat) : R := total F X X.N n F.dep

theorem early_all {n : Nat} (hn : n < X.N) : Early X X.N n := by
  rintro (h | h)
  · omega
  · have := X.hb_lt h; omega

section
open Classical
variable (fx : F.Fits X P) (jx : F.Justified X P)
include fx

theorem clean_all {w : Nat} (hw : w < X.N) : Clean F X X.N w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    exact .mk ((early_all hw).made fx) fun u _ s => ih u (fx.sees_lt _ _ s) (by have := fx.sees_lt _ _ s; omega)

theorem not_lost_all {n : Nat} (hn : n < X.N) : ¬ Lost F X X.N n := fun ⟨w, s, nc⟩ =>
  nc (clean_all fx (by have := fx.sees_lt _ _ s; omega))

include jx
omit fx in
theorem all_start : P.ok (F.all X 0) ∧ F.all X 0 = F.over fun m => F.src m = none := by
  have h1 : F.over (Here F X X.N 0) = F.over fun m => F.src m = none := among_congr fun m _ => by
    constructor
    · intro h
      cases hs : F.src m with
      | none => rfl
      | some s => exact absurd (h.1 s hs).1 (Nat.not_lt_zero _)
    · exact fun h => ⟨fun s hs => (by rw [h] at hs; cases hs), fun ⟨_, _, lt, _⟩ => Nat.not_lt_zero _ lt⟩
  have : F.all X 0 = F.over fun m => F.src m = none := by
    rw [Flow.all, total, h1, among_none fun w _ h => Nat.not_lt_zero _ h.1.1,
      among_none fun w _ h => Nat.not_lt_zero _ h.1, unit, unit]
  exact ⟨this ▸ jx.start, this⟩

/-- One node changes only what it uses. -/
theorem all_step {n : Nat} (hn : n < X.N) :
    (F.step n ∧ ¬ F.plain n ∧ (∃ w, F.sees n = some w) ∧ ¬ F.takes n ∧ F.all X (n + 1) = F.all X n ∧
        ∃ f, F.all X n = join (F.own n) f) ∨
      ¬ (F.step n ∧ ¬ F.plain n ∧ (∃ w, F.sees n = some w) ∧ ¬ F.takes n) ∧
        ∃ f, F.all X n = join (F.before n) f ∧ F.all X (n + 1) = join (F.after n) f := by
  have ih : ∀ a b, a < b → b < X.N → X.Conflict P.clash a b → X.hb a b := fun a b h1 h2 => no_race fx jx b a h1 h2
  have he := early_all (X := X) hn
  have md := he.made (F := F) fx
  have cn := clean_all fx hn
  have cs : ∀ w, F.sees n = some w → Clean F X X.N w := fun w s =>
    clean_all fx (by have := fx.sees_lt _ _ s; omega)
  have hb : F.all X n = join (join (join (F.own n) (F.sends n)) (F.over (Stays F X X.N n)))
      (join (deposits F X X.N n F.dep) (copies F X X.N n)) := by
    rw [Flow.all, total_eq, over_here ih fx (Nat.le_refl _) hn, goes_early fx he]
  have ha : F.all X (n + 1) = join (join (join (F.out n) (F.waits n)) (F.over (Stays F X X.N n)))
      (join (deposits F X X.N (n + 1) F.dep) (copies F X X.N (n + 1))) := by
    rw [Flow.all, total_eq, over_next fx, comes_known he (not_lost_all fx hn)]
  rw [hb, ha]
  generalize F.over (Stays F X X.N n) = S
  have none_sent : ¬ (F.step n ∧ ¬ F.plain n) → F.sends n = empty := fun h =>
    among_none fun m hm c => h (fx.sent_step _ _ (List.mem_range.mp hm) c.1 c.2)
  have none_wait : ¬ (F.step n ∧ ¬ F.plain n) → F.waits n = empty := fun h =>
    among_none fun m hm c => h (fx.pending_step _ _ (List.mem_range.mp hm) c.1 c.2)
  by_cases st : F.step n
  case neg =>
    have nl : ¬ F.leaves n := fun h => st (fx.only_step _ (.inl h))
    have nt : ¬ F.takes n := fun h => st (fx.only_step _ (.inr h))
    refine .inr ⟨fun c => st c.1, join S (join (deposits F X X.N n F.dep) (copies F X X.N n)), ?_, ?_⟩
    · simp only [Flow.before, st, not_false_eq_true, ite_true]
      rw [none_sent fun c => st c.1, unit]; ac_rfl
    · simp only [Flow.after, st, not_false_eq_true, ite_true]
      rw [none_wait fun c => st c.1, unit, deposits_same fx _ (fun c => nl c.1) (fun w c => absurd c nt),
        copies_same fun c => nl c.1]
      ac_rfl
  by_cases pl : F.plain n
  · obtain ⟨tk, _⟩ := jx.plain_ n hn pl
    have dep : ∃ D, deposits F X X.N n F.dep = join (F.found n) D ∧
        deposits F X X.N (n + 1) F.dep = join (if F.leaves n then F.dep n else empty) D := by
      cases hs : F.sees n with
      | none =>
        have nt : ¬ F.takes n := fun c => by obtain ⟨w, hw⟩ := tk.mp c; rw [hs] at hw; cases hw
        refine ⟨deposits F X X.N n F.dep, by simp [Flow.found, hs, unit_left], ?_⟩
        by_cases lv : F.leaves n
        · rw [deposits_add fx hn _ lv cn nt, ite_eq_left lv]
        · rw [deposits_same fx _ (fun c => lv c.1) (fun w c => absurd c nt), ite_eq_right lv, unit_left]
      | some w =>
        have tn := tk.mpr ⟨w, hs⟩
        obtain ⟨l, _⟩ := lies_seen ih fx jx (Nat.le_refl _) hn tn hs (cs w hs)
        refine ⟨besides F X X.N n w F.dep, ?_, ?_⟩
        · rw [deposits_of (by have := fx.sees_lt _ _ hs; omega) l]; simp [Flow.found, hs]
        · by_cases lv : F.leaves n
          · rw [deposits_swap fx hn _ lv cn tn hs md, ite_eq_left lv]
          · rw [deposits_drop fx _ lv tn hs md, ite_eq_right lv, unit_left]
    obtain ⟨D, d1, d2⟩ := dep
    refine .inr ⟨fun c => c.2.1 pl, join S (join D (copies F X X.N n)), ?_, ?_⟩
    · simp only [Flow.before, st, pl, not_true_eq_false, ite_false, ite_true]
      rw [none_sent fun c => c.2 pl, unit, d1]; ac_rfl
    · simp only [Flow.after, st, pl, not_true_eq_false, ite_false, ite_true]
      rw [none_wait fun c => c.2 pl, unit, d2]
      by_cases lv : F.leaves n
      · rw [copies_add hn lv cn]
        simp only [ite_eq_left lv]
        calc _ = join (join (F.out n) (join (F.dep n) (F.core n))) (join S (join D (copies F X X.N n))) := by ac_rfl
          _ = _ := by rw [(jx.copy n hn lv).1]
      · rw [copies_same fun c => lv c.1]; ac_rfl
  cases hs : F.sees n with
  | none =>
    obtain ⟨lv, nt, _, ho, hw, _⟩ := jx.store n hn st pl hs
    refine .inr ⟨fun ⟨_, _, ⟨w, h⟩, _⟩ => by simp_all, join S (join (deposits F X X.N n F.dep) (copies F X X.N n)), ?_, ?_⟩
    · simp only [Flow.before, st, pl, hs, not_true_eq_false, ite_false, ite_true]; ac_rfl
    · simp only [Flow.after, st, pl, not_true_eq_false, ite_false]
      rw [deposits_add fx hn _ lv cn nt, copies_add hn lv cn]
      calc _ = join (join (join (F.out n) (F.waits n)) (join (F.dep n) (F.core n)))
              (join S (join (deposits F X X.N n F.dep) (copies F X X.N n))) := by ac_rfl
        _ = _ := by rw [(jx.copy n hn lv).1]
  | some w =>
    by_cases tn : F.takes n
    · obtain ⟨lv, _⟩ := jx.rmw n w hn st pl hs tn
      obtain ⟨l, _⟩ := lies_seen ih fx jx (Nat.le_refl _) hn tn hs (cs w hs)
      have wn := fx.sees_lt _ _ hs
      refine .inr ⟨fun c => c.2.2.2 tn, join S (join (besides F X X.N n w F.dep) (copies F X X.N n)), ?_, ?_⟩
      · simp only [Flow.before, Flow.found, st, pl, hs, not_true_eq_false, ite_false, reduceCtorEq]
        rw [deposits_of (by omega) l]; ac_rfl
      · simp only [Flow.after, st, pl, not_true_eq_false, ite_false]
        rw [deposits_swap fx hn _ lv cn tn hs md, copies_add hn lv cn]
        calc _ = join (join (join (F.out n) (F.waits n)) (join (F.dep n) (F.core n)))
                (join S (join (besides F X X.N n w F.dep) (copies F X X.N n))) := by ac_rfl
          _ = _ := by rw [(jx.copy n hn lv).1]
    · obtain ⟨nl, ns, k, ho, hc⟩ := jx.load n w hn st pl hs tn
      have h1 : ¬ (F.leaves n ∧ Clean F X X.N n) := fun c => nl c.1
      have hse : F.sends n = empty := among_none fun m hm c => ns ⟨m, List.mem_range.mp hm, c⟩
      refine .inl ⟨st, pl, ⟨w, rfl⟩, tn, ?_, join S (join (deposits F X X.N n F.dep) (copies F X X.N n)), ?_⟩
      · rw [ho, deposits_same fx _ h1 (fun _ t => absurd t tn), copies_same h1, hse, unit]
        have := copies_give (F := F) (by have := fx.sees_lt _ _ hs; omega)
          (show Known F X X.N n w from ⟨fx.sees_lt _ _ hs, (fx.sees_at _ _ hs).1, cs w hs⟩) hc
        calc _ = join (join (F.own n) S) (join (deposits F X X.N n F.dep)
                (join (copies F X X.N n) (join k (F.waits n)))) := by ac_rfl
          _ = _ := by rw [this]
      · rw [hse, unit]; ac_rfl

/-- While a claim waits for a later node, no node makes an access that conflicts with it. -/
theorem waits_apart {e b q : Nat} (he : e < X.N) (eb : e < b) (hq : q < F.M) (sq : F.src q = none)
    (dq : F.dst q = some b) (ok : P.ok (F.all X e)) {a a' : A} (acc : X.acc e a) (al : P.allows (F.val q) a') :
    ¬ P.clash a a' := by
  have ih : ∀ a b, a < b → b < X.N → X.Conflict P.clash a b → X.hb a b := fun a b h1 h2 => no_race fx jx b a h1 h2
  have h := P.part _ _ (P.re ok (total_eq (F := F) (X := X) (e1 := X.N) e F.dep))
  have early := early_all (X := X) he
  have us : ∀ m ∈ List.range F.M, F.usable e m → Here F X X.N e m := fun m hm u =>
    here_goes ih fx (Nat.le_refl _) he (List.mem_range.mp hm) ⟨u.1, by
      by_cases st : F.sent m
      · rw [ite_eq_left st]; exact early.made fx
      · rw [ite_eq_right st]; exact early⟩
  have hereq : Here F X X.N e q ∧ ¬ F.usable e q := by
    refine ⟨⟨fun s h => (by rw [sq] at h; cases h), fun ⟨c, hc, lt, _⟩ => ?_⟩, fun u => ?_⟩
    · rw [dq] at hc; cases hc; omega
    · have := u.1; rw [dq] at this; cases this; omega
  rw [Flow.over, among_split _ us, among_add (p := fun m => (Here F X X.N e m ∧ ¬ F.usable e m) ∧ m ≠ q) (p' := fun m => Here F X X.N e m ∧ ¬ F.usable e m)
    List.nodup_range (List.mem_range.mpr hq) (fun c => c.2 rfl) fun m _ => by
      by_cases c : m = q
      · subst c; simp [hereq]
      · simp [c], ← assoc] at h
  exact P.apart _ _ _ _ (P.part _ _ h) (jx.accesses e a he acc) al
end

/-- Where no accesses race, the write that a plain read sees is the last one before it. C++20 lets it see a write
that happens before it, with no other such write in between. -/
theorem visible_last {clash : A → A → Prop} (nr : ∀ a b, a < b → b < X.N → X.Conflict clash a b → X.hb a b)
    {W : Nat → Prop} {e w : Nat} (he : e < X.N)
    (reads : ∀ q, q < X.N → W q → X.thread q ≠ X.thread e → X.Conflict clash q e)
    (writes : ∀ q q', q < X.N → q' < X.N → W q → W q' → X.thread q ≠ X.thread q' → X.Conflict clash q q')
    (hw : W w) (top : ∀ q, W q → X.hb w q → ¬ X.hb q e) :
    ∀ q, W q → q < e → q ≤ w := by
  intro q hq qe
  refine Nat.le_of_not_lt fun wq => top q hq ?_ ?_
  · by_cases t : X.thread w = X.thread q
    · exact X.po wq (by omega) t
    · exact nr _ _ wq (by omega) (writes _ _ (by omega) (by omega) hw hq t)
  · by_cases t : X.thread q = X.thread e
    · exact X.po qe he t
    · exact nr _ _ qe he (reads _ (by omega) hq t)
end Race

/-! ### Steps on memory -/

variable {S : Setting}

/-- `x` is a claim to a place that atomic steps use as a `t`: the books say nothing of the value there. -/
structure Steps (S : Setting) (c : Nat) (x : S.F.S c) (t : S.Vs.Ty) (l : Loc) : Prop where
  read : Triple S c x (.load t l) fun _ => x
  write : ∀ w, S.Vs.hasTy w t → Triple S c x (.store t l w) fun _ => x

/-- What a node does to the memory, using up `a` and leaving `b`: an operation, or none. -/
inductive Does (S : Setting) (m m' : Mem S.Vs) (a b : Holding S.F) : Option (Op S.Vs) → Prop
  | exchange (same : m' = m) (E : ∀ t v rest, (S.C t).books v (join (a t) rest) → (S.C t).books v (join (b t) rest)) :
      Does S m m' a b none
  /-- A plain access. What the thread has afterwards may depend on what it read, so its claim says what that is, as
  `reads` and `writes` of `corp.trait` ask. -/
  | op (c : Nat) (x : S.F.S c) (op : Op S.Vs) (y : Reply S.Vs → S.F.S c) (o : Holding S.F) (r : Reply S.Vs)
      (T : Triple S c x op y)
      (known : ∀ m rest, m.wf → (S.C c).books (m.view c) (join x rest) → ∀ r' m', Step m op r' m' → r' = r)
      (before : a = join (Holding.single c x) o) (after : b = join (Holding.single c (y r)) o)
      (next : ¬ Faults m op → Step m op r m') : Does S m m' a b (some op)
  /-- An atomic write of `w`, and the exchange of its proof. -/
  | atomic (c : Nat) (x : S.F.S c) (t : S.Vs.Ty) (l : Loc) (w : S.Vs.V) (o : Holding S.F)
      (T : Steps S c x t l) (ty : S.Vs.hasTy w t) (before : a = join (Holding.single c x) o)
      (E : ∀ t v rest, (S.C t).books v (join (a t) rest) → (S.C t).books v (join (b t) rest))
      (next : ¬ Faults m (.store t l w) → Step m (.store t l w) .unit m') :
      Does S m m' a b (some (.store t l w))
  | retire (c i n al : Nat) (o : Holding S.F) (clean : CleanOnReturn S c i ((S.C c).born ⟨i, 0⟩ n al))
      (before : a = join (Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) o) (after : b = o)
      (next : ¬ Faults m (.retire c i) → Step m (.retire c i) .unit m') :
      Does S m m' a b (some (.retire c i))

/-- All books hold of the memory, with `x` and nothing else out. -/
def Books (S : Setting) (m : Mem S.Vs) (x : Holding S.F) : Prop :=
  m.wf ∧ ∀ t, (S.C t).books (m.view t) (x t)

theorem Books.part {m : Mem S.Vs} {c : Nat} {x : S.F.S c} {o f : Holding S.F}
    (h : Books S m (join (join (Holding.single c x) o) f)) :
    (S.C c).books (m.view c) (join x (join (o c) (f c))) := by
  have := h.2 c
  rwa [Holding.join_apply, Holding.join_apply, Holding.single_same, assoc] at this

/-- A step of one Corp's claim, seen in all books. -/
theorem Books.of_triple {m m' : Mem S.Vs} {c : Nat} {x : S.F.S c} {op : Op S.Vs} {y : Reply S.Vs → S.F.S c}
    {o f : Holding S.F} (h : Books S m (join (join (Holding.single c x) o) f)) (T : Triple S c x op y) :
    ¬ Faults m op ∧ ∀ r, Step m op r m' → Books S m' (join (join (Holding.single c (y r)) o) f) := by
  obtain ⟨nf, ok⟩ := T m _ h.1 h.part
  refine ⟨nf, fun r s => ⟨s.wf h.1, fun t => ?_⟩⟩
  obtain ⟨tch, h'⟩ := ok r m' s
  by_cases e : c = t
  · subst e
    rw [Holding.join_apply, Holding.join_apply, Holding.single_same, assoc]; exact h'
  · have := h.2 t
    rw [Holding.join_apply, Holding.join_apply, Holding.single_ne _ e] at this ⊢
    rw [tch t (Ne.symm e)]; exact this

theorem Books.exchange {m : Mem S.Vs} {a b f : Holding S.F} (h : Books S m (join a f))
    (E : ∀ t v rest, (S.C t).books v (join (a t) rest) → (S.C t).books v (join (b t) rest)) :
    Books S m (join b f) := ⟨h.1, fun t => E t _ _ (h.2 t)⟩

theorem Books.retire {m : Mem S.Vs} {c i n al : Nat} {o f : Holding S.F}
    (clean : CleanOnReturn S c i ((S.C c).born ⟨i, 0⟩ n al))
    (h : Books S m (join (join (Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) o) f)) :
    ¬ Faults m (.retire c i) ∧ ∀ r m', Step m (.retire c i) r m' → Books S m' (join o f) := by
  have hc : (S.C c).books (m.view c) (join (join (o c) (f c)) ((S.C c).born ⟨i, 0⟩ n al)) := by
    rw [comm]; exact h.part
  refine ⟨?_, fun r m' s => ⟨s.wf h.1, fun t => ?_⟩⟩
  · obtain ⟨b, hv⟩ := (S.C c).born_live _ _ i n al hc
    have none := clean _ _ hc b hv
    unfold Mem.view at hv
    split at hv
    · rename_i b' hl
      split at hv
      · rename_i e; cases hv; exact fun k => k ⟨_, _, Step.retire m c i _ hl e (by simp [none])⟩
      · cases hv
    · cases hv
  · cases s with
    | retire _ _ b hl tag recs =>
      rw [view_retire hl]
      by_cases e : c = t
      · subst e
        rw [ite_eq_left tag]
        exact (S.C c).retire_ok _ _ i n al hc
      · rw [ite_eq_right fun k => e (tag.symm.trans k)]
        have := h.2 t
        rwa [Holding.join_apply, Holding.join_apply, Holding.single_ne _ e, unit_left] at this

theorem Does.keeps {m m' : Mem S.Vs} {a b f : Holding S.F} {op : Option (Op S.Vs)} (d : Does S m m' a b op) (h : Books S m (join a f)) :
    (∀ o, op = some o → ¬ Faults m o) ∧ Books S m' (join b f) := by
  cases d with
  | exchange same E => exact ⟨fun _ e => (by cases e), same ▸ h.exchange E⟩
  | op c x _ y o r T _ before after next =>
    subst before after
    obtain ⟨nf, k⟩ := h.of_triple (m' := m') T
    exact ⟨fun _ e => by cases e; exact nf, k r (next nf)⟩
  | atomic c x t l w o T ty before E next =>
    rw [before] at h
    obtain ⟨nf, k⟩ := h.of_triple (m' := m') (T.write w ty)
    exact ⟨fun _ e => by cases e; exact nf, (before ▸ k _ (next nf) : Books S m' (join a f)).exchange E⟩
  | retire c i n al o clean before after next =>
    subst before after
    obtain ⟨nf, k⟩ := h.retire clean
    exact ⟨fun _ e => by cases e; exact nf, k _ _ (next nf)⟩

theorem Out.iff {x : Holding S.F} : Out S x ↔ ∃ m rest, Books S m (join x rest) :=
  ⟨fun ⟨m, wf, rest, h⟩ => ⟨m, rest, wf, h⟩, fun ⟨m, rest, wf, h⟩ => ⟨m, wf, rest, h⟩⟩

/-- So what a step on memory does is an exchange as the race theorem asks. -/
theorem Does.exch (A : ∀ t, Apart (S.C t)) {m m' : Mem S.Vs} {a b : Holding S.F} {op : Option (Op S.Vs)}
    (d : Does S m m' a b op) :
    (rights S A).Exch a b := by
  intro f h
  obtain ⟨m0, rest, h⟩ := Out.iff.mp h
  rw [assoc] at h
  refine Out.iff.mpr ?_
  suffices ∃ m1, Books S m1 (join b (join f rest)) from let ⟨m1, k⟩ := this; ⟨m1, rest, by rwa [assoc]⟩
  cases d with
  | exchange _ E => exact ⟨m0, h.exchange E⟩
  | op c x _ y o r T known before after _ =>
    subst before after
    obtain ⟨r', m1, s⟩ := Classical.not_not.mp (h.of_triple (m' := m0) T).1
    exact ⟨m1, known _ _ h.1 h.part _ _ s ▸ (h.of_triple T).2 r' s⟩
  | atomic _ _ _ _ _ _ _ _ _ E _ => exact ⟨m0, h.exchange E⟩
  | retire c i n al o clean before after _ =>
    subst before after
    obtain ⟨r', m1, s⟩ := Classical.not_not.mp (h.retire clean).1
    exact ⟨m1, (h.retire clean).2 _ _ s⟩

/-- The memory between the nodes, with a use of it for each node. A load of an atomic place leaves it as it is. -/
structure Memory (S : Setting) {A L : Type _} (F : Flow (Holding S.F) L) (X : Exec A) where
  mem : Nat → Mem S.Vs
  op : Nat → Option (Op S.Vs)
  start : Books S (mem 0) (F.over fun m => F.src m = none)
  does : ∀ n, n < X.N → ¬ (F.step n ∧ ¬ F.plain n ∧ (∃ w, F.sees n = some w) ∧ ¬ F.takes n) →
    Does S (mem n) (mem (n + 1)) (F.before n) (F.after n) (op n)
  load : ∀ n, n < X.N → F.step n → ¬ F.plain n → (∃ w, F.sees n = some w) → ¬ F.takes n →
    mem (n + 1) = mem n ∧ ∃ c x t l o, op n = some (.load t l) ∧ Steps S c x t l ∧ F.own n = join (Holding.single c x) o

/-- **Threads are safe.** All books hold before each node, with all that is out, and no node faults. -/
theorem threads_safe {L : Type _} (A : ∀ t, Apart (S.C t)) {F : Flow (Holding S.F) L} {X : Exec (Addr × Access)}
    (fx : F.Fits X (rights S A)) (jx : F.Justified X (rights S A)) (M : Memory S F X) :
    (∀ n, n ≤ X.N → Books S (M.mem n) (F.all X n)) ∧
    ∀ n o, n < X.N → M.op n = some o → ¬ Faults (M.mem n) o := by
  have books : ∀ n, n ≤ X.N → Books S (M.mem n) (F.all X n) := by
    intro n
    induction n with
    | zero => intro _; rw [(all_start jx).2]; exact M.start
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      by_cases c : F.step n ∧ ¬ F.plain n ∧ (∃ w, F.sees n = some w) ∧ ¬ F.takes n
      · rcases all_step fx jx (n := n) (by omega) with ⟨_, _, _, _, e, _⟩ | ⟨nc, f, e1, e2⟩
        · rw [e, (M.load n (by omega) c.1 c.2.1 c.2.2.1 c.2.2.2).1]; exact h
        · exact absurd c nc
      · rcases all_step fx jx (n := n) (by omega) with ⟨a, b, w, d, _⟩ | ⟨nc, f, e1, e2⟩
        · exact absurd ⟨a, b, w, d⟩ c
        · rw [e2]; rw [e1] at h
          exact ((M.does n (by omega) c).keeps h).2
  refine ⟨books, fun n o hn ho => ?_⟩
  have h := books n (by omega)
  rcases all_step fx jx hn with ⟨a, b, w, d, _, f, e1⟩ | ⟨nc, f, e1, _⟩
  · obtain ⟨_, c, x, t, l, o', e, T, e2⟩ := M.load n hn a b w d
    rw [e1, e2] at h
    cases e.symm.trans ho
    exact (h.of_triple (m' := M.mem n) T.read).1
  · rw [e1] at h
    exact ((M.does n hn nc).keeps h).1 o ho

/-- Nobody reaches a block before its birth: until then its `born` stake waits for that node. -/
theorem not_before_birth {L : Type _} (A : ∀ t, Apart (S.C t)) {F : Flow (Holding S.F) L}
    {X : Exec (Addr × Access)} (fx : F.Fits X (rights S A)) (jx : F.Justified X (rights S A)) (M : Memory S F X)
    {c i n al birth q : Nat} (hq : q < F.M) (src : F.src q = none) (dst : F.dst q = some birth)
    (val : F.val q = Holding.single c ((S.C c).born ⟨i, 0⟩ n al)) {e off : Nat} {a : Access} (he : e < X.N)
    (acc : X.acc e (⟨i, off⟩, a)) (lt : off < n) : birth ≤ e := by
  refine Nat.le_of_not_lt fun h => ?_
  refine waits_apart fx jx he h hq src dst (a' := (⟨i, off⟩, .write)) ?_ acc ⟨c, ?_⟩ ⟨rfl, by cases a <;> trivial⟩
  · obtain ⟨wf, b⟩ := (threads_safe A fx jx M).1 e (Nat.le_of_lt he)
    exact ⟨_, wf, empty, fun t => by rw [Holding.empty_apply, unit]; exact b t⟩
  · rw [val, Holding.single_same]; exact (A c).whole lt

end Proverb.Machine

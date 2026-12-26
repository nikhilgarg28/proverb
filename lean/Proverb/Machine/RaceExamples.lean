import Proverb.Machine.Race

/-! What goes wrong when a rule for atomic steps asks for less. -/

namespace Proverb.Machine.RaceExamples
open Charter Race

/-- Tokens. Six are out at most. -/
instance tokens : Charter Nat where
  join := (· + ·)
  valid n := n ≤ 6
  empty := 0
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  unit := Nat.add_zero
  valid_part a b (h : a + b ≤ 6) := (by omega : a ≤ 6)
  valid_empty := Nat.zero_le _

theorem join_nat (a b : Nat) : join a b = a + b := rfl
theorem empty_nat : (empty : Nat) = 0 := rfl

/-- A byte that two tokens may read and five may write. -/
def P : Rights Nat Bool where
  ok n := n ≤ 6
  part a b h := by simp only [join_nat] at h; omega
  clash a b := a = true ∨ b = true
  allows n w := if w then 5 ≤ n else 2 ≤ n
  apart x y a b h ha hb := by
    simp only [join_nat] at h
    cases a <;> cases b <;> simp_all <;> omega

/-! ### Taking twice without an acquire

At the place `false` a deposit of at least one token lies, and the value there says how many. Thread 2 has 2 tokens and
takes one with `compare_exchange(3, 2)` and one more with `compare_exchange(2, 1)`, both `Relaxed`. The rule once asked only that what is taken is valid
together with all that some deposit there is valid with. One token more says nothing new then, since one always lies
there. But after a second one the thread has two more, and still nobody has told it that they were free. -/
namespace Twice

/-- The pairs that happen one before the other. Node 0 and 1 make the places. Thread 1 has 2 and 3, thread 2 has
4, 5, 7, 8 and 9, thread 3 has 6. Node 7 sees what 6 released, and 8 is the acquire for it. -/
def before : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),
   (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (2,3),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9),(6,8),(6,9)]

def thread : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 6 => 3 | _ => 2

def X : Exec Bool where
  N := 10
  thread := thread
  hb a b := (a, b) ∈ before
  acc e w := (e = 2 ∧ w = false) ∨ (e = 9 ∧ w = true)
  hb_lt h := by
    have : ∀ p ∈ before, p.1 < p.2 := by decide
    exact this _ h
  hb_trans h g := by
    have : ∀ p ∈ before, ∀ q ∈ before, p.2 = q.1 → (p.1, q.2) ∈ before := by decide
    exact this _ h _ g rfl
  po {a b} h l t := by
    have : ∀ b ∈ List.range 10, ∀ a ∈ List.range b, thread a = thread b → (a, b) ∈ before := by decide
    exact this b (List.mem_range.mpr l) a (List.mem_range.mpr h) t

def F : Flow Nat Bool where
  M := 10
  val | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 1 | 7 => 4 | 8 => 1 | 9 => 5 | _ => 0
  src | 2 => some 2 | 4 => some 4 | 5 => some 5 | 7 => some 7 | 8 => some 7 | 9 => some 8 | _ => none
  dst | 0 => some 0 | 1 => some 2 | 2 => some 3 | 3 => some 4 | 4 => some 5 | 5 => some 7 | 6 => some 6
      | 7 => some 8 | 8 => some 8 | 9 => some 9 | _ => none
  sent m := m = 2 ∨ m = 6
  pending m := m = 8
  stored _ := False
  step e := e ∈ [0, 1, 3, 4, 5, 6, 7]
  plain e := e ∈ [0, 1]
  place e := e ∈ [1, 6, 7]
  sees | 3 => some 0 | 4 => some 3 | 5 => some 4 | 6 => some 1 | 7 => some 6 | _ => none
  takes e := e ∈ [3, 4, 5, 6, 7]
  leaves e := e ∈ [0, 1, 3, 4, 5, 6, 7]
  rel e := e
  dep | 0 => 1 | 3 => 3 | 4 => 2 | 5 => 1 | 6 => 1 | _ => 0
  core _ := 0
  brings l d := l = false → 1 ≤ d
  stores _ := False

/-- The nodes one by one. -/
macro "nodes " e:ident : tactic => `(tactic|
  rcases $e:ident with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | $e:ident)

theorem sequence6 {c : Nat} (h : F.Sequence c 6) : c = 6 ∨ c = 1 := by
  cases h with
  | refl => exact .inl rfl
  | next h _ _ s =>
    cases s
    cases h with
    | refl => exact .inr rfl
    | next _ _ _ s => cases s

theorem fits : F.Fits X P := by
  constructor
  case sync =>
    intro c w e m a hc hs he hm hsrc pm hd
    cases (pm : m = 8); cases hsrc; cases hd; cases he
    rcases sequence6 hc with rfl | rfl
    · show (6, 8) ∈ before; decide
    · obtain ⟨m, hm, hd, st⟩ := hs
      rcases (st : m = 2 ∨ m = 6) with rfl | rfl <;> cases hd
  case src_lt | dst_lt | pending_src | pending_moves | not_both =>
    all_goals (intro m; nodes m <;> simp [F, X])
  case order => intro m s e _ h1 h2; nodes m <;> cases h1 <;> cases h2 <;> decide
  case moves =>
    intro m s e _ h1 h2 _; nodes m <;> cases h1 <;> cases h2 <;> (show (_, _) ∈ before; decide)
  case stored_conflict => intro m s e _ _ _ h; cases h
  case sent_step => intro m e _ h1 h2; rcases (h2 : m = 2 ∨ m = 6) with rfl | rfl <;> cases h1 <;> simp [F]
  case sent_rel =>
    intro m s e _ h1 h2 h3; rcases (h3 : m = 2 ∨ m = 6) with rfl | rfl <;> cases h1; cases h2
    exact .inr (by show (_, _) ∈ before; decide)
  case pending_step => intro m s _ h1 h2; cases (h2 : m = 8); cases h1; simp [F]
  case rel_le => exact fun _ => .inl rfl
  case plain_step | only_step => all_goals (intro e; simp [F]; omega)
  case sees_lt => intro e w h; nodes e <;> cases h <;> decide
  case sees_at => intro e w h; nodes e <;> cases h <;> simp [F]
  case once => intro e e' w h1 h2 _ _ _ _; nodes e <;> nodes e' <;> cases h1 <;> cases h2 <;> rfl
  case plain_conflict =>
    intro p e _ _ h1 h2 _ lt
    have : ∀ p ∈ [0, 1], ∀ e ∈ [0, 1, 3, 4, 5, 6, 7], p < e → (p, e) ∈ before := by decide
    exact .inl (this p h1 e h2 lt)
  case conflict_plain =>
    intro p e _ _ h1 h2 _ h3 lt
    have : ∀ p ∈ [0, 1], ∀ e ∈ [0, 1, 3, 4, 5, 6, 7], e < p → decide (p ∈ [1, 6, 7]) ≠ decide (e ∈ [1, 6, 7]) := by
      decide
    exact absurd (by simpa [F] using h3) (this p h1 e h2 lt)
  case coherent =>
    rintro q e w (⟨h1, h2, _⟩ | ⟨h1, _, h2⟩) h3 h4
    · have : ∀ q ∈ [0, 1], ∀ w ∈ [0, 1, 3, 4, 6], (w, q) ∈ before → w = 0 ∧ q = 1 := by decide
      have := this q h1 w (by nodes e <;> cases h4 <;> decide) h2
      obtain ⟨rfl, rfl⟩ := this
      nodes e <;> cases h4
      rename_i h; revert h; exact fun _ => by simp_all [F]
    · have : e = q := by nodes q <;> nodes e <;> cases h2 <;> cases h4 <;> rfl
      exact Nat.lt_irrefl _ (this ▸ X.hb_lt h3)

open Classical in
theorem over_eq (p : Nat → Prop) : F.over p =
    (if p 0 then 1 else 0) + ((if p 1 then 2 else 0) + ((if p 2 then 2 else 0) + ((if p 3 then 2 else 0) +
    ((if p 4 then 3 else 0) + ((if p 5 then 4 else 0) + ((if p 6 then 1 else 0) + ((if p 7 then 4 else 0) +
    ((if p 8 then 1 else 0) + (if p 9 then 5 else 0))))))))) := by
  have : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  simp [Flow.over, among, F, this, big, join_nat, empty_nat]

def own : Nat → Nat | 0 => 1 | 2 => 2 | 4 => 2 | 5 => 3 | 7 => 4 | 8 => 5 | 9 => 5 | _ => 0
def sends : Nat → Nat | 3 => 2 | 6 => 1 | _ => 0
def out : Nat → Nat | 2 => 2 | 4 => 3 | 5 => 4 | 7 => 4 | 8 => 5 | _ => 0
def waits : Nat → Nat | 7 => 1 | _ => 0

theorem own_eq (e : Nat) : F.own e = own e := by
  unfold Flow.own; rw [over_eq]; nodes e <;> simp [F, own]
theorem sends_eq (e : Nat) : F.sends e = sends e := by
  unfold Flow.sends; rw [over_eq]; nodes e <;> simp [F, sends]
theorem out_eq (e : Nat) : F.out e = out e := by
  unfold Flow.out; rw [over_eq]; nodes e <;> simp [F, out]
theorem waits_eq (e : Nat) : F.waits e = waits e := by
  unfold Flow.waits; rw [over_eq]; nodes e <;> simp [F, waits]

/-- What the rule asked before. -/
def TakesNothingNew : Prop := ∀ e w, e < X.N → F.step e → ¬ F.plain e → F.sees e = some w → ∀ f,
  (∃ d, F.brings (F.place e) d ∧ P.ok (join (join (join (F.own e) (F.sends e)) d) f)) → P.ok (join (F.out e) f)

theorem old_rule : TakesNothingNew := by
  rintro e w he h1 h2 h3 f ⟨d, hd, h⟩
  rw [own_eq, sends_eq] at h
  rw [out_eq]
  change own e + sends e + d + f ≤ 6 at h
  show out e + f ≤ 6
  nodes e <;> cases h3 <;> simp [F] at hd <;> simp only [own, sends, out] at * <;> omega

theorem exchanges : F.Exchanges X P := by
  constructor
  case base =>
    intro e _ h1 h2
    by_cases c : e ∈ [6, 7]
    · refine ⟨1, ?_⟩
      have : e = 6 ∨ e = 7 := by simpa using c
      rcases this with rfl | rfl <;> simp [F] <;> omega
    · refine ⟨0, ?_⟩
      have : e = 3 ∨ e = 4 ∨ e = 5 := by simp [F] at h1 h2 c; omega
      rcases this with rfl | rfl | rfl <;> simp [F] <;> omega
  case start => rw [over_eq]; simp [F, P]
  case accesses =>
    intro e a _ h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [over_eq] <;> simp [F, P, Flow.usable]
  case local_ =>
    intro e _ h f
    rw [own_eq, out_eq]
    show own e + f ≤ 6 → out e + f ≤ 6
    nodes e <;> simp [F] at h <;> simp only [own, out] <;> omega
  case brought => intro e _ h l; nodes e <;> simp [F] at h l ⊢
  case copy => exact fun _ _ _ => ⟨rfl, rfl⟩
  case plain_ =>
    intro e _ h
    have h : e = 0 ∨ e = 1 := by simpa [F] using h
    refine ⟨by rcases h with rfl | rfl <;> simp [F], fun f => ?_⟩
    rw [own_eq, out_eq]
    rcases h with rfl | rfl <;> simp [F, P, Flow.found, own, out, join_nat, empty_nat]
  case store => intro e _ h1 h2 h3; nodes e <;> simp [F] at h1 h2 h3
  case load => intro e w _ _ _ h1 h2; nodes e <;> simp [F] at h1 h2
  case rmw =>
    intro e w _ _ _ h1 h2
    rw [out_eq, own_eq, sends_eq, waits_eq]
    refine ⟨by nodes e <;> simp [F] at h2 ⊢, out e - own e, ?_, fun f => ?_⟩
    · show out e = own e + (out e - own e)
      nodes e <;> cases h1 <;> decide
    · show sends e + F.dep w + f ≤ 6 → out e - own e + waits e + F.dep e + f ≤ 6
      nodes e <;> cases h1 <;> simp [F, out, own, sends, waits] <;> omega

/-- Every step does what the rule asked, and thread 1's read races with thread 2's write. -/
theorem race : F.Fits X P ∧ F.Exchanges X P ∧ TakesNothingNew ∧
    X.Conflict P.clash 2 9 ∧ ¬ X.hb 2 9 :=
  ⟨fits, exchanges, old_rule, ⟨by decide, false, true, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inr rfl⟩,
    by show ¬ (2, 9) ∈ before; decide⟩
end Twice
/-! ### Handing something over with too weak an order

Thread 1 uses a value (node 0) and then gives it up with an atomic step (1). Thread 2 sees that step with one of its
own (2) and uses the value (3). -/
namespace Handover

/-- C++20: node 1 happens before node 2 if 1 is a release and 2 an acquire. The rest is each thread's own order. -/
def before (release acquire : Bool) : List (Nat × Nat) :=
  [(0,1),(2,3)] ++ if release && acquire then [(1,2),(0,2),(0,3),(1,3)] else []

def X (release acquire first last : Bool) : Exec Bool where
  N := 4
  thread e := e / 2
  hb a b := (a, b) ∈ before release acquire
  acc e w := (e = 0 ∧ w = first) ∨ (e = 3 ∧ w = last)
  hb_lt h := by
    have : ∀ r a, ∀ p ∈ before r a, p.1 < p.2 := by decide
    exact this _ _ _ h
  hb_trans h g := by
    have : ∀ r a, ∀ p ∈ before r a, ∀ q ∈ before r a, p.2 = q.1 → (p.1, q.2) ∈ before r a := by decide
    exact this _ _ _ h _ g rfl
  po {a b} h l t := by
    have : ∀ r a', ∀ b ∈ List.range 4, ∀ a ∈ List.range b, a / 2 = b / 2 → (a, b) ∈ before r a' := by decide
    exact this _ _ b (List.mem_range.mpr l) a (List.mem_range.mpr h) t

def Race (X : Exec Bool) : Prop := X.Conflict P.clash 0 3 ∧ ¬ X.hb 0 3

/-- A lock: both write what it guards. With an `unlock` that is no release or a `lock` that is no acquire they race. -/
theorem lock (release acquire : Bool) : Race (X release acquire true true) ↔ ¬ (release = true ∧ acquire = true) := by
  have h : (X release acquire true true).Conflict P.clash 0 3 :=
    ⟨(by decide : (0:Nat) / 2 ≠ 3 / 2), true, true, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl rfl⟩
  have : ∀ r a, (0, 3) ∉ before r a ↔ ¬ (r = true ∧ a = true) := by decide
  exact ⟨fun ⟨_, n⟩ => (this _ _).mp n, fun n => ⟨h, (this _ _).mpr n⟩⟩

/-- An `Arc`: thread 1 reads the value and drops its handle. Thread 2 drops the last one and frees the value. If the
first drop is no release, or no acquire comes before the value is freed, they race. -/
theorem arc (release acquire : Bool) : Race (X release acquire false true) ↔ ¬ (release = true ∧ acquire = true) := by
  have h : (X release acquire false true).Conflict P.clash 0 3 :=
    ⟨(by decide : (0:Nat) / 2 ≠ 3 / 2), false, true, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inr rfl⟩
  have : ∀ r a, (0, 3) ∉ before r a ↔ ¬ (r = true ∧ a = true) := by decide
  exact ⟨fun ⟨_, n⟩ => (this _ _).mp n, fun n => ⟨h, (this _ _).mpr n⟩⟩
end Handover

end Proverb.Machine.RaceExamples

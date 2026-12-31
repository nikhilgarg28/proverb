/-!
# The rules for final values (trial 0.3 for RFC 0227, `refs.final.rules`)

A small machine with one step for each rule of the table, and a proof that
*Agree* is right in every state it can reach: `agree`. `read_frozen` and
`contract` are the same for *Freeze* and *Return*. The end of the file has the
programs that go wrong if a condition is left out.

A reference in hand owns the content of the place it leads to. So the machine
takes for granted what the core's holds give today: while a `&mut` exists,
nothing else writes its place. When a rule consumes a reference of the origin `b`,
its content stays in `rest b`, with a hole `loan c` for each part that went out
as a new reference. What the place really holds is that content with every
hole filled by what the part's place holds.

*Shorten* concerns only shared references and makes no final value, so it
has no step.
-/
namespace Proverb.CoreSpec.FinalValues

local notation "Origin" => Nat
local notation "Life" => Nat

/-- What a place holds. `ref c v` is a stored `&mut` of the origin `c` that
leads to `v`. -/
inductive Val where
  | num (n : Nat)
  | pair (a b : Val)
  | variant (tag : Nat) (a : Val)
  | ref (c : Origin) (a : Val)
  | loan (c : Origin)

/-- A snapshot: a value without holes. -/
inductive Snap where
  | num (n : Nat)
  | pair (a b : Snap)
  | variant (tag : Nat) (a : Snap)
  | ref (c : Origin) (a : Snap)

abbrev Rest := Origin → Option Val

/-- The content `t` is settled and is `v`: every hole is a reference that was
consumed, down to the last. -/
inductive Fix (r : Rest) : Val → Snap → Prop where
  | num : Fix r (.num n) (.num n)
  | pair : Fix r a x → Fix r b y → Fix r (.pair a b) (.pair x y)
  | variant : Fix r a x → Fix r (.variant k a) (.variant k x)
  | ref : Fix r a x → Fix r (.ref c a) (.ref c x)
  | loan : r c = some t → Fix r t x → Fix r (.loan c) x

/-- What the place of `t` may hold once the block that holds it has ended. A
reference that was never given up (forgotten, or lost in a collection)
may have left anything, and can't be used any more: `lost`. -/
inductive Holds (r : Rest) (lost : Origin → Prop) : Val → Snap → Prop where
  | num : Holds r lost (.num n) (.num n)
  | pair : Holds r lost a x → Holds r lost b y → Holds r lost (.pair a b) (.pair x y)
  | variant : Holds r lost a x → Holds r lost (.variant k a) (.variant k x)
  | ref : Holds r lost a x → Holds r lost (.ref c a) (.ref c x)
  | loan : r c = some t → Holds r lost t x → Holds r lost (.loan c) x
  | lost : r c = none → lost c → Holds r lost (.loan c) x

/-- The final values of the parts `cs`. -/
inductive All (P : Origin → Snap → Prop) : List Origin → List Snap → Prop where
  | nil : All P [] []
  | cons : P c u → All P cs us → All P (c :: cs) (u :: us)

/-- A permission that turns the `Last` of the parts `cs` into the `Last<b, v>` of the
whole, for a `v` of which `says` holds. -/
structure Perm where
  parts : List Origin
  whole : Origin
  says : List Snap → Snap → Prop

structure State where
  next : Origin := 0
  life : Origin → Life := fun _ => 0
  /-- The lifetimes that have ended. -/
  ended : Life → Prop := fun _ => False
  hands : Origin → Option Val := fun _ => none
  rest : Rest := fun _ => none
  last : List (Origin × Snap) := []
  left : List (Origin × Snap) := []
  /-- The shared references that *Freeze* made, with what they lead to. -/
  frozen : List (Origin × Snap) := []
  perms : List Perm := []

def set (m : Origin → Option Val) (b : Origin) (t : Option Val) : Origin → Option Val :=
  fun c => if c = b then t else m c

def setLife (m : Origin → Life) (b : Origin) (a : Life) : Origin → Life :=
  fun c => if c = b then a else m c

/-- No holes: the content of a reference that can be used is whole. -/
def Whole : Val → Prop
  | .num _ => True
  | .pair a b => Whole a ∧ Whole b
  | .variant _ a => Whole a
  | .ref _ a => Whole a
  | .loan _ => False

def Lost (σ : State) (c : Origin) : Prop := c < σ.next ∧ σ.ended (σ.life c)

/-- One step. A step on a reference needs it in hand and its lifetime alive. -/
inductive Step (σ : State) : State → Prop where
  /-- *Borrow*: a new origin, equal to no earlier one. -/
  | borrow : Whole t → ¬ σ.ended a → Step σ { σ with
      next := σ.next + 1, life := setLife σ.life σ.next a, hands := set σ.hands σ.next (some t) }
  /-- Every use of references that these rules don't speak of: writes
  through them, storing them in each other's places and taking them out again,
  and forgetting them. The contents of references in hand
  may become anything, and so may which ones are in hand. Only consumed
  references and those of an ended lifetime can't come back. -/
  | use (hands : Origin → Option Val) :
      (∀ b t, hands b = some t → Whole t ∧ b < σ.next ∧
        (σ.rest b = none ∧ ¬ σ.ended (σ.life b) ∨ σ.hands b = some t)) →
      Step σ { σ with hands }
  /-- *Give up*. -/
  | giveUp : σ.hands b = some t → ¬ σ.ended (σ.life b) → Fix σ.rest t v → Step σ { σ with
      hands := set σ.hands b none, rest := set σ.rest b (some t), last := (b, v) :: σ.last }
  /-- *Freeze*. -/
  | freeze : σ.hands b = some t → ¬ σ.ended (σ.life b) → Fix σ.rest t v → Step σ { σ with
      hands := set σ.hands b none, rest := set σ.rest b (some t), last := (b, v) :: σ.last
      frozen := (b, v) :: σ.frozen }
  /-- *Split* of a struct, here of two fields. -/
  | split : σ.hands b = some (.pair s t) → ¬ σ.ended (σ.life b) → Step σ { σ with
      next := σ.next + 2
      life := setLife (setLife σ.life σ.next (σ.life b)) (σ.next + 1) (σ.life b)
      hands := set (set (set σ.hands b none) σ.next (some s)) (σ.next + 1) (some t)
      rest := set σ.rest b (some (.pair (.loan σ.next) (.loan (σ.next + 1))))
      perms := ⟨[σ.next, σ.next + 1], b, fun us v => ∃ x y, us = [x, y] ∧ v = .pair x y⟩ :: σ.perms }
  /-- *Split* of an enum that is known to be a certain variant. -/
  | splitVariant : σ.hands b = some (.variant k t) → ¬ σ.ended (σ.life b) → Step σ { σ with
      next := σ.next + 1
      life := setLife σ.life σ.next (σ.life b)
      hands := set (set σ.hands b none) σ.next (some t)
      rest := set σ.rest b (some (.variant k (.loan σ.next)))
      perms := ⟨[σ.next], b, fun us v => ∃ x, us = [x] ∧ v = .variant k x⟩ :: σ.perms }
  /-- *Through* a reference of the origin `b` to a place that holds one of the
  origin `c`. -/
  | through : σ.hands b = some (.ref c t) → ¬ σ.ended (σ.life b) → Step σ { σ with
      next := σ.next + 1
      life := setLife σ.life σ.next (σ.life b)
      hands := set (set σ.hands b none) σ.next (some t)
      rest := set σ.rest b (some (.ref c (.loan σ.next)))
      perms := ⟨[σ.next], b, fun us v => ∃ x, us = [x] ∧ v = .ref c x⟩ :: σ.perms }
  /-- *Return*, the callee's side: it returns the reference it was given. -/
  | same : b < σ.next → Step σ { σ with perms := ⟨[b], b, fun us v => us = [v]⟩ :: σ.perms }
  /-- It hands in its own `Last` of a part that isn't in the result. -/
  | handIn : ⟨c :: cs, b, G⟩ ∈ σ.perms → (c, u) ∈ σ.last → Step σ { σ with
      perms := ⟨cs, b, fun us v => G (u :: us) v⟩ :: σ.perms }
  /-- A part went into parts itself. -/
  | nest : ⟨c :: cs, b, G⟩ ∈ σ.perms → ⟨ds, c, H⟩ ∈ σ.perms → Step σ { σ with
      perms := ⟨ds ++ cs, b, fun us v => ∃ xs ys u, us = xs ++ ys ∧ H xs u ∧ G (u :: ys) v⟩ :: σ.perms }
  /-- The order of the parts doesn't matter. -/
  | rotate : ⟨c :: cs, b, G⟩ ∈ σ.perms → Step σ { σ with
      perms := ⟨cs ++ [c], b, fun us v => ∃ xs u, us = xs ++ [u] ∧ G (u :: xs) v⟩ :: σ.perms }
  /-- Its `gives` block says no more than what it proved, for every final value
  of the parts in the result. -/
  | contract : ⟨cs, b, G⟩ ∈ σ.perms → (∀ us v, G us v → G' us v) → Step σ { σ with
      perms := ⟨cs, b, G'⟩ :: σ.perms }
  /-- *Split*, *Through* and *Return*: the `Last` of all parts give that of the
  whole, also after the block that holds the place has ended. -/
  | whole : ⟨cs, b, G⟩ ∈ σ.perms → All (fun c u => (c, u) ∈ σ.last) cs us →
      Fix σ.rest (.loan b) v → Step σ { σ with last := (b, v) :: σ.last }
  /-- A lifetime ends. -/
  | stop : Step σ { σ with ended := fun a' => a' = a ∨ σ.ended a' }
  /-- *Give back*: `w` is what the place holds. -/
  | giveBack : b < σ.next → σ.ended (σ.life b) → Holds σ.rest (Lost σ) (.loan b) w →
      Step σ { σ with left := (b, w) :: σ.left }

inductive Reach : State → Prop where
  | start : Reach {}
  | step : Reach σ → Step σ τ → Reach τ

/-! ## What stays true -/

/-- `τ` comes after `σ`. -/
structure Later (σ τ : State) : Prop where
  next : σ.next ≤ τ.next
  life : ∀ b, b < σ.next → τ.life b = σ.life b
  ended : ∀ a, σ.ended a → τ.ended a
  rest : ∀ b t, σ.rest b = some t → τ.rest b = some t
  lost : ∀ b, σ.rest b = none → Lost σ b → τ.rest b = none

theorem Later.refl (σ : State) : Later σ σ :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ _ h => h, fun _ h _ => h⟩

variable {σ : State}

theorem Later.lostOf {τ : State} (h : Later σ τ) (l : Lost σ b) : Lost τ b :=
  ⟨Nat.lt_of_lt_of_le l.1 h.next, by rw [h.life b l.1]; exact h.ended _ l.2⟩

theorem Later.trans {τ ρ : State} (h : Later σ τ) (g : Later τ ρ) : Later σ ρ where
  next := Nat.le_trans h.next g.next
  life b hb := by rw [g.life b (Nat.lt_of_lt_of_le hb h.next), h.life b hb]
  ended a ha := g.ended a (h.ended a ha)
  rest b t ht := g.rest b t (h.rest b t ht)
  lost b hb l := g.lost b (h.lost b hb l) (h.lostOf l)

theorem Fix.later {r r' : Rest} (h : ∀ b t, r b = some t → r' b = some t) {t v} (f : Fix r t v) :
    Fix r' t v := by
  induction f with
  | num => exact .num
  | pair _ _ a b => exact .pair a b
  | variant _ a => exact .variant a
  | ref _ a => exact .ref a
  | loan e _ a => exact .loan (h _ _ e) a

theorem Holds.later {τ : State} (h : Later σ τ) {t v} (f : Holds σ.rest (Lost σ) t v) :
    Holds τ.rest (Lost τ) t v := by
  induction f with
  | num => exact .num
  | pair _ _ a b => exact .pair a b
  | variant _ a => exact .variant a
  | ref _ a => exact .ref a
  | loan e _ a => exact .loan (h.rest _ _ e) a
  | lost e l => exact .lost (h.lost _ e l) (h.lostOf l)

/-- A settled content has one value, and the place holds it. -/
theorem Fix.holds {r : Rest} {lost} {t v w} (f : Fix r t v) (g : Holds r lost t w) : v = w := by
  induction f generalizing w with
  | num => cases g; rfl
  | pair _ _ a b => cases g with | pair x y => rw [a x, b y]
  | variant _ a => cases g with | variant x => rw [a x]
  | ref _ a => cases g with | ref x => rw [a x]
  | loan e _ a => cases g with
    | loan e' x => rw [e] at e'; cases e'; exact a x
    | lost e' _ => rw [e] at e'; cases e'

theorem Fix.toHolds {r : Rest} {lost} {t v} (f : Fix r t v) : Holds r lost t v := by
  induction f with
  | num => exact .num
  | pair _ _ a b => exact .pair a b
  | variant _ a => exact .variant a
  | ref _ a => exact .ref a
  | loan e _ a => exact .loan e a

theorem Fix.one {r : Rest} {t v w} (f : Fix r t v) (g : Fix r t w) : v = w :=
  f.holds (lost := fun _ => False) g.toHolds

theorem All.mono {P Q : Origin → Snap → Prop} (h : ∀ c u, P c u → Q c u) {cs us} (a : All P cs us) :
    All Q cs us := by
  induction a with
  | nil => exact .nil
  | cons p _ ih => exact .cons (h _ _ p) ih

theorem All.split {P : Origin → Snap → Prop} {cs ds us} (a : All P (cs ++ ds) us) :
    ∃ xs ys, us = xs ++ ys ∧ All P cs xs ∧ All P ds ys := by
  induction cs generalizing us with
  | nil => exact ⟨[], us, rfl, .nil, a⟩
  | cons c cs ih =>
    cases a with
    | cons p a =>
      obtain ⟨xs, ys, rfl, h, g⟩ := ih a
      exact ⟨_ :: xs, ys, rfl, .cons p h, g⟩

/-- A permission is right: whenever its parts are settled, the whole is, with
a value of which the permission's statement holds. -/
def Right (σ : State) (p : Perm) : Prop :=
  ∀ τ, Later σ τ → ∀ us, All (fun c u => Fix τ.rest (.loan c) u) p.parts us →
    ∃ v, Fix τ.rest (.loan p.whole) v ∧ p.says us v

structure Inv (σ : State) : Prop where
  hands : ∀ b t, σ.hands b = some t → b < σ.next ∧ σ.rest b = none
  rest : ∀ b t, σ.rest b = some t → b < σ.next
  last : ∀ b v, (b, v) ∈ σ.last → Fix σ.rest (.loan b) v
  left : ∀ b w, (b, w) ∈ σ.left → Holds σ.rest (Lost σ) (.loan b) w
  frozen : ∀ b v, (b, v) ∈ σ.frozen → Fix σ.rest (.loan b) v
  perms : ∀ p ∈ σ.perms, Right σ p

/-- The tokens of `σ` stay right in a later state. -/
theorem Inv.keep {τ : State} (h : Inv σ) (l : Later σ τ) :
    (∀ b v, (b, v) ∈ σ.last → Fix τ.rest (.loan b) v) ∧
    (∀ b w, (b, w) ∈ σ.left → Holds τ.rest (Lost τ) (.loan b) w) ∧
    (∀ b v, (b, v) ∈ σ.frozen → Fix τ.rest (.loan b) v) ∧ ∀ p ∈ σ.perms, Right τ p :=
  ⟨fun b v m => (h.last b v m).later l.rest, fun b w m => (h.left b w m).later l,
    fun b v m => (h.frozen b v m).later l.rest, fun p m ρ g => h.perms p m ρ (l.trans g)⟩

/-- Consuming a reference that is in hand and alive, with new origins. -/
theorem later_consume {b : Origin} {t : Val} {n : Nat} {life : Origin → Life} {τ : State}
    (fresh : σ.rest b = none) (alive : ¬ σ.ended (σ.life b))
    (hn : τ.next = σ.next + n) (hl : τ.life = life) (hl' : ∀ c, c < σ.next → life c = σ.life c)
    (he : τ.ended = σ.ended) (hr : τ.rest = set σ.rest b (some t)) : Later σ τ where
  next := by omega
  life c hc := by rw [hl, hl' c hc]
  ended a ha := by rw [he]; exact ha
  rest c s hs := by
    rw [hr]; unfold set; split
    · next e => subst e; rw [fresh] at hs; cases hs
    · exact hs
  lost c hc l := by
    rw [hr]; unfold set; split
    · next e => subst e; exact absurd l.2 alive
    · exact hc

theorem setLife_old {m : Origin → Life} {n c : Nat} (h : c < n) : setLife m n a c = m c := by
  unfold setLife; split
  · omega
  · rfl

theorem set_self {m : Origin → Option Val} : set m b t b = t := by simp [set]

/-- The new state's four kinds of tokens, when one step adds to them. -/
theorem Inv.of {τ : State} (h : Inv σ) (l : Later σ τ)
    (hands : ∀ b t, τ.hands b = some t → b < τ.next ∧ τ.rest b = none)
    (rest : ∀ b t, τ.rest b = some t → b < τ.next)
    (last : ∀ b v, (b, v) ∈ τ.last → (b, v) ∈ σ.last ∨ Fix τ.rest (.loan b) v)
    (left : ∀ b w, (b, w) ∈ τ.left → (b, w) ∈ σ.left ∨ Holds τ.rest (Lost τ) (.loan b) w)
    (frozen : ∀ b v, (b, v) ∈ τ.frozen → (b, v) ∈ σ.frozen ∨ Fix τ.rest (.loan b) v)
    (perms : ∀ p ∈ τ.perms, p ∈ σ.perms ∨ Right τ p) : Inv τ :=
  have k := h.keep l
  ⟨hands, rest, fun b v m => (last b v m).elim (k.1 b v) id, fun b v m => (left b v m).elim (k.2.1 b v) id,
    fun b v m => (frozen b v m).elim (k.2.2.1 b v) id, fun p m => (perms p m).elim (k.2.2.2 p) id⟩

theorem mem_cons_or {α : Type} {x y : α} {l : List α} {P : Prop} (h : x ∈ y :: l) (f : x = y → P) :
    x ∈ l ∨ P := (List.mem_cons.1 h).elim (fun e => .inr (f e)) .inl

theorem hands_consume (h : Inv σ) {b c : Origin} {t s : Val}
    (m : set σ.hands b none c = some s) : c < σ.next ∧ set σ.rest b (some t) c = none := by
  unfold set at m ⊢
  split at m
  · cases m
  · next e => simp only [e, ite_false]; exact h.hands c s m

theorem rest_consume (h : Inv σ) {b c : Origin} {t s : Val} (hb : b < σ.next)
    (m : set σ.rest b (some t) c = some s) : c < σ.next := by
  unfold set at m
  split at m
  · next e => exact e ▸ hb
  · exact h.rest c s m

theorem rest_new (h : Inv σ) {b : Origin} {t : Val} {n : Nat} (hb : b < σ.next) (hn : σ.next ≤ n) :
    set σ.rest b (some t) n = none := by
  unfold set; split
  · omega
  · cases e : σ.rest n with
    | none => rfl
    | some s => exact absurd (h.rest n s e) (by omega)

/-- A state that differs only in tokens and hands comes later. -/
theorem later_tokens {τ : State} (hn : τ.next = σ.next) (hl : τ.life = σ.life)
    (he : τ.ended = σ.ended) (hr : τ.rest = σ.rest) : Later σ τ :=
  ⟨by omega, fun _ _ => by rw [hl], fun _ h => by rw [he]; exact h, fun _ _ h => by rw [hr]; exact h,
    fun _ h _ => by rw [hr]; exact h⟩

theorem Inv.step {τ : State} (h : Inv σ) (s : Step σ τ) : Inv τ := by
  cases s with
  | @borrow t a w ha =>
    have l : Later σ { σ with next := σ.next + 1, life := setLife σ.life σ.next a, hands := set σ.hands σ.next (some t) } :=
      ⟨Nat.le_succ _, fun _ hb => setLife_old hb, fun _ h => h, fun _ _ h => h, fun _ h _ => h⟩
    refine h.of l ?_ (fun b t m => Nat.lt_succ_of_lt (h.rest b t m)) (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) (fun _ => .inl)
    intro b s m
    simp only [set] at m
    split at m
    · next e =>
      subst e
      refine ⟨Nat.lt_succ_self _, ?_⟩
      cases e : σ.rest σ.next with
      | none => rfl
      | some s => exact absurd (h.rest _ s e) (Nat.lt_irrefl _)
    · exact ⟨Nat.lt_succ_of_lt (h.hands b s m).1, (h.hands b s m).2⟩
  | use hands ok =>
    refine h.of (later_tokens rfl rfl rfl rfl) ?_ h.rest (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ => .inl)
    intro b t m
    obtain ⟨_, hb, o⟩ := ok b t m
    exact ⟨hb, o.elim (·.1) fun e => (h.hands b t e).2⟩
  | @giveUp b t v hb alive f =>
    have fresh := h.hands b t hb
    have l := later_consume (σ := σ) (t := t) (n := 0) (life := σ.life) (τ := { σ with
      hands := set σ.hands b none, rest := set σ.rest b (some t), last := (b, v) :: σ.last })
      fresh.2 alive rfl rfl (fun _ _ => rfl) rfl rfl
    refine h.of l (fun c s m => hands_consume h m) (fun c s m => rest_consume h fresh.1 m) ?_ (fun _ _ => .inl)
      (fun _ _ => .inl) (fun _ => .inl)
    intro c u m
    exact mem_cons_or m fun e => by cases e; exact .loan set_self (f.later l.rest)
  | @freeze b t v hb alive f =>
    have fresh := h.hands b t hb
    have l := later_consume (σ := σ) (t := t) (n := 0) (life := σ.life) (τ := { σ with
      hands := set σ.hands b none, rest := set σ.rest b (some t), last := (b, v) :: σ.last
      frozen := (b, v) :: σ.frozen }) fresh.2 alive rfl rfl (fun _ _ => rfl) rfl rfl
    refine h.of l (fun c s m => hands_consume h m) (fun c s m => rest_consume h fresh.1 m) ?_ (fun _ _ => .inl)
      ?_ (fun _ => .inl) <;>
    · intro c u m
      exact mem_cons_or m fun e => by cases e; exact .loan set_self (f.later l.rest)
  | @split b s t hb alive =>
    have fresh := h.hands b _ hb
    have l := later_consume (σ := σ) (t := .pair (.loan σ.next) (.loan (σ.next + 1))) (n := 2)
      (life := setLife (setLife σ.life σ.next (σ.life b)) (σ.next + 1) (σ.life b)) (τ := { σ with
        next := σ.next + 2
        life := setLife (setLife σ.life σ.next (σ.life b)) (σ.next + 1) (σ.life b)
        hands := set (set (set σ.hands b none) σ.next (some s)) (σ.next + 1) (some t)
        rest := set σ.rest b (some (.pair (.loan σ.next) (.loan (σ.next + 1))))
        perms := ⟨[σ.next, σ.next + 1], b, fun us v => ∃ x y, us = [x, y] ∧ v = .pair x y⟩ :: σ.perms })
      fresh.2 alive rfl rfl
      (fun c hc => by rw [setLife_old (by omega), setLife_old hc]) rfl rfl
    refine h.of l ?_ (fun c s m => Nat.lt_of_lt_of_le (rest_consume h fresh.1 m) (Nat.le_add_right _ _))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) ?_
    · intro c u m
      simp only at m ⊢
      by_cases e1 : c = σ.next + 1
      · subst e1; exact ⟨by omega, rest_new h fresh.1 (by omega)⟩
      by_cases e2 : c = σ.next
      · subst e2; exact ⟨by omega, rest_new h fresh.1 (by omega)⟩
      have m : set σ.hands b none c = some u := by simpa [set, e1, e2] using m
      have := hands_consume (t := .pair (.loan σ.next) (.loan (σ.next + 1))) h m
      exact ⟨by omega, this.2⟩
    · intro p m
      refine mem_cons_or m fun e => ?_
      subst e
      intro ρ g us a
      cases a with | cons x a => cases a with | cons y a => cases a with | nil =>
        exact ⟨_, .loan (g.rest _ _ set_self) (.pair x y), _, _, rfl, rfl⟩
  | @splitVariant b k t hb alive =>
    have fresh := h.hands b _ hb
    have l := later_consume (σ := σ) (t := .variant k (.loan σ.next)) (n := 1)
      (life := setLife σ.life σ.next (σ.life b)) (τ := { σ with
        next := σ.next + 1
        life := setLife σ.life σ.next (σ.life b)
        hands := set (set σ.hands b none) σ.next (some t)
        rest := set σ.rest b (some (.variant k (.loan σ.next)))
        perms := ⟨[σ.next], b, fun us v => ∃ x, us = [x] ∧ v = .variant k x⟩ :: σ.perms })
      fresh.2 alive rfl rfl (fun c hc => setLife_old hc) rfl rfl
    refine h.of l ?_ (fun c s m => Nat.lt_of_lt_of_le (rest_consume h fresh.1 m) (Nat.le_add_right _ _))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) ?_
    · intro c u m
      simp only at m ⊢
      by_cases e2 : c = σ.next
      · subst e2; exact ⟨by omega, rest_new h fresh.1 (by omega)⟩
      have m : set σ.hands b none c = some u := by simpa [set, e2] using m
      have := hands_consume (t := .variant k (.loan σ.next)) h m
      exact ⟨by omega, this.2⟩
    · intro p m
      refine mem_cons_or m fun e => ?_
      subst e
      intro ρ g us a
      cases a with | cons x a => cases a with | nil =>
        exact ⟨_, .loan (g.rest _ _ set_self) (.variant x), _, rfl, rfl⟩
  | @through b c t hb alive =>
    have fresh := h.hands b _ hb
    have l := later_consume (σ := σ) (t := .ref c (.loan σ.next)) (n := 1)
      (life := setLife σ.life σ.next (σ.life b)) (τ := { σ with
        next := σ.next + 1
        life := setLife σ.life σ.next (σ.life b)
        hands := set (set σ.hands b none) σ.next (some t)
        rest := set σ.rest b (some (.ref c (.loan σ.next)))
        perms := ⟨[σ.next], b, fun us v => ∃ x, us = [x] ∧ v = .ref c x⟩ :: σ.perms })
      fresh.2 alive rfl rfl (fun c hc => setLife_old hc) rfl rfl
    refine h.of l ?_ (fun c s m => Nat.lt_of_lt_of_le (rest_consume h fresh.1 m) (Nat.le_add_right _ _))
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) ?_
    · intro d u m
      simp only at m ⊢
      by_cases e2 : d = σ.next
      · subst e2; exact ⟨by omega, rest_new h fresh.1 (by omega)⟩
      have m : set σ.hands b none d = some u := by simpa [set, e2] using m
      have := hands_consume (t := .ref c (.loan σ.next)) h m
      exact ⟨by omega, this.2⟩
    · intro p m
      refine mem_cons_or m fun e => ?_
      subst e
      intro ρ g us a
      cases a with | cons x a => cases a with | nil =>
        exact ⟨_, .loan (g.rest _ _ set_self) (.ref x), _, rfl, rfl⟩
  | same hb =>
    refine h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) fun p m => mem_cons_or m fun e => ?_
    subst e
    intro ρ _ us a
    cases a with | cons x a => cases a with | nil => exact ⟨_, x, rfl⟩
  | handIn hp hu =>
    refine h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) fun p m => mem_cons_or m fun e => ?_
    subst e
    intro ρ g us a
    have g := (later_tokens (σ := σ) (τ := { σ with perms := _ :: σ.perms }) rfl rfl rfl rfl).trans g
    exact h.perms _ hp ρ g (_ :: us) (.cons ((h.last _ _ hu).later g.rest) a)
  | @nest c cs b G ds H hp hq =>
    refine h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) fun p m => mem_cons_or m fun e => ?_
    subst e
    intro ρ g us a
    have g := (later_tokens (σ := σ) (τ := { σ with perms := _ :: σ.perms }) rfl rfl rfl rfl).trans g
    obtain ⟨xs, ys, rfl, ax, ay⟩ := a.split
    obtain ⟨u, fu, hu⟩ := h.perms _ hq ρ g xs ax
    obtain ⟨v, fv, hv⟩ := h.perms _ hp ρ g (u :: ys) (.cons fu ay)
    exact ⟨v, fv, xs, ys, u, rfl, hu, hv⟩
  | @rotate c cs b G hp =>
    refine h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) fun p m => mem_cons_or m fun e => ?_
    subst e
    intro ρ g us a
    have g := (later_tokens (σ := σ) (τ := { σ with perms := _ :: σ.perms }) rfl rfl rfl rfl).trans g
    obtain ⟨xs, ys, rfl, ax, ay⟩ := a.split
    cases ay with | cons fu ay => cases ay with | nil =>
      obtain ⟨v, fv, hv⟩ := h.perms _ hp ρ g _ (.cons fu ax)
      exact ⟨v, fv, xs, _, rfl, hv⟩
  | @contract cs b G G' hp imp =>
    refine h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl)
      (fun _ _ => .inl) fun p m => mem_cons_or m fun e => ?_
    subst e
    intro ρ g us a
    have g := (later_tokens (σ := σ) (τ := { σ with perms := _ :: σ.perms }) rfl rfl rfl rfl).trans g
    obtain ⟨v, fv, hv⟩ := h.perms _ hp ρ g us a
    exact ⟨v, fv, imp us v hv⟩
  | whole hp a f =>
    exact h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest
      (fun _ _ m => mem_cons_or m fun e => by cases e; exact f) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl)
  | @stop a =>
    have l : Later σ { σ with ended := fun a' => a' = a ∨ σ.ended a' } :=
      ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => .inr h, fun _ _ h => h, fun _ h _ => h⟩
    exact h.of l h.hands h.rest (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ => .inl)
  | giveBack hb he f =>
    exact h.of (later_tokens rfl rfl rfl rfl) h.hands h.rest (fun _ _ => .inl)
      (fun _ _ m => mem_cons_or m fun e => by cases e; exact f) (fun _ _ => .inl) (fun _ => .inl)

theorem Reach.inv (r : Reach σ) : Inv σ := by
  induction r with
  | start => exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  | step _ s ih => exact ih.step s

/-! ## The results -/

/-- ***Agree***: in every state that can be reached, `Last<b, v>` and `Left<b, w>` have
`v = w`. -/
theorem agree (r : Reach σ) (l : (b, v) ∈ σ.last) (g : (b, w) ∈ σ.left) : v = w :=
  (r.inv.last b v l).holds (r.inv.left b w g)

/-- There is one final value. -/
theorem last_one (r : Reach σ) (l : (b, v) ∈ σ.last) (g : (b, w) ∈ σ.last) : v = w :=
  (r.inv.last b v l).one (r.inv.last b w g)

/-- What *Freeze*'s shared reference leads to is what the place holds after the
borrow. -/
theorem read_frozen (r : Reach σ) (l : (b, v) ∈ σ.frozen) (g : (b, w) ∈ σ.left) : v = w :=
  (r.inv.frozen b v l).holds (r.inv.left b w g)

/-- ***Return***, ***Split***, ***Through***: with the `Last` of every part, the rule's step can be
taken, and the value it gives is one of which the callee's `gives` block holds. -/
theorem contract (r : Reach σ) (p : ⟨cs, b, G⟩ ∈ σ.perms) (a : All (fun c u => (c, u) ∈ σ.last) cs us) :
    ∃ v, Fix σ.rest (.loan b) v ∧ G us v ∧ ∀ w, (b, w) ∈ σ.last ∨ (b, w) ∈ σ.left → w = v := by
  obtain ⟨v, f, g⟩ := r.inv.perms _ p σ (.refl σ) us (a.mono fun c u m => r.inv.last c u m)
  exact ⟨v, f, g, fun w m => m.elim (fun m => (r.inv.last b w m).one f) fun m => (f.holds (r.inv.left b w m)).symm⟩

/-- A part that is still in hand: the whole has no `Last`, and none can be made
of it. (`refs.final`: "nothing can be proved of `final!(r)`".) -/
theorem no_last_while_used (r : Reach σ) (hb : σ.rest b = some (.pair (.loan c) t))
    (hc : σ.hands c = some s) : (b, v) ∉ σ.last := by
  intro m
  cases r.inv.last b v m with
  | loan e f =>
    rw [hb] at e; cases e
    cases f with | pair x _ => cases x with | loan e _ => rw [(r.inv.hands c s hc).2] at e; cases e

/-! ## What goes wrong without a condition

Each of these leaves out one condition of a rule, and then *Agree* is wrong. -/

/-- *Give up* without `&Alive<'a>`: a place holds 1 when its borrow ends. The program
that kept the reference then writes 2 through it and gives it up. -/
theorem give_up_needs_alive : ∃ (σ : State) (b : Origin) (t : Val) (v w : Snap), Reach σ ∧ σ.hands b = some t ∧
    Fix σ.rest t v ∧ (b, w) ∈ σ.left ∧ v ≠ w := by
  let σ1 : State := { next := 1, life := setLife (fun _ => 0) 0 0, hands := set (fun _ => none) 0 (some (.num 2)) }
  have r1 : Reach σ1 := .step .start (.borrow (t := .num 2) (a := 0) trivial nofun)
  let σ2 : State := { σ1 with ended := fun a' => a' = 0 ∨ σ1.ended a' }
  have r2 : Reach σ2 := .step r1 (.stop (a := 0))
  have dead : σ2.ended (σ2.life 0) := .inl rfl
  exact ⟨_, 0, .num 2, .num 2, .num 1,
    .step r2 (.giveBack (b := 0) (w := .num 1) Nat.zero_lt_one dead (.lost rfl ⟨Nat.zero_lt_one, dead⟩)),
    rfl, .num, List.mem_cons_self, by simp⟩

/-- The equality of two models isn't enough to use the `Last` of another
reference: two places hold 1, and one of them ends with 2. So a contract that
speaks only of models says nothing of which reference it returned. -/
theorem equal_models_are_not_enough : ∃ (σ τ : State) (b c : Origin) (t : Val) (v w : Snap), Reach σ ∧ Reach τ ∧
    Later σ τ ∧ σ.hands b = some t ∧ σ.hands c = some t ∧ (b, v) ∈ τ.last ∧ (c, w) ∈ τ.last ∧ v ≠ w := by
  let h0 : Origin → Option Val := fun _ => none
  let σ1 : State := { next := 1, life := setLife (fun _ => 0) 0 0, hands := set h0 0 (some (.num 1)) }
  have r1 : Reach σ1 := .step .start (.borrow (t := .num 1) (a := 0) trivial nofun)
  let σ2 : State := { σ1 with next := 2, life := setLife σ1.life 1 0, hands := set σ1.hands 1 (some (.num 1)) }
  have r2 : Reach σ2 := .step r1 (.borrow (t := .num 1) (a := 0) trivial nofun)
  let hs := set σ2.hands 1 (some (.num 2))
  have r3 : Reach { σ2 with hands := hs } := by
    refine .step r2 (.use hs ?_)
    intro b t m
    have hb : b < 2 := by
      simp only [hs, σ2, σ1, h0, set] at m
      split at m
      · omega
      · split at m
        · omega
        · cases m
    have hw : Whole t := by
      simp only [hs, σ2, σ1, h0, set] at m
      split at m
      · cases m; trivial
      · split at m
        · cases m; trivial
        · cases m
    exact ⟨hw, hb, .inl ⟨rfl, nofun⟩⟩
  have r4 := Reach.step r3 (.giveUp (b := 0) (t := .num 1) (v := .num 1) rfl nofun .num)
  have r5 := Reach.step r4 (.giveUp (b := 1) (t := .num 2) (v := .num 2) rfl nofun .num)
  refine ⟨σ2, _, 0, 1, .num 1, .num 1, .num 2, r2, r5, ?_, rfl, rfl, .tail _ (.head _), .head _, by simp⟩
  exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h, nofun, fun _ _ l => nomatch l.2⟩

end Proverb.CoreSpec.FinalValues

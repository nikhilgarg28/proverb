import Proverb.CoreSpec.Rules

/-!
# Holds that end before a join (`core.check.join.release`)

Two results about the rule.

1. `arrives_enters`, about the checking rules themselves (`Rules.lean`): the
   body of a join point starts with exactly the holds that each arriving
   path has left in force, and a hold that ended on the way is neither in force
   nor a name there.
2. `Small.sound`, about a small language with places, holds, facts about
   contents and joins: a program that the rule accepts never writes a held
   place, never uses a hold that ended, and every fact it states about
   a content is true. `Small.some_paths_unsound` shows that it matters that
   *every* path has released the hold.

The small language has no loops (a loop's head and exit take no released
hold), no holds of parts of a place, and no holds through other holds.
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm]
variable (K : Logic Tm LT) (D : Decls Tm LT)

namespace State

omit [DecidableEq Tm] in
/-- Dropping no hold changes nothing: a join where no hold ended is checked
as before. -/
theorem dropHolds_nil (S : State Tm LT) : S.dropHolds [] = S := rfl

omit [DecidableEq Tm] in
theorem mem_dropHolds_holds {S : State Tm LT} {R : List String} {h : Hold Tm LT} :
    h ∈ (S.dropHolds R).holds ↔ h ∈ S.holds ∧ h.name ∉ R := by
  induction R generalizing S with
  | nil => simp [dropHolds]
  | cons x R ih =>
    have := ih (S := S.dropHold x)
    simp only [dropHolds, List.foldl_cons] at this ⊢
    rw [this]; simp [dropHold, and_assoc]

omit [DecidableEq Tm] in
theorem mem_dropHolds_locals {S : State Tm LT} {R : List String} {e : String × Local Tm LT} :
    e ∈ (S.dropHolds R).locals ↔ e ∈ S.locals ∧ e.1 ∉ R := by
  induction R generalizing S with
  | nil => simp [dropHolds]
  | cons x R ih =>
    have := ih (S := S.dropHold x)
    simp only [dropHolds, List.foldl_cons] at this ⊢
    rw [this]; simp [dropHold, and_assoc]

end State

/-- What a join point's body starts with, against a path that arrives. -/
theorem arrives_enters {S S0 Sb : State Tm LT} {R : List String} {sig : JoinSig Tm LT}
    {args : List (LArg Tm LT)} (base : sig.base = S0.dropHolds R)
    (arrives : Arrives K D S sig args)
    (enters : Enters K D (S0.dropHolds R) sig.listed sig.params sig.unavailable sig.moved
      sig.shaped Sb) :
    Sb.holds = S.holds ∧ (∀ h ∈ S0.holds, h.name ∉ R → h ∈ S.holds) ∧
      ∀ x ∈ R, ∀ h ∈ Sb.holds, h.name ≠ x := by
  obtain ⟨_, _, _, _, _, _, _, same⟩ := arrives
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := enters
  rw [base] at same
  refine ⟨same.symm, ?_, ?_⟩
  · intro h hh hn
    rw [same]; exact State.mem_dropHolds_holds.2 ⟨hh, hn⟩
  · intro x hx h hh hn
    exact (State.mem_dropHolds_holds.1 hh).2 (hn ▸ hx)

/-! ## A small language -/
namespace Small

abbrev Name := Nat
abbrev Val := Nat

/-- `hold x ex p`: `x` is a reference to `p`, exclusive or shared. `claim` and
`claimAt` state what a place holds, read directly or through a hold.
`join j body rest` runs `rest`, whose `jump j` goes on with `body`. -/
inductive Stmt where
  | write (p : Name) (v : Val) (s : Stmt)
  | claim (p : Name) (v : Val) (s : Stmt)
  | hold (x : Name) (ex : Bool) (p : Name) (s : Stmt)
  | writeAt (x : Name) (v : Val) (s : Stmt)
  | claimAt (x : Name) (v : Val) (s : Stmt)
  | release (x : Name) (s : Stmt)
  | branch (s t : Stmt)
  | join (j : Name) (body rest : Stmt)
  | jump (j : Name)
  | done

/-! ### What a program does -/

structure Loan where
  name : Name
  ex : Bool
  place : Name
  deriving DecidableEq

abbrev Mem := Name → Val

def set {A : Type} (m : Name → A) (p : Name) (v : A) : Name → A := fun q => if q = p then v else m q

/-- Every way to run the program from a memory and the references that exist
is free of misuse, and every claim it reaches is true. -/
def Safe (J : Name → Mem → List Loan → Prop) (m : Mem) (h : List Loan) : Stmt → Prop
  | .write p v s => (∀ l ∈ h, l.place ≠ p) ∧ Safe J (set m p v) h s
  | .claim p v s => (∀ l ∈ h, l.place = p → l.ex = false) ∧ m p = v ∧ Safe J m h s
  | .hold x ex p s =>
      (∀ l ∈ h, l.place = p → ex = false ∧ l.ex = false) ∧ Safe J m (⟨x, ex, p⟩ :: h) s
  | .writeAt x v s => ∃ p, ⟨x, true, p⟩ ∈ h ∧ Safe J (set m p v) h s
  | .claimAt x v s => ∃ ex p, ⟨x, ex, p⟩ ∈ h ∧ m p = v ∧ Safe J m h s
  | .release x s => (∃ l ∈ h, l.name = x) ∧ Safe J m (h.filter (·.name ≠ x)) s
  | .branch s t => Safe J m h s ∧ Safe J m h t
  | .join j body rest => Safe (set J j fun m h => Safe J m h body) m h rest
  | .jump j => J j m h
  | .done => True

/-! ### The checker's state and rules -/

/-- A hold in force, with what is known of its content. -/
structure Held where
  loan : Loan
  content : Option Val

/-- What is known of each place, and the holds in force. While a place is held
exclusively, `known` keeps what it held when the hold began, as `G` does. -/
structure Ctx where
  known : Name → Option Val
  holds : List Held

def Ctx.drop (G : Ctx) (R : List Name) : Ctx :=
  { G with holds := G.holds.filter (·.loan.name ∉ R) }

/-- The places `U` have a content of which nothing is known. -/
def Ctx.forget (G : Ctx) (U : Name → Prop) [DecidablePred U] : Ctx :=
  { G with known := fun p => if U p then none else G.known p }

/-- The state that a jump is compared with, and the places that differ. -/
structure Point where
  base : Ctx
  U : Name → Prop

/-- `every` says that a hold that has ended after the join has ended on every
path. The rule is `Checks true`. -/
inductive Checks (every : Bool) : (Name → Option Point) → Ctx → Stmt → Prop
  | write {J G p v s} : (∀ l ∈ G.holds, l.loan.place ≠ p) →
      Checks every J { G with known := set G.known p (some v) } s → Checks every J G (.write p v s)
  | claim {J G p v s} : (∀ l ∈ G.holds, l.loan.place = p → l.loan.ex = false) →
      G.known p = some v → Checks every J G s → Checks every J G (.claim p v s)
  | hold {J G x ex p s} : (∀ l ∈ G.holds, l.loan.name ≠ x) →
      (∀ l ∈ G.holds, l.loan.place = p → ex = false ∧ l.loan.ex = false) →
      Checks every J { G with holds := ⟨⟨x, ex, p⟩, G.known p⟩ :: G.holds } s →
      Checks every J G (.hold x ex p s)
  | writeAt {J G x p c v s} : ⟨⟨x, true, p⟩, c⟩ ∈ G.holds →
      Checks every J { G with holds := G.holds.map fun l =>
        if l.loan.name = x then { l with content := some v } else l } s →
      Checks every J G (.writeAt x v s)
  | claimAt {J G x ex p v s} : ⟨⟨x, ex, p⟩, some v⟩ ∈ G.holds →
      Checks every J G s → Checks every J G (.claimAt x v s)
  | release {J G l s} : l ∈ G.holds →
      Checks every J { (G.drop [l.loan.name]) with
        known := if l.loan.ex then set G.known l.loan.place l.content else G.known } s →
      Checks every J G (.release l.loan.name s)
  | branch {J G s t} : Checks every J G s → Checks every J G t → Checks every J G (.branch s t)
  /-- `core.check.join.release`: the body starts without the holds `R`, and
  with nothing known of the places `U`. -/
  | join {J G j body rest} (R : List Name) (U : Name → Prop) [DecidablePred U] :
      Checks every J ((G.drop R).forget U) body →
      Checks every (set J j (some ⟨G.drop R, U⟩)) G rest →
      Checks every J G (.join j body rest)
  | jump {J G j P} : J j = some P →
      (if every then G.holds = P.base.holds else ∀ l ∈ P.base.holds, l ∈ G.holds) →
      (∀ p, ¬ P.U p → G.known p = P.base.known p) → Checks every J G (.jump j)
  | done {J G} : Checks every J G .done

/-! ### The rule is sound -/

/-- The memory `m` and references `h` are as `G` says. -/
structure Fits (G : Ctx) (m : Mem) (h : List Loan) : Prop where
  loans : h = G.holds.map (·.loan)
  names : (G.holds.map (·.loan.name)).Nodup
  /-- Two holds of one place are both shared. -/
  apart : ∀ l ∈ G.holds, ∀ k ∈ G.holds, l.loan.place = k.loan.place → l.loan.name ≠ k.loan.name →
    l.loan.ex = false ∧ k.loan.ex = false
  known : ∀ p v, G.known p = some v → (∀ l ∈ G.holds, l.loan.place = p → l.loan.ex = false) → m p = v
  content : ∀ l ∈ G.holds, ∀ v, l.content = some v → m l.loan.place = v

theorem name_inj {hs : List Held} (n : (hs.map (·.loan.name)).Nodup) {l k : Held}
    (hl : l ∈ hs) (hk : k ∈ hs) (e : l.loan.name = k.loan.name) : l = k := by
  induction hs with
  | nil => cases hl
  | cons a hs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at n
    cases List.mem_cons.1 hl with
    | inl la =>
      cases List.mem_cons.1 hk with
      | inl ka => exact la.trans ka.symm
      | inr k' => exact absurd (e.symm.trans (congrArg (·.loan.name) la)) (n.1 k k')
    | inr l' =>
      cases List.mem_cons.1 hk with
      | inl ka => exact absurd (e.trans (congrArg (·.loan.name) ka)) (n.1 l l')
      | inr k' => exact ih n.2 l' k'

/-- What each label stands for is safe wherever its point's state fits. -/
def Means (J : Name → Option Point) (Jd : Name → Mem → List Loan → Prop) : Prop :=
  ∀ j P, J j = some P → ∀ G m h, Fits G m h → G.holds = P.base.holds →
    (∀ p, ¬ P.U p → G.known p = P.base.known p) → Jd j m h

/-- A program that the rules accept is safe from every memory that is as the
checker's state says: it writes no held place, uses no hold that has ended,
and each of its claims is true. -/
theorem sound {J G s} (c : Checks true J G s) :
    ∀ Jd m h, Means J Jd → Fits G m h → Safe Jd m h s := by
  induction c with
  | @write J G p v s free _ ih =>
    intro Jd m h mean f
    refine ⟨?_, ih _ _ _ mean ⟨f.loans, f.names, f.apart, ?_, ?_⟩⟩
    · intro l hl; rw [f.loans] at hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; exact free k hk
    · intro q w hq ho
      simp only [set] at hq ⊢
      split at hq <;> rename_i e
      · simp only [e, ite_true]; exact Option.some.inj hq
      · simp only [e, ite_false]; exact f.known q w hq ho
    · intro l hl w hw
      simp only [set, free l hl, ite_false]; exact f.content l hl w hw
  | @claim J G p v s open_ known _ ih =>
    intro Jd m h mean f
    refine ⟨?_, f.known p v known open_, ih _ _ _ mean f⟩
    intro l hl; rw [f.loans] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; exact open_ k hk
  | @hold J G x ex p s fresh free _ ih =>
    intro Jd m h mean f
    refine ⟨?_, ih _ _ _ mean ⟨by simp [f.loans], ?_, ?_, ?_, ?_⟩⟩
    · intro l hl; rw [f.loans] at hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl; exact free k hk
    · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fresh, f.names⟩
    · intro l hl k hk e n
      rcases List.mem_cons.1 hl with rfl | hl <;> rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd rfl n
      · exact free k hk e.symm
      · exact (free l hl e).symm
      · exact f.apart l hl k hk e n
    · intro q w hq ho
      exact f.known q w hq fun l hl => ho l (List.mem_cons_of_mem _ hl)
    · intro l hl w hw
      rcases List.mem_cons.1 hl with rfl | hl
      · exact f.known p w hw fun k hk e => (free k hk e).2
      · exact f.content l hl w hw
  | @writeAt J G x p c v s mem _ ih =>
    intro Jd m h mean f
    have alone : ∀ l ∈ G.holds, l.loan.name ≠ x → l.loan.place ≠ p := by
      intro l hl n e
      have := (f.apart l hl _ mem e n).2; cases this
    refine ⟨p, ?_, ih _ _ _ mean ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [f.loans]; exact List.mem_map.2 ⟨_, mem, rfl⟩
    · rw [f.loans, List.map_map]; apply List.map_congr_left; intro l _
      simp only [Function.comp]; split <;> rfl
    · have : (fun l : Held => l.loan.name) ∘ (fun l : Held =>
          if l.loan.name = x then { l with content := some v } else l) = fun l => l.loan.name := by
        funext l; simp only [Function.comp]; split <;> rfl
      rw [List.map_map, this]; exact f.names
    · intro l hl k hk
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
      have := f.apart l' hl' k' hk'
      split <;> split <;> exact this
    · intro q w hq ho
      have ho' : ∀ l ∈ G.holds, l.loan.place = q → l.loan.ex = false := by
        intro l hl e
        have := ho _ (List.mem_map.2 ⟨l, hl, rfl⟩)
        split at this <;> exact this e
      have : q ≠ p := by rintro rfl; have := ho' _ mem rfl; cases this
      simp only [set, this, ite_false]; exact f.known q w hq ho'
    · intro l hl w hw
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      split at hw <;> rename_i e
      · have : l' = _ := name_inj f.names hl' mem e
        subst this
        simp only [ite_true, set]; exact Option.some.inj hw
      · simp only [e, ite_false, set, alone l' hl' e]; exact f.content l' hl' w hw
  | @claimAt J G x ex p v s mem _ ih =>
    intro Jd m h mean f
    exact ⟨ex, p, by rw [f.loans]; exact List.mem_map.2 ⟨_, mem, rfl⟩,
      f.content _ mem v rfl, ih _ _ _ mean f⟩
  | @release J G l s mem _ ih =>
    intro Jd m h mean f
    have sub : ∀ k ∈ (G.drop [l.loan.name]).holds, k ∈ G.holds ∧ k.loan.name ≠ l.loan.name := by
      intro k hk; simpa [Ctx.drop] using hk
    refine ⟨⟨l.loan, by rw [f.loans]; exact List.mem_map.2 ⟨l, mem, rfl⟩, rfl⟩,
      ih _ _ _ mean ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [f.loans, List.filter_map]; simp [Ctx.drop, Function.comp_def]
    · exact (List.filter_sublist.map _).nodup f.names
    · intro a ha b hb; exact f.apart a (sub a ha).1 b (sub b hb).1
    · intro q w hq ho
      have others : ∀ k ∈ G.holds, k.loan.place = q → k ≠ l → k.loan.ex = false := by
        intro k hk e n
        refine ho k ?_ e
        simp only [Ctx.drop, List.mem_filter]
        exact ⟨hk, by simpa using fun e' => n (name_inj f.names hk mem e')⟩
      by_cases ex : l.loan.ex
      · simp only [ex, ite_true, set] at hq
        split at hq <;> rename_i e
        · rw [e]; exact f.content l mem w hq
        · refine f.known q w hq fun k hk e' => others k hk e' ?_
          rintro rfl; exact e e'.symm
      · simp only [ex] at hq
        refine f.known q w hq fun k hk e' => ?_
        by_cases n : k = l
        · subst n; simpa using ex
        · exact others k hk e' n
    · intro k hk w hw; exact f.content k (sub k hk).1 w hw
  | branch _ _ ih1 ih2 => intro Jd m h mean f; exact ⟨ih1 _ _ _ mean f, ih2 _ _ _ mean f⟩
  | @join J G j body rest R U _ _ _ ihb ihr =>
    intro Jd m h mean f
    refine ihr _ _ _ ?_ f
    intro i P hi G' m' h' f' holds known
    simp only [set] at hi ⊢
    split at hi <;> rename_i e
    · cases hi
      simp only [e, ite_true]
      refine ihb _ _ _ mean ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [f'.loans, holds]; rfl
      · have := f'.names; rw [holds] at this; exact this
      · have := f'.apart; rw [holds] at this; exact this
      · intro p v hp ho
        simp only [Ctx.forget] at hp
        split at hp <;> rename_i u
        · cases hp
        · refine f'.known p v ((known p u).trans hp) ?_
          rw [holds]; exact ho
      · have := f'.content; rw [holds] at this; exact this
    · simp only [e, ite_false]; exact mean i P hi G' m' h' f' holds known
  | @jump J G j P look holds known =>
    intro Jd m h mean f
    exact mean j P look G m h f (by simpa using holds) known
  | done => intros; trivial

/-- From no holds, no knowledge and no labels, any memory will do. -/
theorem sound_program {s} (c : Checks true (fun _ => none) ⟨fun _ => none, []⟩ s) (m : Mem) :
    Safe (fun _ _ _ => False) m [] s :=
  sound c _ _ _ (fun _ _ h => by cases h)
    ⟨rfl, List.nodup_nil, by simp, by simp, by simp⟩

/-- `hold x = &0; join 0 = (write 0 1) in if .. { release x; jump 0 } else { jump 0 }` -/
def onePath : Stmt :=
  .hold 0 false 0 (.join 0 (.write 0 1 .done) (.branch (.release 0 (.jump 0)) (.jump 0)))

/-- Were it enough that some path released the hold, the checker would accept
a program that writes a place while a reference to it is in use. -/
theorem some_paths_unsound :
    Checks false (fun _ => none) ⟨fun _ => none, []⟩ onePath ∧
      ¬ Safe (fun _ _ _ => False) (fun _ => 0) [] onePath := by
  constructor
  · refine .hold (by simp) (by simp) (.join [0] (fun _ => False) ?_ (.branch ?_ ?_))
    · exact .write (by simp [Ctx.drop, Ctx.forget]) .done
    · refine .release (l := ⟨⟨0, false, 0⟩, none⟩) (by simp) (.jump (by simp [set]; rfl) ?_ ?_) <;>
        simp [Ctx.drop]
    · refine .jump (by simp [set]; rfl) ?_ ?_ <;> simp [Ctx.drop]
  · intro h; simp [onePath, Safe, set] at h

end Small
end Proverb.CoreSpec

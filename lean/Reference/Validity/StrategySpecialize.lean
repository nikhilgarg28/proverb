import Reference.Validity.BoundValue
import Reference.Validity.StrategyFacts

/-! The ordinary term reader resolves a public description at the
expected domain. It handles local identities, elaboration and typing.
Only a named universal in the actual fact supplies such a domain. -/
namespace Reference.Validity.StrategySpecialize
open StrategyGoal StrategyTerm SpecializeTerm

-- spec: logic.strategy.steps logic.strategy.term
structure Reader where
  read : Source → Term → Option Source
  typed : Source → Term → Source → Prop
  checked : ∀ d t a, read d t = some a ↔ typed d t a

-- spec: logic.strategy.steps logic.prop.forall
def specialize (r : Reader) (id : Nat) (f : Fact) (t : Term) : Option Fact :=
  match f.proposition with
  | .pair (.bind (some i)) domain body =>
    (r.read domain t).map fun a => ⟨id,applyAt i a body⟩
  | _ => none

-- spec: logic.strategy.steps logic.prop.forall
def Instance (r : Reader) (id : Nat) (f : Fact) (t : Term) (out : Fact) :=
  ∃ i d p a, f.proposition = .pair (.bind (some i)) d p ∧ r.typed d t a ∧
    out.id = id ∧ StrategySwap.Every ⟨.leaf (.ref i),a⟩ p out.proposition

-- spec: logic.strategy.steps logic.prop.forall
theorem some_iff (r : Reader) (id : Nat) (f : Fact) (t : Term) (out : Fact) :
    specialize r id f t = some out ↔ Instance r id f t out := by
  cases out
  unfold specialize Instance
  cases f.proposition with
  | pair op d p =>
    cases op with
    | bind o =>
      cases o <;> simp [Option.map_eq_some_iff,r.checked,applyAt,← StrategySwap.replaced,and_assoc]
      simp only [eq_comm]
    | _ => simp
  | _ => simp

-- spec: logic.strategy.steps
theorem none_iff (r : Reader) (id : Nat) (f : Fact) (t : Term) :
    specialize r id f t = none ↔
      ∀ i d p, f.proposition = .pair (.bind (some i)) d p → ¬ ∃ a, r.typed d t a := by
  constructor
  · intro no i d p eq
    rintro ⟨a,yes⟩
    simp [specialize,eq,(r.checked ..).mpr yes] at no
  · intro fail
    cases h : specialize r id f t with
    | none => rfl
    | some out =>
      obtain ⟨i,d,p,a,eq,yes,_⟩ := (some_iff ..).mp h
      exact False.elim (fail i d p eq ⟨a,yes⟩)

-- spec: logic.strategy.steps logic.strategy.term
theorem implication (r : Reader) (id h : Nat) (a p : Source) (t : Term) :
    says ⟨h,.pair (.bind none) a p⟩ = .pair (.bind ()) (describe [] a) (describe [none] p) ∧
    specialize r id ⟨h,.pair (.bind none) a p⟩ t = none := ⟨rfl,rfl⟩

-- spec: logic.strategy.steps
def stage (r : Reader) (id : Nat) (f : Fact) : Stage Term (Option Fact) Empty :=
  ⟨fun t out => match out with
    | some y => Instance r id f t y
    | none => ∀ i d p, f.proposition = .pair (.bind (some i)) d p → ¬ ∃ a, r.typed d t a,
    fun _ _ => False,fun t => .ok (specialize r id f t),
    fun t out => by cases out <;> simp only [Except.ok.injEq,some_iff,none_iff],
    fun _ err => nomatch err⟩

-- spec: logic.strategy.steps logic.strategy.term logic.strategy.goal
theorem description (r : Reader) (id h i : Nat) (domain body a : Source) (t : Term)
    (typed : r.typed domain t a) (safe : Fresh i a [] body) :
    (specialize r id ⟨h,.pair (.bind (some i)) domain body⟩ t).map says =
      some (fill (describe [] a) 0 (describe [some i] body)) := by
  simp only [specialize,(r.checked ..).mpr typed,Option.map_some,says]
  exact congrArg some (opened _ _ _ [] safe)

-- spec: logic.strategy.steps logic.prop.forall
structure Meaning (V : Type) extends BoundValue.Model V where
  base : V
  holds : V → Prop
  member : V → V → Prop
  universal : ∀ d p, holds (bind d p) ↔ ∀ v, member d v → holds (p v)

variable {V : Type}

-- spec: logic.strategy.steps logic.prop.forall
def value (m : Meaning V) (a : Source) :=
  BoundValue.eval m.toModel (fun _ => m.base) (describe [] a)

-- spec: logic.prop.forall logic.strategy.steps
theorem eliminate (m : Meaning V) (i : Nat) (d p a : Source)
    (member : m.member (value m d) (value m a)) (safe : Fresh i a [] p)
    (proof : m.holds (value m (.pair (.bind (some i)) d p))) :
    m.holds (value m (applyAt i a p)) := by
  have body := (m.universal (value m d) (fun v =>
    BoundValue.eval m.toModel (BoundValue.push (fun _ => m.base) v) (describe [some i] p))).mp
      proof (value m a) member
  rw [value,BoundValue.instance_value m.toModel m.base i a p safe]
  exact body

-- spec: logic.strategy.steps logic.prop.forall
theorem sound (r : Reader) (m : Meaning V)
    (typed : ∀ d t a, r.typed d t a → m.member (value m d) (value m a))
    (id : Nat) (f : Fact) (t : Term) (out : Fact)
    (safe : ∀ i d p a, f.proposition = .pair (.bind (some i)) d p → r.typed d t a → Fresh i a [] p)
    (proof : m.holds (value m f.proposition)) (yes : specialize r id f t = some out) :
    m.holds (value m out.proposition) := by
  obtain ⟨i,d,p,a,eq,ok,_,body⟩ := (some_iff ..).mp yes
  rw [eq] at proof
  have given : applyAt i a p = out.proposition := (StrategySwap.replaced ..).mpr body
  rw [← given]
  exact eliminate m i d p a (typed d t a ok) (safe i d p a eq ok) proof

end Reference.Validity.StrategySpecialize

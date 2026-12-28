import Reference.Validity.StrategySpecialize

/-! An explicit spine of arguments to a quantified proof, once the
proposition of its callee is known. The premise check is the ordinary
one in the caller's context. The absence of a value argument never
selects an instance. A proof argument may itself be a written hole. -/
namespace Reference.Validity.ForallUse
open StrategyTerm StrategySpecialize SpecializeTerm

-- spec: logic.prop.forall
inductive Argument where
  | value (t : Term)
  | evidence (proof : Option Nat)

-- spec: logic.prop.forall
structure Site where
  reader : Reader
  premise : Source → Option Nat → Bool

-- spec: logic.prop.forall
inductive Uses (s : Site) : Source → List Argument → Source → Prop where
  | done : Uses s p [] p
  | value : s.reader.typed d t a → Uses s (applyAt i a p) rest out →
      Uses s (.pair (.bind (some i)) d p) (.value t :: rest) out
  | proof : s.premise pre h = true → Uses s p rest out →
      Uses s (.pair (.bind none) pre p) (.evidence h :: rest) out

-- spec: logic.prop.forall
def applyArgs (s : Site) (p : Source) : List Argument → Option Source
  | [] => some p
  | arg :: rest =>
    match p,arg with
    | .pair (.bind (some i)) d body,.value t =>
      (s.reader.read d t).bind fun a => applyArgs s (applyAt i a body) rest
    | .pair (.bind none) pre body,.evidence h =>
      if s.premise pre h then applyArgs s body rest else none
    | _,_ => none

-- spec: logic.prop.forall
theorem applied (s : Site) (p : Source) (args : List Argument) (out : Source) :
    applyArgs s p args = some out ↔ Uses s p args out := by
  constructor
  · induction args generalizing p with
    | nil => intro e; cases Option.some.inj e; exact .done
    | cons arg rest ih =>
      unfold applyArgs
      split
      · intro yes
        obtain ⟨a,hit,more⟩ := Option.bind_eq_some_iff.mp yes
        exact .value ((s.reader.checked ..).mp hit) (ih _ more)
      · split
        · exact fun h => .proof ‹_› (ih _ h)
        · intro no; contradiction
      · intro no; contradiction
  · intro h
    induction h with
    | done => rfl
    | value typed _ ih => simp only [applyArgs,(s.reader.checked ..).mpr typed,Option.bind_some,ih]
    | proof has _ ih => simp [applyArgs,has,ih]

-- spec: logic.prop.forall
theorem rejected (s : Site) (p : Source) (args : List Argument) :
    applyArgs s p args = none ↔ ¬ ∃ out, Uses s p args out := by
  simp only [← applied]
  cases applyArgs s p args <;> simp

-- spec: logic.prop.forall
def stage (s : Site) (p : Source) : Stage (List Argument) Source Unit :=
  ⟨Uses s p,fun args _ => ¬ ∃ out, Uses s p args out,
    fun args => match applyArgs s p args with | some x => .ok x | none => .error (),
    fun args out => by rw [← applied]; cases applyArgs s p args <;> simp,
    fun args _ => by rw [← rejected]; cases applyArgs s p args <;> simp⟩

-- spec: logic.prop.forall
theorem explicit (s : Site) (i : Nat) (d p : Source) (args : List Argument) (out : Source) :
    Uses s (.pair (.bind (some i)) d p) args out ↔
      (args = [] ∧ out = .pair (.bind (some i)) d p) ∨
      ∃ t a rest, args = .value t :: rest ∧ s.reader.typed d t a ∧ Uses s (applyAt i a p) rest out := by
  constructor
  · intro h
    cases h with
    | done => exact .inl ⟨rfl,rfl⟩
    | value typed rest => exact .inr ⟨_,_,_,rfl,typed,rest⟩
  · rintro (⟨rfl,rfl⟩|⟨_,_,_,rfl,typed,rest⟩)
    · exact .done
    · exact .value typed rest

-- spec: logic.prop.forall
theorem curried (s : Site) (p : Source) (xs ys : List Argument) :
    applyArgs s p (xs ++ ys) = (applyArgs s p xs).bind (fun q => applyArgs s q ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append]
    conv => lhs; unfold applyArgs
    conv => rhs; arg 1; unfold applyArgs
    split
    · simp only [ih,Option.bind_assoc]
    · split <;> simp [ih]
    · rfl

-- spec: logic.prop.forall logic.strategy.steps
theorem strategy (s : Site) (p : Source) (t : Term) (fresh h : Nat) :
    applyArgs s p [.value t] =
      (specialize s.reader fresh ⟨h,p⟩ t).map StrategyGoal.Fact.proposition := by
  cases p with
  | pair op d p =>
    cases op with
    | bind o =>
      cases o <;> cases eq : s.reader.read d t <;> simp [applyArgs,specialize,eq]
    | _ => rfl
  | _ => rfl

-- spec: logic.prop.forall
def Fresh (s : Site) : Source → List Argument → Prop
  | .pair (.bind (some i)) d p,.value t :: rest =>
    ∀ a, s.reader.typed d t a →
      SpecializeTerm.Fresh i a [] p ∧ Fresh s (applyAt i a p) rest
  | .pair (.bind none) _ p,.evidence _ :: rest => Fresh s p rest
  | _,_ => True

-- spec: logic.prop.forall logic.strategy.steps
theorem sound {V : Type} (s : Site) (m : Meaning V)
    (typed : ∀ d t a, s.reader.typed d t a → m.member (value m d) (value m a))
    (premise : ∀ pre h, s.premise pre h = true → m.holds (value m pre))
    (mp : ∀ pre q, m.holds (value m (.pair (.bind none) pre q)) →
      m.holds (value m pre) → m.holds (value m q))
    (p : Source) (args : List Argument) (out : Source) (ok : Uses s p args out)
    (safe : Fresh s p args) (proof : m.holds (value m p)) : m.holds (value m out) := by
  induction ok with
  | done => exact proof
  | @proof pre h p _ _ yes _ ih => exact ih safe (mp pre p proof (premise _ _ yes))
  | @value d t a i p _ _ yes _ ih =>
    obtain ⟨fresh,more⟩ := safe a yes
    exact ih more (eliminate m i d p a (typed d t a yes) fresh proof)

end Reference.Validity.ForallUse

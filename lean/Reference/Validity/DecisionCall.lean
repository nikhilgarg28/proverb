import Reference.Validity.DecisionHeader

/-! Decide at an already resolved and argument-aligned application.
Lookup provides at most one method. The caller uses its published
requirements, even across a module boundary. Visibility of the owner
has been checked by resolution. -/
namespace Reference.Validity.DecisionCall
open DecisionHeader DecisionFact

-- spec: logic.decide.fn logic.decide.fn.proof
structure Facts where
  bound : Nat → Bool
  need : Nat → Bool

-- spec: logic.decide.fn logic.decide.fn.proof
def Has (evidence : Nat → Bool) (keys : List Nat) := ∀ k ∈ keys, evidence k = true

-- spec: logic.decide.fn logic.decide.fn.proof
def CanCall (f : Owner) (e : Facts) := Has e.bound f.bounds ∧ Has e.need f.needs

-- spec: logic.decide.fn logic.decide.fn.proof
def Available (s : Signature) (e : Facts) :=
  Has e.bound s.bounds ∧ Has e.need s.needs ∧ Has e.bound s.extra

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.forms
def select (e : Facts) : Option Signature → Except Unit Code
  | none => .error ()
  | some s =>
    if s.bounds.all e.bound && s.needs.all e.need && s.extra.all e.bound
    then .ok s.code else .error ()

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.forms
theorem selected (e : Facts) (s : Option Signature) (code : Code) :
    select e s = .ok code ↔ ∃ sig, s = some sig ∧ Available sig e ∧ code = sig.code := by
  cases s with
  | none => simp [select]
  | some sig =>
    have valid : (sig.bounds.all e.bound && sig.needs.all e.need && sig.extra.all e.bound) = true
        ↔ Available sig e := by simp [Available,Has,List.all_eq_true,and_assoc]
    rw [select]
    split
    · rename_i yes; simp [valid.mp yes,eq_comm]
    · rename_i no; simp [mt valid.mpr no]

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.forms
theorem unavailable (e : Facts) (s : Option Signature) :
    select e s = .error () ↔ ∀ sig, s = some sig → ¬ Available sig e := by
  constructor
  · rintro failure sig rfl ok
    have h := (selected e _ sig.code).mpr ⟨sig,rfl,ok,rfl⟩
    rw [failure] at h; contradiction
  · intro no
    cases h : select e s with
    | error => rfl
    | ok code =>
      obtain ⟨sig,eq,ok,_⟩ := (selected ..).mp h
      exact (no sig eq ok).elim

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.forms
def stage (e : Facts) : Stage (Option Signature) Code Unit :=
  ⟨fun s code => ∃ sig, s = some sig ∧ Available sig e ∧ code = sig.code,
   fun s _ => ∀ sig, s = some sig → ¬ Available sig e,
   select e,selected e,fun s _ => unavailable e s⟩

-- spec: logic.decide.fn.proof
theorem extras (f : Owner) (p : Named n) (e : Facts) :
    Available (stated f p) e ↔
    CanCall f e ∧ Has e.bound p.proofBounds ∧ Has e.bound p.testBounds := by
  simp [Available,CanCall,Has,stated,project,List.mem_append,or_imp,forall_and,and_assoc]

-- spec: logic.decide.fn.proof logic.decide.fn
theorem stated_call (f : Owner) (p : Named n) (s : Signature) (ok : attach f p = .ok s)
    (e : Facts) (code : Code) :
    select e (some s) = .ok code ↔ CanCall f e ∧ Has e.bound p.proofBounds ∧
      Has e.bound p.testBounds ∧ code = .stated p.test.val := by
  obtain ⟨_,_,rfl⟩ := (attached ..).mp ok
  simp only [selected,Option.some.injEq,exists_eq_left',extras,and_assoc]
  rfl

-- spec: logic.decide.fn
theorem generated_call (f : Owner) (e : Facts) (code : Code) :
    select e (some (project f (.generated f.name) [])) = .ok code ↔
      CanCall f e ∧ code = .generated f.name := by
  simp [selected,Available,CanCall,project,Has,and_assoc]

/-- Interpret a resolved name at a particular type and argument
instantiation. This interface exports no definition or unfolding rule. -/
-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.decider
structure Meaning (X : Type) where
  facts : X → Facts
  claim : Nat → X → Prop
  value : Code → X → Bool

variable {X : Type}

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.decider
def Correct (m : Meaning X) (s : Signature) :=
  ∀ x, Available s (m.facts x) → (m.value s.code x = true ↔ m.claim s.owner x)

-- spec: logic.decide.fn.proof
def Proof (m : Meaning X) (f : Owner) (p : Named n) :=
  ∀ x, CanCall f (m.facts x) → Has (m.facts x).bound p.proofBounds →
    Has (m.facts x).bound p.testBounds →
    (m.value (.stated p.test.val) x = true ↔ m.claim f.name x)

-- spec: logic.decide.fn.proof logic.decide.decider
theorem certified (m : Meaning X) (f : Owner) (p : Named n) (s : Signature)
    (ok : attach f p = .ok s) : Correct m s ↔ Proof m f p := by
  obtain ⟨_,_,rfl⟩ := (attached ..).mp ok
  constructor
  · exact fun sound x call proof test => sound x ((extras ..).mpr ⟨call,proof,test⟩)
  · intro proof x yes
    obtain ⟨call,pok,dok⟩ := (extras ..).mp yes
    exact proof x call pok dok

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.decider
def invoke (m : Meaning X) (s : Signature) (h : Correct m s) (x : X) (code : Code)
    (call : select (m.facts x) (some s) = .ok code) : Decision (m.claim s.owner x) :=
  ⟨m.value code x,by
    obtain ⟨t,eq,ok,rfl⟩ := (selected ..).mp call
    obtain rfl := Option.some.inj eq
    exact h x ok⟩

-- spec: logic.decide.fn logic.decide.fn.proof logic.decide.facts
theorem facts (m : Meaning X) (s : Signature) (h : Correct m s) (x : X) (code : Code)
    (call : select (m.facts x) (some s) = .ok code) (b : Bool) :
    m.value code x = b ↔ (Fact.mk (m.claim s.owner x) b).holds := by
  obtain ⟨t,eq,ok,rfl⟩ := (selected ..).mp call
  obtain rfl := Option.some.inj eq
  exact both (h x ok) b

end Reference.Validity.DecisionCall

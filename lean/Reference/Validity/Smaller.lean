import Reference.Validity.ProofExit
import Reference.Validity.PropOccurrence

/-! Trace a resolved argument back to its parameter through match
bindings. Pattern IDs are unique within a plan. A path step records the
actual arguments to a quantified premise in application order, after
ordinary argument typing. A conversion, helper or search is not a name. -/
namespace Reference.Validity.Smaller
open ArmParts PartUse PropOccurrence
attribute [local instance high] instLawfulBEq

-- spec: logic.fn.total.nested
structure Head where
  decl : Nat
  parameters : List Nat
  deriving DecidableEq

-- spec: logic.fn.total.nested
inductive Field where
  | nominal (declared : Head)
  | parameter | tuple | other
  deriving DecidableEq

-- spec: logic.fn.total.prop logic.fn.total.nested
inductive Parameter where
  | proof (proposition : Nat)
  | data (declared : Head)
  | other
  deriving DecidableEq

-- spec: logic.fn.total.prop logic.fn.total.nested
inductive Step where
  | field (declared : Field)
  | premise (pattern : Plan (Option Nat)) (name : Nat) (applied : List Binder)

-- spec: logic.fn.total.prop logic.fn.total.nested
inductive Argument (n : Nat) where
  | matched (root : Fin n) (path : List Step)
  | computed
  | found

-- spec: logic.fn.total.prop logic.prop.match.parts logic.prop.decl.recursive
def premise (r : Nat) (args : List Binder) : List Part → Bool
  | [p] => match expose r p.term.shape with
           | .ok (some needed) => decide (args = needed)
           | _ => false
  | _ => false

-- spec: logic.fn.total.prop logic.prop.match.parts logic.prop.decl.recursive
theorem premise_iff (r : Nat) (args : List Binder) (ps : List Part) :
    premise r args ps = true ↔ ∃ p, ps = [p] ∧ Legal r p.term.shape (some args) := by
  rcases ps with _|⟨p,_|⟨q,qs⟩⟩
  · simp [premise]
  · simp [premise,← exposed]
    cases expose r p.term.shape with
    | error => simp
    | ok out => cases out <;> simp [eq_comm]
  · simp [premise]

-- spec: logic.fn.total.prop logic.fn.total.nested
inductive Direct (returnsProof : Bool) : Parameter → Step → Prop where
  | data : Direct returnsProof (.data t) (.field (.nominal t))
  | proof {name : Nat} {p : Part} {pat : Plan (Option Nat)} {r : Nat} {args : List Binder}
      (h : returnsProof = true) (bound : (some name,[p]) ∈ pat)
      (part : Legal r p.term.shape (some args)) :
      Direct returnsProof (.proof r) (.premise pat name args)

-- spec: logic.fn.total.prop logic.fn.total.nested
def direct (ret : Bool) : Parameter → Step → Bool
  | .data t, .field f => decide (f = .nominal t)
  | .proof r, .premise pat name args =>
    ret && (ProofExit.named pat).any fun (n,ps) => decide (name = n) && premise r args ps
  | _, _ => false

-- spec: logic.fn.total.prop logic.fn.total.nested logic.prop.match.parts logic.prop.decl.recursive
theorem direct_iff (ret : Bool) (param : Parameter) (step : Step) :
    direct ret param step = true ↔ Direct ret param step := by
  constructor
  · cases param <;> cases step <;> simp only [direct] <;> try exact fun h => Bool.noConfusion h
    · simp only [Bool.and_eq_true,List.any_eq_true]
      rintro ⟨yes,⟨n,ps⟩,binding,test⟩
      simp only [decide_eq_true_eq,premise_iff] at test
      obtain ⟨rfl,p,rfl,legal⟩ := test
      exact .proof yes ((ProofExit.lookup ..).mp binding) legal
    · intro h
      cases of_decide_eq_true h
      exact .data
  · intro h
    cases h with
    | data => simp [direct]
    | @proof name p pat r args yes binding legal =>
      simp only [direct,Bool.and_eq_true,List.any_eq_true]
      refine ⟨yes,(name,[p]),(ProofExit.lookup ..).mpr binding,?_⟩
      exact ⟨decide_eq_true rfl,(premise_iff ..).mpr ⟨_,rfl,legal⟩⟩

variable {n : Nat}

-- spec: logic.fn.total.prop logic.fn.total.nested
structure Header (n : Nat) where
  returnsProof : Bool
  parameters : Fin n → Parameter

-- spec: logic.fn.total.prop logic.fn.total.nested
def Descends (h : Header n) (i : Fin n) (arg : Argument n) :=
  ∃ j path, arg = .matched j path ∧ j = i ∧ path ≠ [] ∧
    ∀ s ∈ path, Direct h.returnsProof (h.parameters i) s

-- spec: logic.fn.total.prop logic.fn.total.nested
def test (h : Header n) (i : Fin n) : Argument n → Bool
  | .matched j path => decide (i = j) && !path.isEmpty &&
      path.all (direct h.returnsProof (h.parameters i))
  | _ => false

-- spec: logic.fn.total.prop logic.fn.total.nested
theorem smaller (h : Header n) (i : Fin n) (a : Argument n) :
    test h i a = true ↔ Descends h i a := by
  cases a with
  | matched j path =>
    simp [test,Descends,List.all_eq_true,direct_iff,and_assoc,show j = i ↔ i = j from eq_comm]
  | _ => simp [test,Descends]

-- spec: logic.fn.total.prop
theorem whole (r name : Nat) (p q : Part) (ps : List Part) (args : List Binder) :
    direct true (.proof r) (.premise [(some name,p :: q :: ps)] name args) = false := by
  simp [direct,ProofExit.named,premise]

-- spec: logic.fn.total.prop logic.prop.decl.recursive logic.prop.match.parts
theorem applied (r name : Nat) (p : Part) (args : List Binder) :
    direct true (.proof r) (.premise [(some name,[p])] name args) = true ↔
      Legal r p.term.shape (some args) := by
  simp [direct,ProofExit.named,premise_iff]

end Reference.Validity.Smaller

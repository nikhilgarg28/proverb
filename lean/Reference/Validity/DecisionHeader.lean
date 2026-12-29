import Reference.Validity.DeciderSignature

/-! Resolved interfaces for RFC 0113. Parameter and precondition keys
are compared in binder order after renaming. Uses of those parameters
in a proof statement are positional. Ordinary typing has already checked
calls, including the preconditions of the boolean function. -/
namespace Reference.Validity.DecisionHeader

-- spec: logic.decide.fn
inductive Site where
  | free | inherent | trait | implementation
  deriving DecidableEq

-- spec: logic.decide.fn logic.decide.fn.proof
structure Owner where
  name : Nat
  scope : Nat
  site : Site
  logical : Bool
  proposition : Bool
  parameters : List Nat
  needs : List Nat
  bounds : List Nat

-- spec: logic.decide.fn
def permitted (f : Owner) : Bool :=
  f.logical && f.proposition && match f.site with
  | .free | .inherent => true
  | _ => false

-- spec: logic.decide.fn
def Eligible (f : Owner) :=
  f.logical = true ∧ f.proposition = true ∧ (f.site = .free ∨ f.site = .inherent)

-- spec: logic.decide.fn
theorem placement (f : Owner) : permitted f = true ↔ Eligible f := by
  cases h : f.site <;> simp [permitted,Eligible,h]

-- spec: logic.decide.fn.proof
inductive Argument where
  | slot (index : Nat)
  | other
  deriving DecidableEq

-- spec: logic.decide.fn.proof
inductive Statement where
  | call (fn : Nat) (args : List Argument)
  | boolean (value : Bool)
  | identity (left right : Statement)
  | equivalent (left right : Statement)
  | implies (left right : Statement)
  | other
  deriving DecidableEq

-- spec: logic.decide.fn.proof
structure Named (n : Nat) where
  proofScope : Nat
  proofLogic : Bool
  parameters : List Nat
  needs : List Nat
  proofBounds : List Nat
  stated : Statement
  test : Fin n
  testLogic : Bool
  testBool : Bool
  testBounds : List Nat
  proofPublic : Bool
  testPublic : Bool

-- spec: logic.decide.fn logic.decide.fn.proof
inductive Code where
  | generated (owner : Nat)
  | stated (test : Nat)
  deriving DecidableEq

/-- The projected interface is for making a decision at an already
resolved call. It does not grant authority to open either private name. -/
-- spec: logic.decide.fn logic.decide.fn.proof
structure Signature where
  owner : Nat
  parameters : List Nat
  needs : List Nat
  bounds : List Nat
  code : Code
  extra : List Nat

-- spec: logic.decide.fn logic.decide.fn.proof
def project (f : Owner) (code : Code) (extra : List Nat) : Signature :=
  ⟨f.name,f.parameters,f.needs,f.bounds,code,extra⟩

-- spec: logic.decide.fn.proof
def slots (f : Owner) := (List.range f.parameters.length).map Argument.slot

variable {n : Nat}

-- spec: logic.decide.fn.proof
def Matches (f : Owner) (p : Named n) :=
  p.proofScope = f.scope ∧ p.proofLogic = true ∧ p.parameters = f.parameters ∧
  p.needs = f.needs ∧ p.testLogic = true ∧ p.testBool = true ∧
  p.stated = .equivalent (.identity (.call p.test.val (slots f)) (.boolean true))
    (.call f.name (slots f))

-- spec: logic.decide.fn.proof
def matchesProof (f : Owner) (p : Named n) : Bool :=
  decide (p.proofScope = f.scope) && p.proofLogic &&
  decide (p.parameters = f.parameters) && decide (p.needs = f.needs) &&
  p.testLogic && p.testBool &&
  decide (p.stated = .equivalent (.identity (.call p.test.val (slots f)) (.boolean true))
    (.call f.name (slots f)))

-- spec: logic.decide.fn.proof
theorem matching (f : Owner) (p : Named n) : matchesProof f p = true ↔ Matches f p := by
  simp [matchesProof,Matches,and_assoc]

-- spec: logic.decide.fn.proof
def stated (f : Owner) (p : Named n) :=
  project f (.stated p.test.val) (p.proofBounds ++ p.testBounds)

-- spec: logic.decide.fn.proof logic.decide.fn
def attach (f : Owner) (p : Named n) : Except Unit Signature :=
  if permitted f && matchesProof f p then .ok (stated f p) else .error ()

-- spec: logic.decide.fn.proof logic.decide.fn
theorem attached (f : Owner) (p : Named n) (out : Signature) :
    attach f p = .ok out ↔ Eligible f ∧ Matches f p ∧ out = stated f p := by
  have good : (permitted f && matchesProof f p) = true ↔ Eligible f ∧ Matches f p := by
    simp [placement,matching]
  unfold attach
  split
  · rename_i ok
    obtain ⟨target,proof⟩ := good.mp ok
    simp [target,proof,eq_comm]
  · rename_i no
    simp [← and_assoc,mt good.mpr no]

-- spec: logic.decide.fn.proof
theorem interface (f : Owner) (p : Named n) (s : Signature) (ok : attach f p = .ok s) :
    s.owner = f.name ∧ s.parameters = f.parameters ∧ s.needs = f.needs ∧
    s.bounds = f.bounds ∧ s.code = .stated p.test.val ∧
    ∀ k, k ∈ s.extra ↔ k ∈ p.proofBounds ∨ k ∈ p.testBounds := by
  obtain ⟨_,_,rfl⟩ := (attached ..).mp ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => List.mem_append⟩

-- spec: logic.decide.fn.proof
theorem privacy (f : Owner) (p : Named n) (proofVisible codeVisible : Bool) :
    attach f { p with proofPublic := proofVisible, testPublic := codeVisible } = attach f p := rfl

-- spec: logic.decide.fn.proof
def stage (f : Owner) (n : Nat) : Stage (Named n) Signature Unit :=
  Stage.ofDecision (attach f)
    (fun p out => Eligible f ∧ Matches f p ∧ out = stated f p) (attached f)

-- spec: logic.decide.fn.proof logic.decide.computes
def register (f : Owner) (p : Named n) (summary : DeciderSignature.Signature n) :
    Except Unit Signature :=
  match DeciderSignature.admit summary with
  | .ok _ => attach f p
  | .error _ => .error ()

-- spec: logic.decide.fn.proof logic.decide.computes
theorem registered (g : DeciderReach.Graph n) (f : Owner) (p : Named n) (out : Signature) :
    register f p (DeciderSignature.summarize g p.test) = .ok out ↔
      (¬ DeciderReach.Reaches g .classical p.test ∧ ¬ DeciderReach.Reaches g .choose p.test) ∧
      Eligible f ∧ Matches f p ∧ out = stated f p := by
  rw [← DeciderSignature.safe,← attached]
  unfold register
  cases DeciderSignature.admit _ <;> simp

-- spec: logic.decide.fn.proof logic.decide.computes
def checked (g : DeciderReach.Graph n) (f : Owner) : Stage (Named n) Signature Unit :=
  Stage.ofDecision (fun p => register f p (DeciderSignature.summarize g p.test))
    (fun p out =>
      (¬ DeciderReach.Reaches g .classical p.test ∧ ¬ DeciderReach.Reaches g .choose p.test) ∧
      Eligible f ∧ Matches f p ∧ out = stated f p) (registered g f)

end Reference.Validity.DecisionHeader

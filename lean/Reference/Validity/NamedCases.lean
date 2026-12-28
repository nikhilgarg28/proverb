import Reference.Validity.NamedDecision
import Reference.Validity.DecidableLibrary

/-! The four stated-decision fixtures of RFC 0113. Key 0 denotes a
visible Copy bound and key 1 the additional DecidableEq bound. -/
namespace Reference.Validity.NamedCases
open DecisionHeader DecisionCall NamedDecision DecidableMember DecidableLibrary

-- spec: logic.decide.fn.proof
def safe : DeciderReach.Graph 1 := fun _ => ⟨[],[]⟩

-- spec: logic.decide.fn.proof
def even : Owner := ⟨4,2,.free,true,true,[7],[],[]⟩

-- spec: logic.decide.fn.proof
def givenProof (f : Owner) (bounds : List Nat) : Named 1 :=
  ⟨f.scope,true,f.parameters,f.needs,bounds,
    .equivalent (.identity (.call 0 (slots f)) (.boolean true)) (.call f.name (slots f)),
    0,true,true,bounds,false,false⟩

-- spec: logic.decide.fn.proof
def evenWorld : Meaning Nat where
  facts _ := ⟨fun _ => false,fun _ => false⟩
  claim _ n := n % 2 < 1
  value _ n := decide (n % 2 = 0)

-- spec: logic.decide.fn.proof
theorem even_law : Proof evenWorld even (givenProof even []) := by
  intro n _ _ _
  simp [evenWorld]

-- spec: logic.decide.fn.proof
def evenRequest : Request (n := 1) evenWorld even :=
  ⟨givenProof even [],.proved even_law⟩

-- spec: logic.decide.fn.proof
def published : Export evenWorld :=
  ⟨stated even evenRequest.named, (certified evenWorld even evenRequest.named _ rfl).mpr even_law⟩

-- spec: logic.decide.fn.proof
theorem by_proof : submit evenWorld safe even evenRequest = .ok published := rfl

-- spec: logic.decide.fn.proof
theorem half (n : Nat) :
    select (evenWorld.facts n) (some published.signature) = .ok (.stated 0) ∧
    (if evenWorld.value (.stated 0) n then n / 2 else 0) =
      (if n % 2 < 1 then n / 2 else 0) := by
  refine ⟨rfl,?_⟩
  simp [evenWorld]

-- spec: logic.decide.fn.proof
theorem one_way :
    attach even {givenProof even [] with
      stated := .implies (.identity (.call 0 [.slot 0]) (.boolean true)) (.call 4 [.slot 0])} =
        .error () := rfl

-- spec: logic.decide.fn.proof
theorem false_proof :
    submit evenWorld safe even ⟨givenProof even [],.invalid⟩ = .error () := rfl

-- spec: logic.decide.fn.proof
def only : Owner := ⟨5,2,.free,true,true,[9,8],[],[0]⟩

-- spec: logic.decide.fn.proof
def onlyProof : Named 1 := givenProof only [0,1]

-- spec: logic.decide.fn.proof
structure Instance (A : Type) where
  entry : Option (Entry A)
  xs : List A
  x : A

-- spec: logic.decide.fn.proof
def onlyWorld (A : Type) : Meaning (Instance A) where
  facts r := ⟨fun b => if b = 0 then true else r.entry.isSome,fun _ => false⟩
  claim _ r := r.xs = [r.x]
  value _ r :=
    match r.entry with
    | some e => (list e).same r.xs [r.x]
    | none => false

-- spec: logic.decide.fn.proof gen.std.decidable-eq
theorem only_law (A : Type) : Proof (onlyWorld A) only onlyProof := by
  intro r _ more _
  have visible := more 1 (by simp [onlyProof,givenProof])
  rcases r with ⟨entry,xs,x⟩
  cases entry with
  | none => simp [onlyWorld] at visible
  | some e => exact (list e).decides xs [x]

-- spec: logic.decide.fn.proof
def exportOnly (A : Type) : Export (onlyWorld A) :=
  ⟨stated only onlyProof, (certified _ only onlyProof _ rfl).mpr (only_law A)⟩

-- spec: logic.decide.fn.proof
theorem only_installed (A : Type) :
    submit (onlyWorld A) safe only ⟨onlyProof,.proved (only_law A)⟩ =
      .ok (exportOnly A) := rfl

-- spec: logic.decide.fn.proof gen.std.decidable-eq
theorem at_nat (xs : List Nat) :
    let r : Instance Nat := ⟨some natural,xs,3⟩
    select ((onlyWorld Nat).facts r) (some (exportOnly Nat).signature) = .ok (.stated 0) ∧
      ((onlyWorld Nat).value (.stated 0) r = true ↔ xs = [3]) :=
  ⟨rfl,(list natural).decides xs [3]⟩

-- spec: logic.decide.fn.proof gen.std.decidable-eq
theorem at_any {A : Type} (xs : List A) (x : A) :
    let facts := (onlyWorld A).facts ⟨none,xs,x⟩
    CanCall only facts ∧ select facts (some (exportOnly A).signature) = .error () := by
  refine ⟨?_,rfl⟩
  simp [CanCall,Has,only,onlyWorld]

-- spec: logic.decide.fn.proof
theorem bad_method (p : Named 1) (bad : p.testLogic = false ∨ p.testBool = false) :
    attach only p = .error () := by
  cases eq : attach only p with
  | error => rfl
  | ok out =>
    obtain ⟨_,⟨_,_,_,_,logic,boolean,_⟩,_⟩ := (attached ..).mp eq
    simp [logic,boolean] at bad

end Reference.Validity.NamedCases

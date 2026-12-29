import Reference.Validity.StrategyTerm

/-! Match coverage after ordinary pattern, payload and guard checks.
No enumeration of the public tags can eliminate an unlisted form. -/
namespace Reference.Validity.TermArms
open StrategyTerm

-- spec: logic.strategy.term
inductive Tag where
  | localId | bound | number | name | call | same | cond | both | forallTerm
  deriving DecidableEq

-- spec: logic.strategy.term
def view : Term → Option Tag
  | .leaf (.free (.ref _)) => some .localId
  | .leaf (.bound _) => some .bound
  | .leaf (.free (.number _)) => some .number
  | .leaf (.free (.name _)) => some .name
  | .leaf (.free (.other _)) => none
  | .pair .call .. => some .call
  | .pair .same .. => some .same
  | .fork .ifThen .. => some .cond
  | .fork .matchList .. => none
  | .pair .both .. => some .both
  | .pair (.bind _) .. => some .forallTerm

-- spec: logic.strategy.term ops.match.exhaustive
inductive Pattern where
  | wildcard
  | binding (key : Nat)
  | named (tag : Tag) (payload : Term → Bool)

-- spec: logic.strategy.term ops.match.exhaustive
structure Arm where
  pattern : Pattern
  guarded : Bool

-- spec: logic.strategy.term ops.match.exhaustive
def Covers (t : Term) (a : Arm) : Prop :=
  a.guarded = false ∧ match a.pattern with
    | .named k p => view t = some k ∧ p t = true
    | _ => True

-- spec: logic.strategy.term ops.match.exhaustive
def rest : Arm → Bool
  | ⟨.named ..,_⟩ => false
  | ⟨_,guarded⟩ => !guarded

-- spec: logic.strategy.term ops.match.exhaustive
def unlisted (key : Nat) : Term := .leaf (.free (.other key))

-- spec: logic.strategy.term ops.match.exhaustive
theorem universal (a : Arm) (k : Nat) :
    Covers (unlisted k) a ↔ rest a = true := by
  rcases a with ⟨p,g⟩
  cases p <;> cases g <;> simp [Covers,view,unlisted,rest]

-- spec: logic.strategy.term ops.match.exhaustive
theorem fallback (a : Arm) (t : Term) (h : rest a = true) : Covers t a := by
  rcases a with ⟨p,g⟩
  cases p <;> cases g <;> simp_all [Covers,rest]

-- spec: logic.strategy.term ops.match.exhaustive
theorem exhaustive (arms : List Arm) :
    arms.any rest = true ↔ ∀ t, ∃ a ∈ arms, Covers t a := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a,mem,h⟩ t
    exact ⟨a,mem,fallback a t h⟩
  · intro all
    obtain ⟨a,mem,h⟩ := all (unlisted 0)
    exact ⟨a,mem,(universal ..).mp h⟩

-- spec: logic.strategy.term ops.match.exhaustive
inductive Error where
  | otherForms

-- spec: logic.strategy.term ops.match.exhaustive
def check (arms : List Arm) : Except Error Unit :=
  if arms.any rest then .ok () else .error .otherForms

-- spec: logic.strategy.term ops.match.exhaustive
theorem accepts (arms : List Arm) (out : Unit) :
    check arms = .ok out ↔ ∀ t, ∃ a ∈ arms, Covers t a := by
  rw [← exhaustive]
  cases out; cases h : arms.any rest <;> simp [check,h]

-- spec: logic.strategy.term ops.match.exhaustive
theorem rejects (arms : List Arm) (err : Error) :
    check arms = .error err ↔ ∀ a ∈ arms, ¬ Covers (unlisted 0) a := by
  cases err
  simp only [universal]
  have no : (∀ a ∈ arms, ¬ rest a = true) ↔ ¬ arms.any rest = true := by
    simp [List.any_eq_true]
  rw [no]
  cases h : arms.any rest <;> simp [check,h]

-- spec: logic.strategy.term ops.match.exhaustive
def stage : Stage (List Arm) Unit Error :=
  ⟨fun arms _ => ∀ t, ∃ a ∈ arms, Covers t a,
    fun arms _ => ∀ a ∈ arms, ¬ Covers (unlisted 0) a,check,accepts,rejects⟩

-- spec: logic.strategy.term ops.match.exhaustive
def listed : List Arm :=
  ([.localId,.bound,.number,.name,.call,.same,.cond,.both,.forallTerm] : List Tag).map
    (fun tag => ⟨.named tag (fun _ => true),false⟩)

-- spec: logic.strategy.term ops.match.exhaustive
theorem all_tags : check listed = .error .otherForms ∧
    check (⟨.wildcard,true⟩ :: listed) = .error .otherForms ∧
    check (listed ++ [⟨.binding 0,false⟩]) = .ok () ∧
    check (listed ++ [⟨.wildcard,false⟩]) = .ok () := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.TermArms

import Reference.Validity.YieldBase
import Reference.Validity.Traversal

/-! Type trees retain only the information needed to distinguish a proposed borrow type from an ordinary constructor and from parameter and result annotations on a signature. Binary composition encodes arbitrary finite argument lists. An ordinary library Ref is a constructor. -/
namespace Reference.Validity.AliasType
open YieldBase

-- spec: values.alias.not-value values.second-class
inductive Site where
  | field | collection | parameter | result | argument | local | other
  deriving DecidableEq

-- spec: values.alias.not-value values.second-class
inductive Ty where
  | atom (id : Nat)
  | join (left right : Ty)
  | signature (m : Loan) (body : Ty)
  | reference (m : Loan) (body : Ty)
  deriving DecidableEq

-- spec: values.alias.not-value values.second-class
inductive Ordinary : Ty → Prop where
  | atom : Ordinary (.atom i)
  | join : Ordinary a → Ordinary b → Ordinary (.join a b)
  | signature : Ordinary body → Ordinary (.signature m body)

-- spec: values.alias.not-value values.second-class
def proper : Ty → Bool
  | .atom _ => true
  | .join a b => proper a && proper b
  | .signature _ body => proper body
  | .reference .. => false

-- spec: values.alias.not-value values.second-class
theorem clean (t : Ty) : proper t = true ↔ Ordinary t := by
  induction t with
  | atom => exact ⟨fun _ => .atom,fun _ => rfl⟩
  | join a b h g =>
    rw [proper,Bool.and_eq_true,h,g]
    exact ⟨fun p => .join p.1 p.2,by intro p; cases p; exact ⟨by assumption,by assumption⟩⟩
  | signature m t h =>
    rw [proper,h]
    exact ⟨.signature,by intro p; cases p; assumption⟩
  | reference => exact iff_of_false (by intro h; cases h) (by intro h; cases h)

-- spec: values.alias.not-value values.second-class
inductive Within : Ty → Ty → Prop where
  | here : Within t t
  | left : Within t a → Within t (.join a b)
  | right : Within t b → Within t (.join a b)
  | signature : Within t a → Within t (.signature m a)
  | reference : Within t a → Within t (.reference m a)

-- spec: values.alias.not-value values.second-class
theorem nested (a : Ordinary t) (h : Within s t) : Ordinary s := by
  induction h with
  | here => exact a
  | left _ ih | right _ ih | signature _ ih => cases a; exact ih (by assumption)
  | reference => cases a

-- spec: values.alias.not-value values.second-class
theorem all_types (t : Ty) : Ordinary t ↔ ∀ m a, ¬ Within (.reference m a) t := by
  constructor
  · intro ok m a h
    cases nested ok h
  · intro h
    induction t with
    | atom => exact .atom
    | join a b l r =>
      exact .join (l fun m s p => h m s (.left p)) (r fun m s p => h m s (.right p))
    | signature _ _ ih => exact .signature (ih fun m s p => h m s (.signature p))
    | reference m a => exact (h m a .here).elim

-- spec: values.alias.not-value values.second-class
structure Written where
  site : Site
  mode : Option Loan
  type : Ty

-- spec: values.alias.not-value values.second-class
def Permitted (w : Written) :=
  Ordinary w.type ∧ (w.mode = none ∨ w.site = .parameter ∨ w.site = .result)

-- spec: values.alias.not-value values.second-class
def check (w : Written) : Except Unit Written :=
  if proper w.type && (w.mode.isNone || w.site == .parameter || w.site == .result)
    then .ok w else .error ()

-- spec: values.alias.not-value values.second-class
theorem checked (w v : Written) : check w = .ok v ↔ Permitted w ∧ w = v := by
  simp [check,guard_success,clean,Permitted,or_assoc]

-- spec: values.alias.not-value values.second-class
def stage := Stage.ofDecision check (fun w v => Permitted w ∧ w = v) checked

-- spec: values.alias.not-value values.second-class
theorem no_alias (w : Written) (h : Within (.reference m a) w.type) :
    stage.check w = .error () := by
  rw [Stage.errors]; rintro ⟨_,⟨clean,_⟩,_⟩
  cases nested clean h

-- spec: values.alias.not-value values.second-class
theorem annotation (m : Loan) (t : Ty) (h : Ordinary t) (s : Site) :
    stage.check ⟨s,some m,t⟩ = .ok ⟨s,some m,t⟩ ↔ s = .parameter ∨ s = .result := by
  rw [Stage.accepts]; change Permitted _ ∧ _ ↔ _
  simp [Permitted,h]

-- spec: values.second-class
theorem field :
    stage.check ⟨.field,some .shared,.atom 32⟩ = .error () ∧
    stage.check ⟨.field,none,.reference .shared (.atom 32)⟩ = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.AliasType

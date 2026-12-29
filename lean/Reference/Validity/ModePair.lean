import Reference.Validity.MergedFrame
import Reference.Validity.DropSignature

/-! The two associated slots at an implementation. Ordinary declaration
and bound checking precede this judgment. An unused position is written
as unit. A chosen definition may itself be a tuple with no parts. -/
namespace Reference.Validity.ModePair
open PermissionType MergedKind BorrowPaths

-- spec: gen.trait.perm.modes gen.trait.perm
structure Pair where
  read : Ty
  write : Ty

-- spec: gen.trait.perm.modes
def unit : Ty := .tuple []

-- spec: gen.trait.perm.modes
def empty : Pair := ⟨unit,unit⟩

-- spec: gen.trait.perm.modes gen.trait.perm
def headers (m : Pair) : List Header := [(.shared,m.read),(.exclusive,m.write)]

-- spec: gen.trait.perm.modes
structure Slots where
  needs : Option Ty
  needsMut : Option Ty

-- spec: gen.trait.perm.modes
def written (m : Pair) : Slots := ⟨some m.read,some m.write⟩

-- spec: gen.trait.perm.modes
def required (usage : Slots) : Pair :=
  ⟨usage.needs.getD unit,usage.needsMut.getD unit⟩

-- spec: gen.trait.perm.modes
theorem unused (usage : Slots) :
    (usage.needs = none → (required usage).read = .tuple []) ∧
    (usage.needsMut = none → (required usage).write = .tuple []) := by
  constructor <;> intro e <;> simp [required,e,unit]

-- spec: gen.trait.perm.modes
def PermittedPair (f : Facts) (m : Pair) := Permitted f m.read ∧ Permitted f m.write

-- spec: gen.trait.perm.modes gen.trait.perm
def Valid (f : Facts) (x : Slots) (m : Pair) :=
  x = written m ∧ PermittedPair f m

-- spec: gen.trait.perm.modes gen.trait.perm
def check (f : Facts) : Slots → Except Unit Pair
  | ⟨some a,some b⟩ => if eligible f a && eligible f b then .ok ⟨a,b⟩ else .error ()
  | _ => .error ()

-- spec: gen.trait.perm.modes gen.trait.perm
theorem checked (f : Facts) (x : Slots) (m : Pair) :
    check f x = .ok m ↔ Valid f x m := by
  rcases x with ⟨_|a,_|b⟩ <;> try solve | simp [check,Valid,written]
  rw [check]; split
  · rename_i yes
    rw [Bool.and_eq_true,eligible_iff,eligible_iff] at yes
    constructor
    · intro eq; cases eq; exact ⟨rfl,yes⟩
    · rintro ⟨eq,_⟩; cases m; cases eq; rfl
  · rename_i no
    rw [Bool.and_eq_true,eligible_iff,eligible_iff] at no
    constructor
    · intro eq; cases eq
    · rintro ⟨eq,h⟩; cases m; cases eq; exact (no h).elim

-- spec: gen.trait.perm.modes
def stage (f : Facts) := Stage.ofDecision (check f) (Valid f) (checked f)

-- spec: gen.trait.perm.modes
theorem missing (f : Facts) (x : Slots) (h : x.needs = none ∨ x.needsMut = none) :
    check f x = .error () := by
  cases eq : check f x with
  | error e => cases e; rfl
  | ok m =>
    obtain ⟨rfl,_⟩ := (checked ..).mp eq
    simp [written] at h

-- spec: gen.trait.perm.modes
def implement (f : Facts) (usage : Slots) (x : Slots) : Except Unit Pair :=
  match check f x with
  | .error _ => .error ()
  | .ok m =>
    if (headers m).map BorrowWritten.signature =
        (headers (required usage)).map BorrowWritten.signature then .ok m else .error ()

-- spec: gen.trait.perm.modes
theorem same (m n : Pair) :
    (headers m).map BorrowWritten.signature = (headers n).map BorrowWritten.signature ↔ m = n := by
  rw [BorrowWritten.exact_list]; cases m; cases n; simp [headers]

-- spec: gen.trait.perm.modes
theorem implemented (f : Facts) (usage x : Slots) (m : Pair) :
    implement f usage x = .ok m ↔ Valid f x m ∧ m = required usage := by
  constructor
  · rw [implement]; cases h : check f x with
    | error => intro e; cases e
    | ok p =>
      simp only; split
      · intro e; cases e; exact ⟨(checked ..).mp h,(same ..).mp (by assumption)⟩
      · intro e; cases e
  · rintro ⟨ok,rfl⟩; simp [implement,(checked ..).mpr ok]

-- spec: gen.trait.perm.modes
def definition (f : Facts) (usage : Slots) :=
  Stage.ofDecision (implement f usage) (fun x m => Valid f x m ∧ m = required usage)
    (implemented f usage)

-- spec: gen.trait.perm.modes values.drop.contract
theorem drop (f : Facts) (allowed : Ty → Bool) (x : Slots) (m : Pair) (g : Ty) :
    DropSignature.check ⟨eligible f,allowed⟩ ⟨x.needs,x.needsMut,some g⟩ =
      .ok ⟨m.read,m.write,g⟩ ↔
    check f x = .ok m ∧ Permitted f g ∧ allowed g = true := by
  rw [DropSignature.checked,checked]
  cases x; simp [DropSignature.Valid,DropSignature.slots,Valid,written,
    PermittedPair,eligible_iff,and_assoc]

end Reference.Validity.ModePair

import Reference.Validity.RootGrant
import Reference.Validity.Traversal

/-! The resolved needs list at a launcher, harness or defined foreign entry. Thread-specific permissions are borrowed and never included in the grant. Elided entries and ordinary proofs have no implicit source here. -/
namespace Reference.Validity.EntryRequirements
open RootKind

-- spec: fn.entry.roots trust.abi.definition
inductive Mode where
  | take | shared | mutable
  deriving DecidableEq

-- spec: fn.entry.roots trust.abi.definition
inductive Item where
  | root (mode : Mode) (kind : Kind)
  | current (mode : Mode) (thread : Nat)
  | suspend (mode : Mode)
  | other
  | elision

-- spec: fn.entry.roots trust.abi.definition
structure Header where
  thread : Option Nat
  needs : List Item

-- spec: fn.entry.roots trust.abi.definition
inductive Allowed (t : Option Nat) : Item → Prop where
  | root : Allowed t (.root .take k)
  | current : t = some n → Allowed t (.current .shared n)
  | suspend : Allowed t (.suspend .mutable)

-- spec: fn.entry.roots trust.abi.definition
def permitted (t : Option Nat) : Item → Bool
  | .root .take _ | .suspend .mutable => true
  | .current .shared n => decide (t = some n)
  | _ => false

-- spec: fn.entry.roots trust.abi.definition
theorem allowed (t : Option Nat) (x : Item) : permitted t x = true ↔ Allowed t x := by
  constructor
  · cases x with
    | root m _ | suspend m => cases m <;> intro h <;> first | constructor | cases h
    | current m _ =>
      cases m <;> intro h <;> first | cases h | exact .current (of_decide_eq_true h)
    | _ => intro h; cases h
  · intro h
    cases h with
    | current eq => exact decide_eq_true eq
    | _ => rfl

-- spec: fn.entry.roots trust.abi.definition
def extract : Item → Option Kind
  | .root _ k => some k
  | _ => none

-- spec: fn.entry.roots trust.abi.definition
def roots (h : Header) := h.needs.filterMap extract

-- spec: fn.entry.roots trust.abi.definition
def Valid (h : Header) (ks : List Kind) :=
  (∀ x ∈ h.needs, Allowed h.thread x) ∧ ks = roots h ∧ ks.Nodup

-- spec: fn.entry.roots trust.abi.definition
def check (h : Header) : Except Unit (List Kind) :=
  if h.needs.all (permitted h.thread) && decide (roots h).Nodup then .ok (roots h)
  else .error ()

-- spec: fn.entry.roots trust.abi.definition
theorem checked (h : Header) (ks : List Kind) : check h = .ok ks ↔ Valid h ks := by
  rw [check,guard_success]
  simp only [Bool.and_eq_true,List.all_eq_true,allowed,decide_eq_true_eq,Except.ok.injEq]
  constructor
  · rintro ⟨⟨each,once⟩,rfl⟩; exact ⟨each,rfl,once⟩
  · rintro ⟨each,rfl,once⟩; exact ⟨⟨each,once⟩,rfl⟩

-- spec: fn.entry.roots trust.abi.definition
def stage := Stage.ofDecision check Valid checked

-- spec: fn.entry.roots trust.abi.definition
theorem exact_roots (ok : Valid h ks) (k : Kind) :
    k ∈ ks ↔ Item.root .take k ∈ h.needs := by
  rw [ok.2.1,roots,List.mem_filterMap]
  constructor
  · rintro ⟨x,m,r⟩
    cases ok.1 x m <;> cases r
    exact m
  · exact fun m => ⟨_,m,rfl⟩

-- spec: fn.entry.roots trust.abi.definition
theorem borrow (m : Item.root mode k ∈ h.needs) (bad : mode ≠ .take) :
    stage.check h = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  cases ok.1 _ m
  exact bad rfl

-- spec: fn.entry.roots trust.abi.definition
theorem duplicate (bad : ¬ (roots h).Nodup) : stage.check h = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,rfl,a⟩
  exact bad a

end Reference.Validity.EntryRequirements

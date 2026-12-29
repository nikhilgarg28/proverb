import Reference.Validity.VersionRead
import Reference.Validity.Traversal

/-! Terms use resolved identities. The result slot is distinguished from
a read of a place, even when the two print with the same name. Prior
entries have stable keys within their ordered class of binders. -/
namespace Reference.Validity.TailEntry
open VersionRead VersionPath

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Kind where
  | proof | other
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Mode where
  | owned | shared | exclusive
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
abbrev Key := Kind × Nat

-- spec: fn.contract.tail fn.contract.tail.branches
inductive Ref where
  | value (id : Nat)
  | read (p : Place)
  | earlier (k : Key)
  | key (k : Nat)
  | finalOf (access : Nat)
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
abbrev Ty := Tree Ref

-- spec: fn.contract.tail fn.contract.tail.branches
structure Form where
  mode : Mode
  ty : Ty
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
structure Entry where
  key : Key
  form : Form
  loan : Option Nat := none
  deriving DecidableEq

-- spec: fn.contract.tail fn.contract.tail.branches
def rename (inner outer : Nat) : Ref → Ref
  | .value i => .value (if i = inner then outer else i)
  | r => r

-- spec: fn.contract.tail fn.contract.tail.branches
def transport (inner outer : Nat) (e : Entry) : Entry :=
  {e with form.ty := VersionRead.subst (rename inner outer) e.form.ty}

-- spec: fn.contract.tail fn.contract.tail.branches
theorem renamed (inner outer : Nat) (e : Entry) (r : Ref) :
    r ∈ refs (transport inner outer e).form.ty ↔
      ∃ s ∈ refs e.form.ty, rename inner outer s = r := by
  change r ∈ refs (VersionRead.subst (rename inner outer) e.form.ty) ↔ _
  induction e.form.ty with
  | rigid | ref => simp [VersionRead.subst,refs,eq_comm]
  | app _ _ l h =>
    simp only [VersionRead.subst,refs,List.mem_append,l,h,or_and_right,exists_or]

-- spec: fn.contract.tail fn.contract.tail.branches
theorem composed (a b c : Nat) (e : Entry) (fresh : Ref.value b ∉ refs e.form.ty) :
    transport b c (transport a b e) = transport a c e := by
  have eq : VersionRead.subst (rename b c) (VersionRead.subst (rename a b) e.form.ty) =
      VersionRead.subst (rename a c) e.form.ty := by
    rw [compose,agree]
    rintro (_|_|_|_|_) m <;> try rfl
    rename_i i
    simp only [Function.comp_apply,rename]
    by_cases h : i = a
    · simp [h]
    · have ne : i ≠ b := fun h => fresh (h ▸ m)
      simp [h,ne]
  simp only [transport,eq]

-- spec: fn.contract.tail
structure Frame where
  locals : List Nat := []
  keys : List Nat := []
  ends : List Nat := []

-- spec: fn.contract.tail
def Visible (f : Frame) (stays : List Key) : Ref → Prop
  | .value _ => True
  | .read p => p.home ∉ f.locals
  | .earlier i => i ∉ stays
  | .key k => k ∉ f.keys
  | .finalOf a => a ∉ f.ends

-- spec: fn.contract.tail
def absent {A : Type} [DecidableEq A] (x : A) (xs : List A) :=
  !(xs.any fun y => decide (y = x))

-- spec: fn.contract.tail
theorem absent_iff {A : Type} [DecidableEq A] (x : A) (xs : List A) :
    absent x xs = true ↔ x ∉ xs := by
  rw [absent,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
  apply not_congr
  simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right]

-- spec: fn.contract.tail
def visible (f : Frame) (stays : List Key) : Ref → Bool
  | .value _ => true
  | .read p => absent p.home f.locals
  | .earlier i => absent i stays
  | .key k => absent k f.keys
  | .finalOf a => absent a f.ends

-- spec: fn.contract.tail
theorem scope (f : Frame) (stays : List Key) (r : Ref) :
    visible f stays r = true ↔ Visible f stays r := by
  cases r <;> simp only [visible,Visible,absent_iff,eq_self]

-- spec: fn.contract.tail
def Leaves (f : Frame) (stays : List Key) (e : Entry) :=
  (∀ r ∈ refs e.form.ty, Visible f stays r) ∧
    (e.form.mode ≠ .owned → ∀ a, e.loan = some a → a ∉ f.ends)

-- spec: fn.contract.tail
def leaves (f : Frame) (stays : List Key) (e : Entry) :=
  (refs e.form.ty).all (visible f stays) &&
    (decide (e.form.mode = .owned) || e.loan.all fun a => absent a f.ends)

-- spec: fn.contract.tail
theorem allowed (f : Frame) (stays : List Key) (e : Entry) :
    leaves f stays e = true ↔ Leaves f stays e := by
  simp only [leaves,Leaves,Bool.and_eq_true,List.all_eq_true,scope,
    Bool.or_eq_true,decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  cases e.form.mode <;> cases e.loan <;>
    simp only [Option.all,absent_iff,ne_eq,reduceCtorEq,not_true_eq_false,
      not_false_eq_true,forall_const,false_implies,true_or,
      false_or,Option.some.injEq,forall_eq',eq_self]

-- spec: fn.contract.tail
theorem dependent (h : k ∈ stays) (m : Ref.earlier k ∈ refs e.form.ty) :
    leaves f stays e = false :=
  Bool.eq_false_iff.mpr fun ok => ((allowed ..).mp ok).1 _ m h

end Reference.Validity.TailEntry

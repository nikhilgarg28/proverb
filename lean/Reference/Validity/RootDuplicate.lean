import Reference.Validity.RootKind

/-! An occurrence is a position, not a type. At a call the caller has already furnished the indicated receiver loan. Only the trusted method on a mutable root can create a new occurrence. The thread or fiber owner and the identity of each memory right remain explicit. -/
namespace Reference.Validity.RootDuplicate
open RootKind

-- spec: perm.root.duplicate
inductive Local where
  | current (thread : Nat) | suspend (owner : Nat) | schedule (owner : Nat)
  deriving DecidableEq

-- spec: perm.root.duplicate
inductive Token where
  | root (k : Kind)
  | localRight (p : Local)
  | memory (id : Nat)
  deriving DecidableEq

-- spec: perm.root.duplicate
abbrev Store := List Token

-- spec: perm.root.duplicate
inductive Use where
  | copy | duplicateShared | duplicateMut
  deriving DecidableEq

-- spec: perm.root.duplicate
structure Request where
  store : Store
  index : Nat
  method : Use

-- spec: perm.root.duplicate
structure Result where
  store : Store
  fresh : Nat
  returned : Kind

-- spec: perm.root perm.root.duplicate
def Valid (r : Request) (o : Result) :=
  r.method = .duplicateMut ∧ r.store[r.index]? = some (.root o.returned) ∧
  o.store = r.store ++ [.root o.returned] ∧ o.fresh = r.store.length

-- spec: perm.root perm.root.duplicate
def check (r : Request) : Except Unit Result :=
  match r.method, r.store[r.index]? with
  | .duplicateMut, some (.root k) => .ok ⟨r.store ++ [.root k],r.store.length,k⟩
  | _, _ => .error ()

-- spec: perm.root perm.root.duplicate
theorem checked (r : Request) (o : Result) : check r = .ok o ↔ Valid r o := by
  obtain ⟨s,i,m⟩ := r
  obtain ⟨t,j,k⟩ := o
  simp only [check,Valid]
  cases m <;> simp
  cases s[i]? with
  | none => simp
  | some x =>
    cases x <;> simp
    next l =>
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

-- spec: perm.root perm.root.duplicate
def stage := Stage.ofDecision check Valid checked

variable {s t : Store} {i : Nat} {k : Kind} {r : Request} {o : Result}

-- spec: perm.root perm.root.duplicate
theorem accepts (a : s[i]? = some (.root k)) :
    stage.check ⟨s,i,.duplicateMut⟩ = .ok ⟨s ++ [.root k],s.length,k⟩ :=
  (Stage.accepts ..).mpr ⟨rfl,a,rfl,rfl⟩

-- spec: perm.root perm.root.duplicate
theorem second (h : Valid r o) : r.index < o.fresh ∧
    o.store[r.index]? = some (.root o.returned) ∧
    o.store[o.fresh]? = some (.root o.returned) := by
  have bound := List.getElem?_eq_some_iff.mp h.2.1
  obtain ⟨lt,_⟩ := bound
  rw [h.2.2.2,h.2.2.1,List.getElem?_append_left lt]
  exact ⟨lt,h.2.1,by simp⟩

-- spec: perm.root perm.root.duplicate
theorem denied (s : Store) (i : Nat) :
    stage.check ⟨s,i,.copy⟩ = .error () ∧
    stage.check ⟨s,i,.duplicateShared⟩ = .error () := by
  constructor <;> rw [Stage.errors] <;> rintro ⟨_,h,_⟩ <;> cases h

-- spec: perm.root.duplicate
theorem excluded (s : Store) (i : Nat) (bad : ∀ k, s[i]? ≠ some (.root k)) (m : Use) :
    stage.check ⟨s,i,m⟩ = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,a,_⟩ => bad _ a

-- spec: perm.root.duplicate
theorem local_only (s : Store) (i : Nat) (p : Local) (loan : s[i]? = some (.localRight p)) :
    ∀ m, stage.check ⟨s,i,m⟩ = .error () :=
  excluded s i (by rw [loan]; simp)

-- spec: perm.root.duplicate
theorem memory (s : Store) (i id : Nat) (paid : s[i]? = some (.memory id)) :
    ∀ m, stage.check ⟨s,i,m⟩ = .error () :=
  excluded s i (by rw [paid]; simp)

end Reference.Validity.RootDuplicate

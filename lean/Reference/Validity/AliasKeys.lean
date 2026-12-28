import Reference.Validity.ClosureEscape
import Reference.Validity.Traversal

/-! The resolved head is already flattened. Period identities are type equivalence classes at this definition site. A Scope or ScopeMut contributes its own position even if its Key type equals that of another scope. During and DuringMut of the same period contribute one shared key. -/
namespace Reference.Validity.AliasKeys
open ClosureMentions

-- spec: ops.using.period.key ops.using.key
inductive Component where
  | scope | scopeMut
  | during (period : Nat) | duringMut (period : Nat)
  deriving DecidableEq

-- spec: ops.using.period.key ops.using.key
inductive Owner where
  | own (slot : Nat)
  | period (type : Nat)
  deriving DecidableEq

-- spec: ops.using.period.key ops.using.key
def owner (i : Nat) : Component → Owner
  | .scope | .scopeMut => .own i
  | .during p | .duringMut p => .period p

-- spec: ops.using.period.key ops.using.key
def assign (i : Nat) : List Component → List Owner
  | [] => []
  | x :: xs => owner i x :: assign (i+1) xs

-- spec: ops.using.period.key ops.using.key
theorem position (i : Nat) (xs : List Component) (n : Nat) :
    (assign i xs)[n]? = xs[n]?.map (owner (i+n)) := by
  induction xs generalizing n i with
  | nil => simp [assign]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ j => simp [assign,ih,Nat.add_assoc,Nat.add_comm 1]

-- spec: ops.using.period.key ops.using.key
inductive Keeps : List Owner → List Owner → List Owner → Prop where
  | nil : Keeps seen [] []
  | first : x ∉ seen → Keeps (x :: seen) xs ys → Keeps seen (x :: xs) (x :: ys)
  | later : x ∈ seen → Keeps seen xs ys → Keeps seen (x :: xs) ys

-- spec: ops.using.period.key ops.using.key
def collect (seen : List Owner) : List Owner → List Owner
  | [] => []
  | x :: xs =>
    if x ∈ seen then collect seen xs else x :: collect (x :: seen) xs

-- spec: ops.using.period.key ops.using.key
theorem collected (seen xs ys : List Owner) : collect seen xs = ys ↔ Keeps seen xs ys := by
  constructor
  · rintro rfl
    induction xs generalizing seen with
    | nil => exact .nil
    | cons x xs ih =>
      rw [collect]
      split
      · exact .later (by assumption) (ih seen)
      · exact .first (by assumption) (ih _)
  · intro h
    induction h with
    | nil => rfl
    | first n _ ih => rw [collect,ite_eq_right n,ih]
    | later a _ ih => rw [collect,ite_eq_left a,ih]

-- spec: ops.using.period.key ops.using.key
theorem contains (h : Keeps seen xs ys) (k : Owner) : k ∈ ys ↔ k ∈ xs ∧ k ∉ seen := by
  induction h with
  | nil => simp
  | @first _ x _ _ n _ ih =>
    rw [List.mem_cons,List.mem_cons,ih,List.mem_cons]
    constructor
    · rintro (rfl|⟨a,b⟩)
      · exact ⟨.inl rfl,n⟩
      · exact ⟨.inr a,fun e => b (.inr e)⟩
    · rintro ⟨a,b⟩
      by_cases eq : k = x
      · exact .inl eq
      · exact .inr ⟨a.resolve_left eq,fun m => m.elim eq b⟩
  | later a _ ih =>
    rw [ih,List.mem_cons]
    exact ⟨fun b => ⟨.inr b.1,b.2⟩,fun ⟨e,b⟩ =>
      ⟨e.resolve_left (fun eq => b (eq.symm ▸ a)),b⟩⟩

-- spec: ops.using.period.key ops.using.key
theorem distinct (h : Keeps seen xs ys) : ys.Nodup := by
  induction h with
  | nil => exact .nil
  | first _ t ih =>
    exact List.nodup_cons.mpr ⟨fun m => ((contains t _).mp m).2 List.mem_cons_self,ih⟩
  | later _ _ ih => exact ih

-- spec: ops.using.period.key ops.using.key
def groups (xs : List Component) := collect [] (assign 0 xs)

-- spec: ops.using.period.key ops.using.key
def stage : Stage (List Component) (List Owner) Unit where
  check xs := .ok (groups xs)
  valid xs := Keeps [] (assign 0 xs)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,groups,collected]
  errors _ _ := by simp

-- spec: ops.using.period.key ops.using.key
theorem once (xs : List Component) :
    (groups xs).Nodup ∧ ∀ k, k ∈ groups xs ↔ ∃ i x, xs[i]? = some x ∧ owner i x = k := by
  have h : Keeps [] (assign 0 xs) (groups xs) := (collected ..).mp rfl
  refine ⟨distinct h,fun k => ?_⟩
  simp [contains h,List.mem_iff_getElem?,position,Option.map_eq_some_iff]

end Reference.Validity.AliasKeys

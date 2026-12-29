import Reference.Validity.AuxTuple

/-! Input identities are parts after ordinary type reduction. A list is one simultaneous mutable side. Distinct occurrences within a side retain their multiplicity. The scan drops only duplicate whole sides, empty sides and covered or repeated shared parts. -/
namespace Reference.Validity.AuxNormalize
variable {α : Type}

-- spec: ops.using.needs
inductive First : List α → List α → List α → Prop where
  | nil : First seen [] []
  | keep : x ∉ seen → First (x :: seen) xs ys → First seen (x :: xs) (x :: ys)
  | skip : x ∈ seen → First seen xs ys → First seen (x :: xs) ys

-- spec: ops.using.needs
def retain [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs => if x ∈ seen then retain seen xs else x :: retain (x :: seen) xs

-- spec: ops.using.needs
theorem retained [DecidableEq α] (seen xs ys : List α) :
    retain seen xs = ys ↔ First seen xs ys := by
  constructor
  · rintro rfl
    induction xs generalizing seen with
    | nil => exact .nil
    | cons x xs ih =>
      rw [retain]
      split
      · exact .skip (by assumption) (ih seen)
      · exact .keep (by assumption) (ih _)
  · intro h
    induction h with
    | nil => rfl
    | keep no _ ih => rw [retain,ite_eq_right no,ih]
    | skip yes _ ih => rw [retain,ite_eq_left yes,ih]

-- spec: ops.using.needs
theorem contains [DecidableEq α] {seen xs ys : List α} (h : First seen xs ys) (k : α) :
    k ∈ ys ↔ k ∈ xs ∧ k ∉ seen := by
  induction h with
  | nil => simp
  | @keep _ x _ _ n _ ih =>
    rw [List.mem_cons,List.mem_cons,ih,List.mem_cons]
    constructor
    · rintro (rfl|⟨a,b⟩)
      · exact ⟨.inl rfl,n⟩
      · exact ⟨.inr a,fun e => b (.inr e)⟩
    · rintro ⟨a,b⟩
      by_cases eq : k = x
      · exact .inl eq
      · exact .inr ⟨a.resolve_left eq,fun m => m.elim eq b⟩
  | skip a _ ih =>
    rw [ih,List.mem_cons]
    exact ⟨fun b => ⟨.inr b.1,b.2⟩,fun ⟨e,b⟩ =>
      ⟨e.resolve_left (fun eq => b (eq.symm ▸ a)),b⟩⟩

-- spec: ops.using.needs
theorem unique [DecidableEq α] {seen xs ys : List α} (h : First seen xs ys) : ys.Nodup := by
  induction h with
  | nil => exact .nil
  | keep _ t ih =>
    exact List.nodup_cons.mpr ⟨fun m => ((contains t _).mp m).2 List.mem_cons_self,ih⟩
  | skip _ _ ih => exact ih

-- spec: ops.using.needs
structure Parts where
  shared : List Nat
  sides : List (List Nat)
  deriving DecidableEq

-- spec: ops.using.needs
def Valid (i o : Parts) :=
  First [[]] i.sides o.sides ∧ First o.sides.flatten i.shared o.shared

-- spec: ops.using.needs
def normalize (i : Parts) : Parts :=
  let sides := retain [[]] i.sides
  ⟨retain sides.flatten i.shared,sides⟩

-- spec: ops.using.needs
theorem normalized (i o : Parts) : normalize i = o ↔ Valid i o := by
  simp only [Valid,← retained]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩; simp only [normalize,a,b]

-- spec: ops.using.needs
def stage : Stage Parts Parts Unit where
  check i := .ok (normalize i)
  valid := Valid
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,normalized]
  errors _ _ := by simp

-- spec: ops.using.needs
theorem sides (h : Valid i o) (s : List Nat) :
    s ∈ o.sides ↔ s ∈ i.sides ∧ s ≠ [] := by
  simpa using contains h.1 s

-- spec: ops.using.needs
theorem mutable (h : Valid i o) (k : Nat) :
    k ∈ o.sides.flatten ↔ k ∈ i.sides.flatten := by
  simp only [List.mem_flatten,sides h]
  constructor
  · rintro ⟨s,⟨m,_⟩,n⟩; exact ⟨s,m,n⟩
  · rintro ⟨s,m,n⟩; exact ⟨s,⟨m,by rintro rfl; cases n⟩,n⟩

-- spec: ops.using.needs
theorem shared (h : Valid i o) (k : Nat) :
    k ∈ o.shared ↔ k ∈ i.shared ∧ k ∉ i.sides.flatten := by
  rw [contains h.2,mutable h]

-- spec: ops.using.needs
theorem disjoint (h : Valid i o) (k : Nat) (m : k ∈ o.shared) : k ∉ o.sides.flatten :=
  ((contains h.2 k).mp m).2

-- spec: ops.using.needs
theorem once (h : Valid i o) : o.shared.Nodup ∧ o.sides.Nodup :=
  ⟨unique h.2,unique h.1⟩

end Reference.Validity.AuxNormalize

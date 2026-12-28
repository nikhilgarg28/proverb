import Reference.Validity.Stage

/-! A resolved operand names an occurrence in this asset's current list.
Two identical stakes can occupy different positions. Removing a pair
takes the original positions so that exchanging the operands cannot
silently change which shares are spent. -/
namespace Reference.Validity.StakeOccurrence
variable {R : Type} {xs : List R} {x y : R} {i j : Nat}

-- spec: perm.rules perm.invariant
theorem extract (h : xs[i]? = some x) : xs.Perm (x :: xs.eraseIdx i) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp at h; subst x; exact List.Perm.refl _
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      exact ((ih h).cons a).trans (List.Perm.swap _ _ _)

-- spec: perm.rules perm.invariant
def shifted (i j : Nat) := if j < i then j else j - 1

-- spec: perm.rules perm.invariant
theorem skip (xs : List R) (i j : Nat) :
    (xs.eraseIdx i)[j]? = xs[if j < i then j else j+1]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.eraseIdx_cons_succ,List.getElem?_cons_succ,Nat.succ_lt_succ_iff]
        rw [ih]
        split <;> rfl

-- spec: perm.rules perm.invariant
theorem after (diff : i ≠ j) (xs : List R) :
    (xs.eraseIdx i)[shifted i j]? = xs[j]? := by
  rw [skip]
  have eq : (if shifted i j < i then shifted i j else shifted i j + 1) = j := by
    unfold shifted
    split
    · rfl
    · split <;> omega
  rw [eq]

-- spec: perm.rules perm.invariant
def rest (xs : List R) (i j : Nat) := (xs.eraseIdx i).eraseIdx (shifted i j)

-- spec: perm.rules perm.invariant
theorem pair (a : xs[i]? = some x) (b : xs[j]? = some y) (diff : i ≠ j) :
    xs.Perm (x :: y :: rest xs i j) :=
  (extract a).trans ((extract ((after diff xs).trans b)).cons _)

-- spec: perm.rules perm.invariant
theorem precisely (xs : List R) (x y : R) :
    (∃ i j : Nat, xs[i]? = some x ∧ xs[j]? = some y ∧ i ≠ j) ↔
    ∃ tail, xs.Perm (x :: y :: tail) := by
  constructor
  · rintro ⟨_,_,a,b,d⟩; exact ⟨_,pair a b d⟩
  · rintro ⟨tail,p⟩
    have first := p.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp first
    have rem := (extract h).symm.trans p
    have second := (List.Perm.cons_inv rem).mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp second
    rw [skip] at g
    exact ⟨i,_,h,g,by split <;> omega⟩

-- spec: perm.rules perm.invariant
theorem singleton (x y : R) :
    ¬ ∃ i j : Nat, [x][i]? = some x ∧ [x][j]? = some y ∧ i ≠ j := by
  rintro ⟨i,j,a,b,ne⟩
  cases i <;> cases j
  · exact ne rfl
  · simp at b
  all_goals simp at a

end Reference.Validity.StakeOccurrence

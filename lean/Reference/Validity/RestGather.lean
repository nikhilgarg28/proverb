import Reference.Validity.RestFrame

/-! Match the whole group once. Only final contents of mutable places can come from outside the frame. The independently stated success relation permits every replacement, even one that invalidates a parent. -/
namespace Reference.Validity.RestGather
open RestFrame
variable {V : Type}

-- spec: fn.accessor.restore core.check.release
def step (p : Part V) (cont : Endings V → Except Unit (Store V)) (es : Endings V) :=
    if p.role = some .exclusive then
      match es with
      | (a,some v) :: more =>
        if p.atHome = a then (cont more).map ((a,v) :: ·) else .error ()
      | [] | (_,none) :: _ => .error ()
    else (cont es).map ((p.atHome,p.entry) :: ·)

-- spec: fn.accessor.restore core.check.release
def collect : List (Part V) → Endings V → Except Unit (Store V)
  | [] => fun es => if es.isEmpty then .ok [] else .error ()
  | p :: fs => step p (collect fs)

-- spec: fn.accessor.restore core.check.release
theorem complete {xs : Store V} (h : Fits fs xs) :
    collect fs (receipts fs xs) = .ok xs := by
  induction h with
  | nil => rfl
  | fixed n _ ih => unfold changed at n; simp [receipts,n,collect,step,ih,Except.map]
  | write m _ ih => unfold changed at m; simp [receipts,m,collect,step,ih,Except.map]

-- spec: fn.accessor.restore core.check.release
theorem sound (fs : List (Part V)) (es : Endings V) (xs : Store V)
    (h : collect fs es = .ok xs) : Fits fs xs ∧ receipts fs xs = es := by
  induction fs generalizing es xs with
  | nil =>
    cases es <;> cases h
    exact ⟨.nil,rfl⟩
  | cons p fs ih =>
    rw [collect] at h
    unfold step at h
    by_cases a : p.role = some .exclusive
    · rw [ite_eq_left a] at h
      match es with
      | (b,some v) :: rest =>
        simp only at h
        split at h
        case isFalse => cases h
        subst b
        cases c : collect fs rest with
        | error => rw [c] at h; cases h
        | ok ys =>
          rw [c] at h; cases h
          obtain ⟨f,rfl⟩ := ih _ _ c
          exact ⟨.write a f,by simp only [receipts,a,ite_true]⟩
      | [] | (_,none) :: _ => cases h
    · rw [ite_eq_right a] at h
      cases c : collect fs es with
      | error => rw [c] at h; cases h
      | ok ys =>
        rw [c] at h; cases h
        obtain ⟨f,rfl⟩ := ih _ _ c
        exact ⟨.fixed a f,by rw [receipts,ite_eq_right a]⟩

-- spec: fn.accessor.restore core.check.release
theorem exact_group (fs : List (Part V)) (es : Endings V) (xs : Store V) :
    collect fs es = .ok xs ↔ Fits fs xs ∧ receipts fs xs = es :=
  ⟨sound fs es xs,fun ⟨h,e⟩ => e ▸ complete h⟩

-- spec: fn.accessor.restore core.check.release
def stage (fs : List (Part V)) :=
  Stage.ofDecision (collect fs) (fun es xs => Fits fs xs ∧ receipts fs xs = es) (exact_group fs)

-- spec: fn.accessor.restore core.check.release
theorem missing (fs : List (Part V)) (es : Endings V) (h : (a,none) ∈ es) :
    (stage fs).check es = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,rfl⟩
  exact (whole ok).2 _ h rfl

-- spec: fn.accessor.restore core.check.release
theorem displaced (fs : List (Part V)) (es : Endings V)
    (h : es.map Prod.fst ≠
      (fs.filter (fun p => decide (p.role = some .exclusive))).map Part.atHome) :
    (stage fs).check es = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,rfl⟩
  exact h (whole ok).1

end Reference.Validity.RestGather

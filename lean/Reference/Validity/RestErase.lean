import Reference.Validity.RestAccess
import Reference.Validity.RestNest

/-! Projection of a checked trace. Hold annotations are static. The dynamic instructions, including writes to the original storage, remain exactly where they were. No runtime state is reserved for a hold, release check or proof. -/
namespace Reference.Validity.RestErase
open RestFrame RestLaw RestAccess RestTree

variable {V I : Type}

-- spec: fn.accessor.restore
inductive Note (V : Type) where
  | start (g : Held V)
  | pass (g : Held V)
  | ended (p : Plan V) (out : Values V) (proof : RestNest.Returned p out)

-- spec: fn.accessor.restore
abbrev Trace (V I : Type) := List (Sum (Note V) I)

-- spec: fn.accessor.restore
inductive Projects : Trace V I → List I → Prop where
  | nil : Projects [] []
  | marked : Projects xs is → Projects (.inl n :: xs) is
  | instruction : Projects xs is → Projects (.inr i :: xs) (i :: is)

-- spec: fn.accessor.restore
def erase : Trace V I → List I
  | [] => []
  | .inl _ :: xs => erase xs
  | .inr i :: xs => i :: erase xs

-- spec: fn.accessor.restore
theorem erased (xs : Trace V I) (is : List I) :
    erase xs = is ↔ Projects xs is := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases x
      · exact .marked ih
      · exact .instruction ih
  · intro h
    induction h <;> simp_all [erase]

-- spec: fn.accessor.restore
def stage (V I : Type) : Stage (Trace V I) (List I) Unit where
  valid := Projects
  rejects _ _ := False
  check xs := .ok (erase xs)
  accepts _ _ := by rw [Except.ok.injEq,erased]
  errors _ _ := by simp

-- spec: fn.accessor.restore
theorem invisible (xs ys : Trace V I) (n : Note V) :
    erase (xs ++ .inl n :: ys) = erase (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,erase,ih]

-- spec: fn.accessor.restore
theorem complete (p : Plan V) (c : RestNest.Certified p) (ok : RestNest.Complete p)
    (g : Held V) (xs : Trace V I) :
    ∃ vs, ∃ proof : RestNest.Returned p vs,
      (stage V I).check (.inl (.start g) :: .inl (.pass g) :: xs ++
        [.inl (.ended p vs proof)]) = .ok (erase xs) := by
  obtain ⟨vs,h,_⟩ := RestNest.progress p c ok
  refine ⟨vs,h,?_⟩
  change Except.ok (ε := Unit) (erase (xs ++ [.inl (.ended p vs h)])) = _
  rw [invisible,List.append_nil]

-- spec: fn.accessor.restore
theorem simulate {S : Type} (step : S → I → S) (s : S) (h : Projects xs is) :
    xs.foldl (fun st item => Sum.elim (fun _ => st) (step st) item) s = is.foldl step s := by
  induction h generalizing s with
  | nil => rfl
  | marked _ ih => exact ih _
  | instruction _ ih => exact ih _

end Reference.Validity.RestErase
